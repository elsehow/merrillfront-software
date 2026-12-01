"""Current direct-security issuer links from exact public identifier agreement.

Historical holdings supply query candidates only. Every supplied CUSIP/SEDOL
must agree with the ISIN on an exact returned FIGI in same-day captures. No
names-as-identity, issuer inference for depositary receipts, or backdating.
"""
from copy import deepcopy
from datetime import date, timedelta

from tools.comparison.contract import digest, seal
from tools.facts.schf_identity_pilot import public_securities, read_captures
from tools.facts.security_master import FIELDS, create, observation, revise, validate

AUTHORITIES = {
    'gleif_anna': dict(claims=['security_company'], usage_basis='Public dated GLEIF/ANNA ISIN-to-LEI mapping'),
    'openfigi_current_identifiers': dict(claims=['identifier'],
        usage_basis='Same-day exact CUSIP, SEDOL and ISIN queries with common returned FIGIs'),
}
TYPES = {('Common Stock','Common Stock'):'ordinary', ('Preferred Stock','Preferred Stock'):'preferred',
         ('REIT','Common Stock'):'reit', ('REIT','REIT'):'reit'}



def candidates(direct_rows, reference_rows):
    """Exact historical CUSIP/SEDOL pairs yield candidates, never assertions."""
    if len(direct_rows)>10_000 or len(reference_rows)>100_000:
        raise ValueError('Candidate source exceeds bounded scope')
    index={}
    for row in reference_rows:
        if all(isinstance(row.get(k),str) and row[k] for k in ('cusip','sedol','isin')):
            index.setdefault((row['cusip'],row['sedol']),set()).add(row['isin'])
    output=[]
    for row in direct_rows:
        metadata={k:row[k] for k in FIELDS if k in row}
        observation('direct',metadata)  # Validate metadata without retaining account fields.
        matches=index.get((metadata.get('cusip'),metadata.get('sedol')),set())
        output.append(dict(row_id=digest(metadata),metadata=metadata,candidate_isins=sorted(matches)))
    return output


def query_plan(candidate_rows, subset):
    if seal(subset)!=subset or subset.get('kind')!='gleif_isin_issuer_subset':
        raise ValueError('Unchanged issuer subset required')
    jobs={}
    for row in candidate_rows:
        isins=set(row['candidate_isins'])
        if len(isins)!=1:continue
        isin=next(iter(isins));refs=subset['rows'].get(isin,[])
        if len({r['lei'] for r in refs})!=1:continue
        for typ,value in [('ID_ISIN',isin),*[('ID_'+k.upper(),row['metadata'][k]) for k in ('cusip','sedol') if row['metadata'].get(k)]]:
            job=dict(idType=typ,idValue=value);jobs[digest(job)]=dict(request=job)
    return dict(kind='public_security_identifier_plan',queries=[jobs[k] for k in sorted(jobs)])


def current_registry(subset, candidate_rows, captures, *, evaluated_on, master=None):
    day=date.fromisoformat(evaluated_on);until=(day+timedelta(days=1)).isoformat()
    if (seal(subset)!=subset or subset.get('kind')!='gleif_isin_issuer_subset'
            or subset['as_of']!=evaluated_on):
        raise ValueError('Unchanged same-day issuer subset required')
    if len(candidate_rows)>10_000:
        raise ValueError('Too many direct identifier candidates')
    cache,_,_=read_captures(captures)
    if master is None:
        master=create(AUTHORITIES)
    else:
        validate(master)
        for key,value in AUTHORITIES.items():
            if key in master['authorities'] and master['authorities'][key]!=value:
                raise ValueError('Prior registry authority policy differs')
        if any(key not in master['authorities'] for key in AUTHORITIES):
            previous=master['content_sha256'];master=deepcopy(master)
            master['authorities'].update(AUTHORITIES);master['parent_id']=previous;master=seal(master);validate(master)
    issuer_evidence=dict(authority='gleif_anna',source_uri=subset['source_uri'],source_sha256=subset['source_sha256'],
        observed_on=evaluated_on,valid_until=until,rationale='Same-day exact ISIN-to-issuer mapping; no historical or depositary underlying inference')
    evidence={digest(issuer_evidence):issuer_evidence};entities={};claims=[];audit=[]
    for row in candidate_rows:
        metadata=row['metadata'];ids={k:metadata[k] for k in ('cusip','sedol') if metadata.get(k)}
        checks=[];admitted=[]
        if len(set(row['candidate_isins']))!=1:
            audit.append(dict(row_id=row['row_id'],status='missing_or_ambiguous_candidates'));continue
        if not ids or any(metadata.get(k) for k in ('figi','share_class_figi','isin')):
            audit.append(dict(row_id=row['row_id'],status='unsupported_source_identifiers'));continue
        for isin in sorted(set(row['candidate_isins'])):
            refs=subset['rows'].get(isin,[]);leis={r['lei'] for r in refs}
            if len(leis)!=1:
                checks.append(dict(isin=isin,status='missing_or_conflicting_issuer'));continue
            records=[];sets=[];issue=None
            for namespace,value in [*ids.items(),('isin',isin)]:
                query=dict(idType={'cusip':'ID_CUSIP','sedol':'ID_SEDOL','isin':'ID_ISIN'}[namespace],idValue=value)
                record=cache.get(digest(query));securities,problem=public_securities(record)
                if record is not None and record['observed_at'][:10]!=evaluated_on:problem='same_day_capture_required'
                if problem:issue=problem;break
                records.append((namespace,value,record,securities));sets.append({r['figi'] for r in securities})
            common=set.intersection(*sets) if sets and issue is None else set()
            if not issue and not common:issue='no_common_exact_figi'
            types={ (r.get('securityType'),r.get('securityType2')) for _,_,_,securities in records for r in securities if r['figi'] in common }
            if not issue and (len(types)!=1 or next(iter(types)) not in TYPES):issue='unsupported_or_conflicting_instrument'
            instrument=TYPES[next(iter(types))] if not issue else None
            security='security:isin:'+isin
            if not issue and security in master['entities'] and master['entities'][security].get('instrument')!=instrument:
                issue='conflicting_existing_instrument'
            checks.append(dict(isin=isin,status=issue or 'exact_current_identifier_agreement',common_figis=sorted(common)))
            if not issue:admitted.append((isin,next(iter(leis)),instrument,records))
        if len(admitted)!=1:
            audit.append(dict(row_id=row['row_id'],status='ambiguous_candidates' if admitted else 'unresolved',checks=checks));continue
        isin,lei,instrument,records=admitted[0];security='security:isin:'+isin;company='company:lei:'+lei
        entities[security]=dict(kind='security',name=isin,instrument=instrument)
        entities[company]=dict(kind='company',name='Issuer LEI '+lei,lei=lei)
        base=dict(subject=security,**{'from':evaluated_on,'to':until})
        for namespace,value,record,_ in records:
            ev=dict(authority='openfigi_current_identifiers',source_uri='https://api.openfigi.com/v3/mapping',
                source_sha256=record['response_sha256'],observed_on=evaluated_on,valid_until=until,
                rationale='Exact '+namespace+' query agrees with every supplied strong identifier and ISIN on returned FIGI; no backdating')
            evidence[digest(ev)]=ev
            claims.append(dict(base,kind='identifier',namespace=namespace,value=value,evidence=digest(ev)))
        claims.append(dict(base,kind='security_company',object=company,relationship='issuer',evidence=digest(issuer_evidence)))
        audit.append(dict(row_id=row['row_id'],status='current_issuer_asserted',isin=isin,company_id=company,checks=checks))
    master=revise(master,entities=entities,evidence=list(evidence.values()),assertions=claims)
    return master,seal(dict(kind='current_direct_issuer_audit',evaluated_on=evaluated_on,master_id=master['content_sha256'],
        subset_id=subset['content_sha256'],rows=audit,recommendation_eligible=False))


def main():
    import argparse
    from collections import Counter
    import json
    from pathlib import Path
    from tools.facts.security_master import write
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('subset','candidates','captures','destination'):
        parser.add_argument('--'+key,type=Path,required=True)
    parser.add_argument('--master',type=Path)
    parser.add_argument('--evaluated-on',required=True)
    args=parser.parse_args()
    master,audit=current_registry(json.loads(args.subset.read_text()),json.loads(args.candidates.read_text()),
        args.captures,evaluated_on=args.evaluated_on,master=json.loads(args.master.read_text()) if args.master else None)
    args.destination.mkdir(parents=True,exist_ok=False)
    path=write(master,args.destination/'registry')
    (args.destination/'audit.json').write_text(json.dumps(audit,indent=2,sort_keys=True)+'\n')
    print(json.dumps(dict(registry=str(path),counts=dict(Counter(r['status'] for r in audit['rows'])))))


if __name__=='__main__':main()
