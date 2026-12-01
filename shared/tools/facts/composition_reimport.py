"""Reparse retained public/invented composition bytes with new immutable receipts.

Never treats an offline replay as a fresh provider observation. Original raw bytes,
snapshots and receipts are read-only. Parser review/freshness failures remain failures.
"""
import argparse
from datetime import date
import hashlib
import json
from pathlib import Path
import re

from tools.comparison.contract import digest,seal
from tools.facts.compositions import Store


def reimport(bundle,raw_root,destination,*,today):
    if (seal(bundle)!=bundle or bundle.get('kind')!='fund_composition_bundle' or bundle.get('schema_version')!=1
            or bundle['composition_id']!=digest({s:v['content_sha256'] for s,v in bundle['snapshots'].items()})):
        raise ValueError('Changed or unsupported retained bundle')
    sources={}
    for symbol,snapshot in bundle['snapshots'].items():
        if (seal(snapshot)!=snapshot or snapshot['symbol']!=symbol
                or not re.fullmatch('[0-9a-f]{64}',snapshot['raw_sha256'])
                or snapshot['implementation_id']!=bundle['implementation_id']):
            raise ValueError('Changed retained snapshot')
        if date.fromisoformat(bundle['checks'][symbol])>today:
            raise ValueError('Provider check date is in the future')
        sources[symbol]=snapshot['source']
    destination=Path(destination);destination.mkdir(parents=True,exist_ok=False)
    store=Store(destination/'store',dict(schema_version=1,sources=sources,policy=bundle['policy']))
    receipts=[]
    for symbol,snapshot in sorted(bundle['snapshots'].items()):
        raw=(Path(raw_root)/(snapshot['raw_sha256']+'.raw')).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=snapshot['raw_sha256']:
            raise ValueError('Changed retained raw bytes: '+symbol)
        checked=bundle['checks'][symbol]
        receipt=store.ingest(symbol,raw,date.fromisoformat(checked))
        receipts.append(dict(symbol=symbol,prior_snapshot_id=snapshot['content_sha256'],raw_sha256=snapshot['raw_sha256'],
            preserved_checked_on=checked,new_receipt=receipt))
    (destination/'receipts.json').write_text(json.dumps(seal(dict(kind='composition_reimport',
        prior_bundle_id=bundle['content_sha256'],reparsed_on=today.isoformat(),provider_refreshed=False,receipts=receipts)),indent=2)+'\n')
    current=store.freeze(sorted(sources),today)
    (destination/'bundle.json').write_text(json.dumps(current,indent=2)+'\n')
    return current


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('bundle','raw-root','destination'):parser.add_argument('--'+key,type=Path,required=True)
    parser.add_argument('--today',type=date.fromisoformat,required=True)
    args=parser.parse_args()
    current=reimport(json.loads(args.bundle.read_text()),args.raw_root,args.destination,today=args.today)
    print(current['content_sha256'])


if __name__=='__main__':main()
