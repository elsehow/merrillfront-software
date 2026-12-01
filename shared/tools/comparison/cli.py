"""python -m tools.comparison.cli --outcomes packet.json --family family.json ..."""
import argparse
import json
from pathlib import Path

from .core import compare


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('outcomes','family','reference','candidate','output'):
        parser.add_argument('--'+name,required=True)
    args=parser.parse_args()
    result=compare(json.loads(Path(args.outcomes).read_text()),args.reference,args.candidate,json.loads(Path(args.family).read_text()))
    with Path(args.output).open('x') as f:
        json.dump(result,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    print(result['status'])


if __name__=='__main__':main()
