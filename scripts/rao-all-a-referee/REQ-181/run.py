"""Bounded batches; read only prior independent code outputs and author data."""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path
import pickle
import resource
import time
import traceback
from exact import Oracle,Undecided
from universal import Local

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent/'REQ-176'
DATA = HERE.parent.parent/'claude'/'REQ-171'


class DataOnly(pickle.Unpickler):
    def find_class(self,module,name):
        raise ValueError('Non-data pickle')


def read(path):
    with path.open('rb') as f:
        return DataOnly(f).load()


def freeze(x):
    return tuple(map(freeze,x)) if isinstance(x,list) else x


def inventory():
    reps = read(PREVIOUS/'reps_4_6.pkl')
    with gzip.open(PREVIOUS/'realizations_4_6.json.gz','rt') as f:
        manifest = json.load(f)
    unbounded = {freeze(e['type']) for e in manifest if e['ray'] is not None}
    return reps,unbounded


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int,default=100)
    parser.add_argument('--all',action='store_true')
    args = parser.parse_args()
    begin = time.monotonic()
    reps,unbounded = inventory()
    types = [t for t in sorted(reps) if reps[t][0][-1]+t[1]+t[0]-1 > 2
             and (args.all or t in unbounded)]
    assert len(types) == (12118 if args.all else 6354)
    sig = {}
    for path in sorted((DATA/'sigA2').glob('*.pkl')):
        part = read(path)
        assert not set(part).intersection(sig)
        sig.update(part)
    assert set(sig) == set(reps)
    label = ('all' if args.all else 'unbounded')+f'_{args.start:05d}_{min(args.stop,len(types)):05d}'
    results = []
    totals = collections.Counter()
    with gzip.open(HERE/f'queries_{label}.jsonl.gz','wt') as log:
        for idx in range(args.start,min(args.stop,len(types))):
            t = types[idx]
            o = Oracle(t,reps[t][0])
            record = {'index':idx,'type':t,'dimension':o.dimension}
            try:
                actual = Local(o).signature()
                record['status'] = 'proved' if actual == sig[t] else 'mismatch'
                if actual != sig[t]:
                    record.update(actual=actual,expected=sig[t])
            except Undecided as e:
                record.update(status='undecided',comparison=e.args[0])
            except Exception:
                record.update(status='error',traceback=traceback.format_exc())
            record['stats'] = dict(o.stats)
            totals.update(o.stats)
            totals[record['status']] += 1
            results.append(record)
            log.write(json.dumps({'type':t,'representative':reps[t][0],'queries':o.queries})+'\n')
            if (idx+1-args.start)%25 == 0 or record['status'] != 'proved':
                print(idx+1,record['status'],dict(totals),round(time.monotonic()-begin,2),flush=True)
            if time.monotonic()-begin > 800:
                print('TIME LIMIT: batch incomplete',flush=True)
                break
    result = {'start':args.start,'stop':args.start+len(results),'inventory_size':len(types),
              'totals':dict(totals),'results':results,'seconds':time.monotonic()-begin,
              'maxrss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (HERE/f'result_{label}.json').write_text(json.dumps(result,indent=2))
    print(json.dumps({k:v for k,v in result.items() if k != 'results'}),flush=True)


if __name__ == '__main__':
    main()
