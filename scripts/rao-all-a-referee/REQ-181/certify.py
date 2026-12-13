"""A second elimination implementation produces checkable Farkas witnesses.

It starts from the original, unreduced type constraints.  It never uses
the first oracle's RREF, transformed constraints, comparisons, or cache.
"""
import argparse
from functools import reduce
import gzip
import json
from math import gcd
from pathlib import Path
import resource
import time
from proofcheck import domain,counterconditions,verify_query


def trim(rows):
    unique = {}
    for a,w in rows:
        if not any(a[:-1]):
            if a[-1]<0:
                return w
            continue
        d = reduce(gcd,a,0)
        key = tuple(v//d for v in a)
        if key not in unique or sum(w)<sum(unique[key][1]):
            unique[key] = a,w
    return list(unique.values())


def combine(p, q, ap, aq, j):
    a = tuple(ap*x+aq*y for x,y in zip(p[0],q[0]))
    w = tuple(ap*x+aq*y for x,y in zip(p[1],q[1]))
    assert a[j] == 0
    a = a[:j]+a[j+1:]
    d = reduce(gcd,a+w,0)
    if d>1:
        a,w = tuple(v//d for v in a),tuple(v//d for v in w)
    return a,w


def refute(system):
    m = len(system)
    rows = [(row,tuple(int(i==j) for i in range(m))) for j,row in enumerate(system)]
    while True:
        rows = trim(rows)
        if isinstance(rows,tuple):
            return rows
        if not rows:
            raise ValueError('Countercondition is rationally feasible')
        n = len(rows[0][0])-1
        # Prefer substitution by an explicit equality pair, using only
        # nonnegative combinations of the two directed inequalities.
        lookup = {}
        pair = None
        for p in rows:
            d = reduce(gcd,p[0],0)
            key = tuple(v//d for v in p[0])
            opp = tuple(-v for v in key)
            if opp in lookup:
                pair = p,lookup[opp]
                break
            lookup[key] = p
        if pair:
            p,q = pair
            j = next(i for i in range(n) if p[0][i])
            if p[0][j]<0:
                p,q = q,p
            new = []
            for r in rows:
                c = r[0][j]
                if not c:
                    new.append((r[0][:j]+r[0][j+1:],r[1]))
                else:
                    e = q if c>0 else p
                    d = gcd(abs(e[0][j]),abs(c))
                    new.append(combine(r,e,abs(e[0][j])//d,abs(c)//d,j))
        else:
            j = min(range(n),key=lambda i:sum(r[0][i]>0 for r in rows)*sum(r[0][i]<0 for r in rows))
            pos = [r for r in rows if r[0][j]>0]
            neg = [r for r in rows if r[0][j]<0]
            new = [(r[0][:j]+r[0][j+1:],r[1]) for r in rows if not r[0][j]]
            for p in pos:
                for q in neg:
                    d = gcd(p[0][j],-q[0][j])
                    new.append(combine(p,q,-q[0][j]//d,p[0][j]//d,j))
        rows = new


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('query_file',type=Path)
    parser.add_argument('--verify-only',action='store_true')
    args = parser.parse_args()
    begin = time.monotonic()
    src = args.query_file
    out = src.with_name(src.name.replace('queries_','proofs_'))
    counts = dict(types=0,queries=0,refutations=0)
    if args.verify_only:
        with gzip.open(src,'rt') as qf,gzip.open(out,'rt') as pf:
            for line in qf:
                r,p = json.loads(line),json.loads(next(pf))
                assert r['type']==p['type'] and r['queries']==p['queries']
                assert len(r['queries'])==len(p['proofs'])
                for q,proof in zip(r['queries'],p['proofs']):
                    counts['refutations']+=verify_query(r['type'],q,proof)
                    counts['queries']+=1
                counts['types']+=1
            assert next(pf,None) is None
    else:
        with gzip.open(src,'rt') as qf,gzip.open(out,'wt') as pf:
            for line in qf:
                r = json.loads(line)
                base = domain(r['type'])
                proofs = []
                cache = {}
                for query in r['queries']:
                    pp = []
                    for extra in counterconditions(*query):
                        if extra not in cache:
                            cache[extra] = refute(base+extra)
                        pp.append(cache[extra])
                    counts['refutations']+=verify_query(r['type'],query,pp)
                    counts['queries']+=1
                    proofs.append(pp)
                pf.write(json.dumps({'type':r['type'],'queries':r['queries'],'proofs':proofs})+'\n')
                counts['types']+=1
                if counts['types']%100==0:
                    print(counts,round(time.monotonic()-begin,2),flush=True)
                if time.monotonic()-begin>800:
                    raise RuntimeError('800 second batch limit')
    counts.update(seconds=time.monotonic()-begin,maxrss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print(counts,flush=True)
    target = src.with_name(src.name.replace('queries_','verified_' if args.verify_only else 'certified_').replace('.jsonl.gz','.json'))
    target.write_text(json.dumps(counts,indent=2))


if __name__ == '__main__':
    main()
