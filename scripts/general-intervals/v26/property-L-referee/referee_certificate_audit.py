"""Replay equation certificates with a separate rational-elimination routine."""
from fractions import Fraction
import inspect
import json
import sympy as sp
from referee_equations import rows_for
from referee_gluings import ROOT, vector
import lowrank_check as low

def contains(rows,v):
    a=[list(map(Fraction,r)) for r in rows]
    k=0
    for j in range(len(v)):
        p=next((p for p in range(k,len(a)) if a[p][j]),None)
        if p is None: continue
        a[k],a[p]=a[p],a[k]
        d=a[k][j]; a[k]=[x/d for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                d=a[i][j]; a[i]=[x-d*y for x,y in zip(a[i],a[k])]
        k+=1
    z=list(map(Fraction,v))
    for r in a[:k]:
        j=next(j for j,x in enumerate(r) if x)
        d=z[j]; z=[x-d*y for x,y in zip(z,r)]
    return not any(z)

def witness_vector(cert):
    if cert['kind']=='equal_values':
        i,j=cert['indices']
        return [int(k==i)-int(k==j) for k in range(10)]
    return [x-int(k==cert['index']) for k,x in enumerate(vector(cert['group']))]

def main():
    a=json.loads((ROOT/'gluing_result.json').read_text())
    b=json.loads((ROOT/'equation_result.json').read_text())
    n=0
    for case in a['survivors']:
        target=case['target']
        for cert in case['certificates']:
            rows=[r for i,p in enumerate(cert['permutations']) for r in rows_for(target[0],target[i+1],p)]
            assert contains(rows,cert['vector'])
            n+=1
    for block in b['certificates']:
        target=a['survivors'][block['survivor']]['target']
        rows=[r for i,p in enumerate(block['top_matchings']) for r in rows_for(target[0],target[i+1],p)]
        x,y=block['image_unmatched_groups']
        for cert in block['certificates']:
            assert contains(rows+rows_for(x,y,cert['matching']),witness_vector(cert['witness']))
            n+=1
    assert n==8*212+32*6
    print('rank7 rational obstruction certificates replayed:',n)
    source=inspect.getsource(low.run).replace('def run():','def audited_run():',1)
    source+='    return states, good, Rlist\n'
    ns=dict(vars(low)); exec(compile(source,'<lowrank_audit>','exec'),ns)
    states,_,_=ns['audited_run']()
    for s in states:
        rows=[r for _,r in s]
        rr,pivots=sp.Matrix(rows).rref()
        assert len(pivots)==len(s)
        canonical=tuple(low.primitive(tuple(int(x*sp.ilcm(*[y.q for y in r])) for x in r))
                        for r in rr.tolist() if any(r))
        assert canonical==s
    print('low-rank state bases independently normalized with SymPy:',len(states))

if __name__=='__main__': main()
