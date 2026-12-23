"""Exact obstruction certificates for the remaining top matchings."""
from itertools import permutations
import json
from math import gcd
import sympy as sp
from referee_gluings import ROOT, DATA, SRC, vector

def rows_for(a,b,p):
    return [[x-y for x,y in zip(vector(g),vector(b[p[i]]))] for i,g in enumerate(a)]

def witness(rows, phi):
    null=[]
    for b in sp.Matrix(rows).nullspace():
        den=sp.ilcm(*[x.q for x in b])
        null.append(tuple(int(x*den) for x in b))
    for i in range(10):
        for j in range(i):
            if all(b[i]==b[j] for b in null):
                return {'kind':'equal_values','indices':[i,j]}
    for g in sorted(set(phi.values())):
        v=vector(g)
        sums=[sum(x*y for x,y in zip(v,b)) for b in null]
        for i in range(10):
            if all(s==b[i] for s,b in zip(sums,null)):
                return {'kind':'not_sum_free','group':g,'index':i}
    return None

def main():
    result=json.loads((ROOT/'gluing_result.json').read_text())
    certificates=[]
    unresolved=0
    for k,case in enumerate(result['survivors']):
        target=case['target']; phi={int(g):h for g,h in case['map'].items()}
        clauses=[]
        for fibre in DATA['fibres']:
            for f in fibre[1:]:
                a=set(phi[g] for g in fibre[0]); b=set(phi[g] for g in f)
                clauses.append((fibre[0],f,sorted(a-b),sorted(b-a)))
        for match in case['failures']:
            rows=[r for i,p in enumerate(match) for r in rows_for(target[0],target[i+1],p)]
            found=False
            for f,g,a,b in clauses:
                cert=[]
                for p in permutations(range(len(b))):
                    w=witness(rows+rows_for(a,b,p),phi)
                    if w is None: break
                    cert.append({'matching':p,'witness':w})
                else:
                    found=True
                    certificates.append({'survivor':k,'top_matchings':match,'source_families':[f,g],
                                         'image_unmatched_groups':[a,b],'certificates':cert})
                    print('survivor',k,'top',match,'excluded_by_one_fibre',f,g,'matchings',len(cert))
                    break
            if not found:
                unresolved+=1
                print('UNRESOLVED',k,match)
    print('additional_exclusions',len(certificates),'unresolved',unresolved)
    (ROOT/'equation_result.json').write_text(json.dumps({'certificates':certificates,'unresolved':unresolved},indent=2)+'\n')
    assert unresolved==0

if __name__=='__main__': main()
