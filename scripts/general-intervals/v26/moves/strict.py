"""faithful integer forms: reduced sum-free, and the same type (128-bit hash of the canonical form, published tdiag.cpp) as the listed state"""
import random,subprocess
from fractions import Fraction
from math import lcm
from collections import Counter
from lib import *
def rref(rows,d):
    A=[[Fraction(x) for x in r] for r in rows];piv=[];r=0
    for c in range(d):
        p=next((i for i in range(r,len(A)) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r];A[r]=[x/A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]: A[i]=[a-A[i][c]*b for a,b in zip(A[i],A[r])]
        piv.append(c);r+=1
    return A,piv,[c for c in range(d) if c not in piv]
def typehash(lines,r):
    o=subprocess.run(['./tdiag','s',str(r)],input=''.join(l.rstrip('\n')+'\n' for l in lines),capture_output=True,text=True,check=True).stdout.split('\n')
    return [x.split('|')[1:7] for x in o if x]      # type, hI, hD, |I|, |D|, #R
def stateline(P):
    v=sorted(P.W and set(P.W));d=len(v);m=[P.W.count(x) for x in v];ix={x:i for i,x in enumerate(v)}
    rows=[[v[j] if c==0 else (-v[0] if c==j else 0) for c in range(d)] for j in range(1,d)]
    E=[sum(1<<(4*ix[x]) for x in g) for g in P.R[0]]
    return ' '.join(map(str,m))+'|'+' ; '.join(' '.join(map(str,r)) for r in rows)+' ;| '+' '.join(map(str,E))+'| '+' '.join(map(str,v))+'| '+str(len(P.R))
def integer(line,r,seed=3):
    want=typehash([line],r)[0];rng=random.Random(seed)
    s=line.split('|');m=list(map(int,s[0].split()));d=len(m)
    rel=[list(map(int,x.split())) for x in s[1].split(';') if x.strip()];gs=list(map(int,s[2].split()));A,piv,free=rref(rel,d)
    for tr in range(20000):
        K=30+tr//5;v=[Fraction(0)]*d
        for q in free: v[q]=Fraction(rng.randint(1,K))
        for i,c in enumerate(piv): v[c]=-sum(A[i][q]*v[q] for q in free)
        if min(v)<=0 or len(set(v))<d: continue
        q=lcm(*[x.denominator for x in v]);v=[int(x*q) for x in v]
        W=T(v[c] for c in range(d) for _ in range(m[c]));y=T(sum(v[c]*((g>>(4*c))&15) for c in range(d)) for g in gs)
        if set(W)&set(y) or len(reals(W,y))!=int(want[5]): continue
        try: P=Diag(W,y)
        except NotFaithful: continue
        if len(P.fib)!=int(want[3]) or len(P.D)!=int(want[4]): continue
        assert typehash([stateline(P)],r)[0]==want,'type hash differs'
        return W,y
    raise Exception('no faithful integer form')
