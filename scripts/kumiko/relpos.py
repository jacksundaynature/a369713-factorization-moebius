"""(真 σ, 答え τ) ∈ Π_n×Π_n の S_n 軌道(=答えの真に対する相対位置)の数。
= 交わり行列 (|σ_i ∩ τ_j|) を行・列の置換で割った類 = 総和 n、零行零列なしの非負整数行列の類。"""
from kumiko_core import *
from itertools import permutations
import sys

def canon_matrix(M):
    r=len(M); c=len(M[0])
    best=None
    for pr in permutations(range(r)):
        rows=[M[i] for i in pr]
        cols=sorted(zip(*rows))
        key=tuple(cols)
        if best is None or key<best: best=key
    return best

def orbits(n):
    P=[canon_partition(p) for p in set_partitions(range(n))]
    seen=set()
    for s in P:
        for t in P:
            M=[[len(set(a)&set(b)) for b in t] for a in s]
            seen.add(canon_matrix(M))
    return len(seen)

print([orbits(n) for n in range(1,int(sys.argv[1])+1)])
