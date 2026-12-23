"""control: known sum-free Delta cases (paper table 9.43, example 9.74)"""
import sys;from mark353 import *
def main():
    for W,y in [((1,3,3,3,5),(6,9)),((1,1,1,3,3,3,5),(2,6,9)),((1,2,5,5,5,8,12),(10,13,15)),((1,3,3,3,3,3,5),(6,6,9)),((3,3,3,3,4,4,4,5),(8,9,12)),((1,3,3,3,3,5),(9,9))]:
        A=X(W,y,reals(W,y));P0=Ivl(W,y);assert set(P0.rk)==set(A.rk) and all(P0.lc[Z]==A.lc[Z] for Z in A.rk)
        st=Counter()
        for b in isos(A,A):
            mv=moved(A,A,b);l=lift(A,A,b);assert l==(not mv);st['aut']+=1
            if mv: correct(A,A,b,st)
            else: st['lifts']+=1
        print(W,y,len(A.rk),len(A.D),[unprot(A,t) for t in A.marks],dict(st))
main()
