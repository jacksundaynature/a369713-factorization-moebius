"""Exact search for pairs of types of the same mass with equal numbers of partitions into at most 2 and
at most 3 blocks. Usage: python3 three.py 3 62 (about half a minute)."""
import sys,time
N0,N1=int(sys.argv[1]),int(sys.argv[2]); t0=time.time()
for n in range(N0,N1+1):
    seen={}; cnt=0; hit=[]
    def rec(rem,mx,p2,p3,q3,ev,th,sig):
        global cnt
        if rem==0:
            cnt+=1; key=((p2+ev)//2,(p3+3*q3+2*th)//6)
            if key in seen: hit.append((seen[key],sig))
            else: seen[key]=sig
            return
        for e in range(min(rem,mx),0,-1):
            rec(rem-e,e,p2*(e+1),p3*((e+1)*(e+2)//2),q3*(e//2+1),ev&(e%2==0),th&(e%3==0),sig+(e,))
    rec(n,n,1,1,1,1,1,())
    print(n,cnt,'not separated by 2 and 3 blocks:',hit,'%.0f s'%(time.time()-t0),flush=True)
    if time.time()-t0>420: break
