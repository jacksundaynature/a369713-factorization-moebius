import sys, itertools
def maximal_chains(bottom, top, covers, label):
    # covers(y) -> list of z covering y ; label(y,z) comparable
    out=[]
    def dfs(y, path, labs):
        if y==top: out.append((tuple(labs),tuple(path))); return
        for z in covers(y):
            dfs(z, path+[z], labs+[label(y,z)])
    dfs(bottom,[bottom],[])
    out.sort()
    return [p for _,p in out]
def critical_count(chains):
    n=len(chains[0])-1   # length
    interior=list(range(1,n))
    earlier_sets=[]   # sets of elements (frozenset of chain elements) of earlier chains
    from collections import defaultdict
    # index: for quick check "C\S subset of some earlier chain": store earlier chains as sets
    crit=defaultdict(int)
    for j,C in enumerate(chains):
        # skipped intervals: consecutive interior positions a..b
        skipped=[]
        for a in interior:
            for b in range(a,n):
                rest=set(C[:a])|set(C[b+1:])
                if any(rest<=E for E in earlier_sets):
                    skipped.append((a,b))
        # minimal
        msi=[I for I in skipped if not any(J!=I and J[0]>=I[0] and J[1]<=I[1] for J in skipped)]
        # truncation
        J=[]; cur=sorted(msi)
        covered=set()
        while cur:
            cur.sort()
            first=cur[0]; J.append(first)
            covered|=set(range(first[0],first[1]+1))
            new=[]
            for I in cur[1:]:
                lo=max(I[0],first[1]+1)
                if lo<=I[1]: new.append((lo,I[1]))
            # keep minimal
            cur=[I for I in set(new) if not any(K!=I and K[0]>=I[0] and K[1]<=I[1] for K in new)]
        if covered==set(interior) and (J or n<=1):
            crit[len(J)-1]+=1
        earlier_sets.append(set(C))
    return dict(crit)
if __name__=="__main__":
    # test on set partition lattice Pi_n, EL labeling of Bjorner-Wachs style
    n=int(sys.argv[1])
    def tupc(P): return tuple(sorted(tuple(sorted(b)) for b in P))
    bottom=tupc([[i] for i in range(n)]); top=tupc([list(range(n))])
    def covers(P):
        res=[]; P=list(P)
        for i in range(len(P)):
            for j in range(i+1,len(P)):
                Q=P[:i]+P[i+1:j]+P[j+1:]+[tuple(sorted(P[i]+P[j]))]
                res.append(tupc(Q))
        return res
    def label(P,Q):
        # merged blocks: find new block
        new=[b for b in Q if b not in P][0]
        parts=[b for b in P if b not in Q]
        return (max(min(b) for b in parts), new)
    ch=maximal_chains(bottom,top,covers,label)
    print("Pi_%d chains"%n,len(ch),"critical",critical_count(ch))
