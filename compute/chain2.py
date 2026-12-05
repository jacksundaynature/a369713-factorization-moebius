import subprocess, sys
exec(open('chain.py').read().split('ok=bad=0')[0])
ok=bad=0; ex=[]
LO,HI,WLO,WHI,A=map(int,sys.argv[1:6])
for a in range(1,A+1):
    for nu in cwr(range(LO,HI+1),a):
        nu=tuple(sorted(nu,reverse=True))
        for w in cwr(range(WLO,WHI+1),a):
            w=tuple(sorted(w,reverse=True))
            if not le(nu,w): continue
            m=mu(nu,w); c=g(nu,w)
            if m==c: ok+=1
            else:
                bad+=1
                if len(ex)<5: ex.append((nu,w,m,c))
print('ok',ok,'bad',bad,ex)
