#!/bin/bash
# usage: stressM.sh nu K  -> computes c_nu and c_{2^l} up to K, prints A at last windows
nu=$1; K=$2; l=$(echo $nu | tr ',' '\n' | wc -l | tr -d ' ')
two=$(python3 -c "print(','.join(['2']*$l))")
[ -f cM_$two_$K.txt ] || ./nrowg2 $two $K > cM_${two}_$K.txt 2>/dev/null
./nrowg2 $nu $K > cM_${nu}_$K.txt 2>/dev/null
python3 - "$nu" "$two" "$K" <<'PY'
import sys,math
nu,two,K=sys.argv[1],sys.argv[2],int(sys.argv[3])
n=sum(map(int,nu.split(','))); l=len(nu.split(','))
a={int(x.split()[0])+n:int(x.split()[1]) for x in open(f'cM_{nu}_{K}.txt')}
b={int(x.split()[0])+2*l:int(x.split()[1]) for x in open(f'cM_{two}_{K}.txt')}
out=[]
for k in range(K-20,K+1,5):
    if k-n<0: continue
    den=max(abs(b.get(kk,0)) for kk in range(k-3,k+1)); num=abs(a.get(k,0))
    if den: out.append((k,num/den))
mx=max(r for _,r in out)
print(nu,'|nu|',n,'l',l,'A(k) for k=K-20..K:',[(k,round(r,3)) for k,r in out],'log maxA/|nu| = %.3f'%(math.log(mx)/n if mx>0 else 0))
PY
