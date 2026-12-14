"""Exact integer partition and distinguished-colour rank scans."""
import csv,json,math,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def check(shape,w,fl,summary):
    failures=[]
    for i in range(1,len(w)-1):
        if w[i]*w[i]<w[i-1]*w[i+1]:
            failures.append(i+1)
            fl.writerow([','.join(map(str,shape)),i+1,w[i-1],w[i],w[i+1]])
    down=False;unim=True
    for a,b in zip(w,w[1:]):
        if a>b:down=True
        elif a<b and down:unim=False
    summary['shapes']+=1;summary['lc_failure_shapes']+=bool(failures)
    summary['lc_failure_positions']+=len(failures)
    if not unim:summary['unimodal_failures'].append(shape)
    return failures

def main():
    start=time.monotonic();A=2000
    P=[[0]*(a+1) for a in range(A+1)];P[0][0]=1
    for a in range(1,A+1):
        for k in range(1,a+1):
            P[a][k]=P[a-1][k-1]+(P[a-k][k] if k<=a-k else 0)
    summary={}
    with (ROOT/'parent_lc_failures.csv').open('w') as f:
        fl=csv.writer(f);fl.writerow(['shape','k','W_previous','W_k','W_next'])
        s={'shapes':0,'lc_failure_shapes':0,'lc_failure_positions':0,'unimodal_failures':[]}
        for a in range(1,A+1):check((a,),P[a][1:],fl,s)
        summary['one_colour_1_to_2000']=s
        A=500;J=12
        Q=[P[a]+[0]*(A+1-len(P[a])) for a in range(A+1)]
        S=[[0]*(J+1) for _ in range(J+1)];S[0][0]=1
        for j in range(1,J+1):
            for r in range(1,j+1):S[j][r]=S[j-1][r-1]+r*S[j-1][r]
        W=[None]+[[[0]*(a+j+1) for a in range(A+1)] for j in range(1,J+1)]
        for r in range(1,J+1):
            for a in range(1,A+1):
                for k in range(a+1):Q[a][k]+=Q[a-1][k]
            for j in range(r,J+1):
                c=S[j][r]
                for a in range(1,A+1):
                    row=W[j][a]
                    for k in range(a+1):row[k+r]+=c*Q[a][k]
        with (ROOT/'parent_marked_rows.jsonl').open('w') as out:
            for j in range(1,J+1):
                s={'shapes':0,'lc_failure_shapes':0,'lc_failure_positions':0,'unimodal_failures':[]}
                for a in range(1,A+1):
                    w=W[j][a][1:];check((a,)+(1,)*j,w,fl,s)
                    out.write(json.dumps({'a':a,'j':j,'W':w})+'\n')
                summary['a_1_to_500_j_'+str(j)]=s
        summary['modes']={}
        for a in [50,100,200,500]:
            summary['modes'][str(a)]={str(j):[i+1 for i,x in enumerate((P[a][1:] if j==0 else W[j][a][1:])) if x==max(P[a][1:] if j==0 else W[j][a][1:])] for j in [0,1,2,4,8,12]}
    summary['elapsed_seconds']=time.monotonic()-start
    (ROOT/'parent_summary.json').write_text(json.dumps(summary,indent=2))
    print(json.dumps(summary,indent=2),flush=True)
if __name__=='__main__':main()
