# usage: runf.py file.tsv start end budget_seconds [list of row numbers file]   : T, T', S for unprotected rows
import csv,time
import sys
exec(open('sobs.py').read())
exec(open('fast.py').read())
fn,a,b,bud=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]);mode=sys.argv[5] if len(sys.argv)>5 else 'full'
rows=[r for r in csv.DictReader(open(fn),delimiter='\t') if r['prot_a']=='0' and r['prot_b']=='0']
idx=[int(l) for l in open(sys.argv[6])] if len(sys.argv)>6 else range(len(rows))
T0=time.time()
for i in list(idx)[a:b]:
    if time.time()-T0>bud: print('STOP before row',i);break
    r=rows[i];W=list(map(int,r['W'].split(',')));y=list(map(int,r['y'].split(',')));c,x,e=sorted((int(r['x']),int(r['e']))) and (int(r['c']),*sorted((int(r['x']),int(r['e']))))
    nm={key((x,e)):'xe',key((c,x)):'cx',key((c,e)):'ce'}
    of={'xe'}|(set() if r['orbit_atoms']=='-' else {nm[key(map(int,p.split(',')))] for p in r['orbit_atoms'].split(';')})
    t0=time.time();S,ns=Scond(W,y,c,x,e)
    if mode=='full':
        A=analyse(W,y,only=(c,x,e));assert len(A['res'])==1;q=A['res'][0];orb=q['orb'];nu=A['nunprot'];nd=A['ndelta'];Tok=q['T']==orb;tp=q['Tp'];sz=A['size']
    else: orb=of;nd=nu=sz=-1;Tok=True;tp=[]
    ss=' '.join('%s:%d%d%d'%(b,b in orb,*S[b]) for b in('cx','ce'))
    bad=any((b in orb)!=(S[b][0] and S[b][1]) for b in S)
    print(i,r['type'],r['W'],r['y'],c,x,e,'size',sz,'ndelta',nd,'unprot',nu,'side',ns,'orb',''.join(sorted(orb)),'orb_ok' if orb==of else 'ORB_DIFF','T_ok' if Tok else 'T_FAIL','Tp',sum(tp),len(tp),'TP_FAIL' if not all(tp) else 'tp_ok','S',ss,'S_FAIL' if bad else 's_ok','%.1fs'%(time.time()-t0),flush=True)
