# runt.py list budget : T, T', S for every unprotected Delta element of the types in list (own orbit; no file orbit)
import sys,time
exec(open('sobs.py').read());exec(open('fast.py').read())
T0=time.time()
for i,l in enumerate(open(sys.argv[1])):
    if time.time()-T0>float(sys.argv[2]): print('STOP before',i);break
    th,W,y=l.strip().split('|')[:3];W=list(map(int,W.split(',')));y=list(map(int,y.split(',')));A=analyse(W,y)
    if not A['res']: print(i,th,'NO_UNPROTECTED ndelta',A['ndelta'])
    for q in A['res']:
        c,x,e=q['t'];S,ns=Scond(W,y,c,x,e);orb=q['orb'];tp=q['Tp'];bad=any((b in orb)!=(S[b][0] and S[b][1]) for b in S)
        print(i,th,','.join(map(str,W)),','.join(map(str,y)),c,x,e,'size',A['size'],'ndelta',A['ndelta'],'unprot',A['nunprot'],'side',ns,'orb',''.join(sorted(orb)),'T_ok' if q['T']==orb else 'T_FAIL','Tp',sum(tp),len(tp),'TP_FAIL' if not all(tp) else 'tp_ok','S',' '.join('%s:%d%d%d'%(b,b in orb,*S[b]) for b in('cx','ce')),'S_FAIL' if bad else 's_ok',flush=True)
