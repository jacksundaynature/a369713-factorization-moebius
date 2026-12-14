"""Replay certificates, compare independent coefficient formulas and small boundaries."""
import sys
sys.dont_write_bytecode=True
import glob,json,math,hashlib,time,resource
from comb_rank import rank
sys.path.insert(0,'../../clean-shapes-and-doubling/authors-185-186')
from doubling import action
sys.path.insert(0,'../../clean-shapes-and-doubling/referee-187')
from a_posets import make_poset,face_counts
from a_homology import direct
import sympy as sp
start=time.monotonic(); certs=[];entries=0
for fn in sorted(glob.glob('comb_certificate_*.json')):
    c=json.load(open(fn));mu=tuple(c['mu']);ws=list(map(tuple,c['words']));ix={w:i for i,w in enumerate(ws)}
    actual=[{int(j):a for j,a in row.items()} for row in c['rows']]
    expect=[{i:1} for i in range(len(ws))]
    for j,w in enumerate(ws):
        for v,a in action(w,len(mu)).items():
            i=ix[v];expect[i][j]=expect[i].get(j,0)+a
    for i,w in enumerate(ws):
        s=2 if w[0]==len(mu) else 1
        assert all(a%s==0 for a in expect[i].values())
        expect[i]={j:a//s for j,a in expect[i].items() if a}
    assert expect==actual,mu
    selected_cols=c['minor_cols']; ci={old:new for new,old in enumerate(selected_cols)}
    sub=[{ci[j]:a for j,a in actual[i].items() if j in ci} for i in c['minor_rows']]
    rk,_,_,det=rank(sub,c['result']['prime'])
    assert rk==c['result']['N_plus'] and det==c['result']['minor_det_mod_p'],mu
    assert rank(actual,1000033)[0]==rk
    entries+=len(ws)**2;certs.append(c['result'])
small=[]
for mu in [(1,),(2,),(3,),(4,),(2,1),(2,2),(3,1),(2,1,1)]:
    ps,up,down=make_poset(mu+(2,));active=((1<<len(ps))-1)^1^(1<<(len(ps)-1))
    data=dict(up=up,active=active,result=dict(fvector=face_counts(up,active)))
    out=direct(data);target=json.load(open('target_'+'_'.join(map(str,mu))+'.json'))
    assert {str(d):v['rank'] for d,v in out['homology'].items() if v['rank']}==target['betti_Q']
    assert not any(v['torsion'] for v in out['homology'].values())
    small.append(dict(mu=mu,cells=out['constructed']))
kr=json.load(open('PATH/TO/krstic/anc/homology/betti.json'))
comparisons=[];rows=[]
for fn in sorted(glob.glob('target_*.json')):
    t=json.load(open(fn));mu=t['mu'];key=','.join(map(str,sorted(t['shape'],reverse=True)))
    if key in kr:
        k=kr[key];assert k['poset_size']==t['poset_size'] and k['mu']==t['mobius']
        b=k['betti']['1000000007'];expected={str(i-1):v for i,v in enumerate(b) if v}
        assert expected==t['betti_Q'],(key,expected,t['betti_Q'])
        comparisons.append(key)
    c=json.load(open('comb_certificate_'+'_'.join(map(str,mu))+'.json'))['result']
    d=sum(mu)-1;beta=t['betti_Q'].get(str(d),0)
    rows.append(dict(mu=mu,d=d,N_plus=c['N_plus'],rank=c['rank_mod_p'],beta_top=beta,hK_dminus1=beta-c['rank_mod_p'],lower_Q={i:b for i,b in t['betti_Q'].items() if int(i)<d},mobius=t['mobius']))
z=sp.symbols('z');B=(1-z*z+z**3)/((1-z)*(1-z*z-z**4));P=(1/(1-z)**2+1/(1+z*z))/2
G=z**5*(1+z)/((1-z)*(1-z**4)*(1-z*z-z**4))
assert sp.cancel(B-P-G)==0
for a in range(1,13):
    row=next(r for r in rows if r['mu']==[a])
    assert int(sp.expand(sp.series(G,z,0,13).removeO()).coeff(z,a))==row['hK_dminus1']
files=glob.glob('*.py')+glob.glob('comb_certificate_*.json')+glob.glob('target_*.json')+['comb_brute_validation.json','lift_validation.json']
out=dict(certificate_count=len(certs),coefficient_entries_checked=entries,minor_replays=len(certs),second_prime=1000033,second_prime_is_prime=bool(sp.isprime(1000033)),first_prime_is_prime=bool(sp.isprime(1000003)),raw_boundary_checks=small,raw_boundary_cells=sum(r['cells'] for r in small),krstic_comparisons=comparisons,rows=rows,generating_function_identity=True,seconds=time.monotonic()-start,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,sha256={f:hashlib.sha256(open(f,'rb').read()).hexdigest() for f in files})
json.dump(out,open('verification189.json','w'),indent=2)
print(json.dumps({k:v for k,v in out.items() if k not in ['rows','sha256','krstic_comparisons']}))
print(json.dumps(rows))
