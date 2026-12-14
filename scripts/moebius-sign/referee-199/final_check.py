import hashlib,itertools,json,math,pathlib
from run_checks import cores
ROOT=pathlib.Path(__file__).resolve().parent
data={tuple(x['shape']):x for p in ROOT.glob('all_*.json') for x in [json.loads(p.read_text())]}
FA={(20,),(12,2),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3),(5,4,4,2)}
FB={(13,4),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3)}
FC={(22,),(14,2),(12,5),(7,6),(11,2,2)}
def contains(big,small):return len(big)>=len(small) and all(a>=b for a,b in zip(big,small))
def predecessors(sh):
    return {tuple(sorted((x for x in sh[:i]+(a-1,)+sh[i+1:] if x>=2),reverse=True)) for i,a in enumerate(sh)}
def minimal(shapes,key):
    bad=[sh for sh in shapes if data[sh][key]]
    return {sh for sh in bad if not any(t!=sh and contains(sh,t) for t in bad)}
summary={}
for n,expected_count,expected_pairs in [(10,41,2165827),(12,76,151110465),(13,100,882245760)]:
    shapes=[sh for mass in range(2,n+1) for sh in cores(mass)]
    assert all(sh in data for sh in shapes)
    assert len(shapes)==expected_count and sum(data[sh]['pairs'] for sh in shapes)==expected_pairs
    summary['cores_'+str(n)]=dict(shapes=len(shapes),pairs=sum(data[sh]['pairs'] for sh in shapes),minimalA=sorted(minimal(shapes,'badA')),minimalB=sorted(minimal(shapes,'badB')))
twos=[(n-b,b) for n in range(4,21) for b in range(2,n//2+1)]
assert all(sh in data for sh in twos)
summary['two']=dict(shapes=len(twos),pairs=sum(data[sh]['pairs'] for sh in twos),minimalA=sorted(minimal(twos,'badA')),minimalB=sorted(minimal(twos,'badB')))
for n in range(1,31):
    r=data[n,]
    assert (r['badA']==0)==(n<=19)
    assert r['badB']==0
    assert (r['badC']==0)==(n<=21)
    for key in 'ABC':assert (r['bad'+key]==0 and r['zero'+key]==0)==(n<=2)
summary['one']=dict(shapes=30,pairs=sum(data[n,]['pairs'] for n in range(1,31)),through22_pairs=sum(data[n,]['pairs'] for n in range(1,23)))
for key,forbidden in [('A',FA),('B',FB)]:
    assert minimal(data,'bad'+key)==forbidden
    for sh in forbidden:
        for p in predecessors(sh):assert not p or data[p]['bad'+key]==0,(sh,p,key)
    for sh,r in data.items():assert (r['bad'+key]>0)==any(contains(sh,f) for f in forbidden),(sh,key)
summary['minimalA']=sorted(FA);summary['minimalB']=sorted(FB)
for sh in FC:
    assert data[sh]['badC']>0
    # C is not hereditary: inspect every proper core subshape individually.
    for mass in range(2,sum(sh)+1):
        for p in cores(mass):
            if p!=sh and contains(sh,p):assert data[p]['badC']==0,(sh,p)
for sh,r in data.items():
    if len(sh)==2 and 2<=sh[1]<=7:
        a,b=sh;limit={2:13,3:13,4:13,5:11,6:6,7:6}[b]
        assert (r['badC']==0)==(a<=limit)
        if a<=limit:assert (r['zeroC']==0)==(math.gcd(a,b)<=2)
negative_seeds=[]
for b,values in [(2,range(14,16)),(3,range(14,17)),(5,range(12,17)),(6,range(7,13)),(7,range(7,14))]:
    for a in values:
        w=data[a,b]['witnessC'];assert w and (-1)**w['rank']*w['mu']<0
        negative_seeds.append(dict(shape=(a,b),**w))
(ROOT/'negative_residue_seeds.json').write_text(json.dumps(negative_seeds,indent=2))
for sh in [(19,),(11,4),(5,4,4),(7,2,2,2),(6,4,2,2),(5,4,3,2),(4,4,4,2)]:assert data[sh]['badA']==0
for sh in [(12,4),(5,4,4,2)]:assert data[sh]['badB']==0
second=json.loads((ROOT/'second_engine.json').read_text());assert len(second)==8
pointed=json.loads((ROOT/'pointed_results.json').read_text());assert len(pointed)==6
summary['pointed']={k:sum(r[k] for r in pointed) for k in ['elements','intervals','formula2','formula4','formula6']}
scalar=json.loads((ROOT/'scalar_results.json').read_text());assert [r['n'] for r in scalar]==list(range(22,46))
assert all((-1)**r['rank']*r['mu']<0 for r in scalar)
rows=json.loads((ROOT/'row_comparison.json').read_text());assert len(rows)==81
summary['gf_coefficients']=sum(r['gf'] for r in rows)
summary['table_coefficients']=sum(not r['gf'] for r in rows)
summary['all_interval_shapes']=len(data);summary['all_interval_pairs']=sum(r['pairs'] for r in data.values())
summary['directly_evaluated_pairs']=sum(r['evaluated'] for r in data.values())
summary['comparison_six_pairs']=sum(r['pairs'] for r in second[:6])
summary['pass']=True
summary['hashes']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.iterdir() if p.suffix in ['.cpp','.py','.json'] and p.name!='verification.json'}
(ROOT/'verification.json').write_text(json.dumps(summary,indent=2))
print(json.dumps({k:v for k,v in summary.items() if k!='hashes'},indent=2))
