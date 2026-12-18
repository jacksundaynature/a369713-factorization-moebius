"""Print all reported counts directly from retained certificates."""
import sys,os,json
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'prev'))
from engine import Pair
from collections import Counter,defaultdict
from itertools import combinations
from engine import isomorphism

def main():
    data=json.load(open('rank4-census.json'));rs=data['records'];by=defaultdict(list);classes=defaultdict(list)
    for r in rs:
        p=Pair(r['w'],r['y']);sh=tuple(sorted({tuple(sorted(map(len,x),reverse=True)) for x in p.realizations}))
        by[sh].append(r);classes[r['iso']].append(r)
    print('TOTAL',json.dumps(dict(presentations=len(rs),injective=sum(r['injective'] for r in rs),noninjective=sum(not r['injective'] for r in rs),iso_classes=data['iso_classes'],components=data['components'],unresolved=len(data['unresolved']),base_realizations=sum(s['stats']['base_realizations'] for s in data['sources']),admissible_spaces=sum(s['stats']['admissible_spaces'] for s in data['sources']))))
    for sh,rr in sorted(by.items()):
        print('SHAPE',sh,json.dumps(dict(presentations=len(rr),noninjective=sum(not r['injective'] for r in rr),classes=len({r['iso'] for r in rr}),noninjective_classes=len({r['iso'] for r in rr if not r['injective']}),components=len({r['component'] for r in rr}))))
    for c,rr in classes.items():
        assert len({r['injective'] for r in rr})==1
        assert len({r['rho'] for r in rr})==1
        assert len({(r['D'],repr(r['fiber_profile'])) for r in rr})==1
    print('LOCAL_GLUING_COMPONENTS',len(rs)-data['counts']['edges_i'])
    print('DIAGRAM_INVARIANTS_CONSTANT_ON_ALL_CLASSES',len(classes))
    print('CLASSES_BY_INJECTIVITY',dict(Counter('injective' if rr[0]['injective'] else 'noninjective' for rr in classes.values())))
    print('CLASSES_BY_RHO',dict(sorted(Counter(rr[0]['rho'] for rr in classes.values()).items())))
    print('PRESENTATIONS_BY_RHO',dict(sorted(Counter(r['rho'] for r in rs).items())))
    print('PROPER_NONTRIVIAL_FIBERS',sum(bool(r['key'][2]) for r in rs))
    five=defaultdict(set)
    for r in rs:
        if len(r['w'])==5:five[tuple(sorted(Counter(r['w']).values(),reverse=True))].add(r['iso'])
    print('FIVE_BLOCK_MULTIPLICITIES',[(k,len(v)) for k,v in sorted(five.items(),reverse=True)])
    print('NONINJECTIVE_CLASS_BLOCK_COUNTS',dict(Counter(tuple(sorted({len(r['w']) for r in rr})) for rr in classes.values() if not rr[0]['injective'])))
    old=defaultdict(set)
    for r in rs:old[repr(r['key'][:2])].add(repr(r['key'][2]))
    print('REALIZATION_TYPES',len(old),'WITH_MULTIPLE_FIBER_TYPES',sum(len(s)>1 for s in old.values()),'MAX_FIBER_TYPES_PER_REALIZATION_TYPE',max(map(len,old.values())))
    print('ALL_COUNTS',json.dumps(data['counts']))
    # Independent explicit example of why realizations alone do not suffice.
    for w in ((11,12,12,13,30),(11,12,12,14,30)):
        p=Pair(w,(sum(w),));fib=defaultdict(list)
        for f in p.families():fib[p.evaluate(f)].append(f)
        print('FIBER_EXAMPLE',json.dumps(dict(w=w,y=p.y,reduced=p.reduced,sumfree=p.sumfree,rho=len(p.realizations),D=len(p.families()),profile=p.poset().profile,nontrivial=[dict(z=z,families=f) for z,f in fib.items() if len(f)>1])))
    # Separately rerun every potentially ambiguous pair of class representatives.
    reps=[Pair(rr[0]['w'],rr[0]['y']) for rr in classes.values()];tests=0
    for p,q in combinations(reps,2):
        if p.poset().profile!=q.poset().profile:continue
        tests+=1;assert isomorphism(p.poset(),q.poset()) is None
    print('CLASS_REP_NONSEQUALITY_PASS',tests)
    if os.path.exists('crosscheck-1-12.json'):
        bounded=json.load(open('crosscheck-1-12.json'))
        missing=sorted(set(classes)-{int(c) for c in bounded['small_reps']})
        for c in missing:
            r=min(classes[c],key=lambda r:(max(r['w']),r['w']))
            print('NOT_SEEN_IN_1_TO_12',json.dumps({k:r[k] for k in ('w','y','rho','D','profile','iso','injective','key')}))
    for n in range(5,9):
        x=json.load(open(f'enum-{n}-0-None.json'));print('ENUM_RESOURCES',n,x['elapsed'],x['maxrss'])
    for path in ('rank4-census.json','rank4-audit-initial.json','rank4-audit.json','rank4-catalog-check.json','crosscheck-1-8.json','crosscheck-1-12.json'):
        if os.path.exists(path):
            x=json.load(open(path));print('RESOURCES',path,x['elapsed'],x['maxrss'])
if __name__=='__main__':main()
