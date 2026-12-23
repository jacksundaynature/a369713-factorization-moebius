"""Read-only audit of saved author logs; does not rerun the searches."""
import ast
import json
import re
from pathlib import Path

root = Path('../../author')

def rows(name):
    result = []
    for line in (root/name if (root/name).exists() else Path('../../../v29/author')/name).read_text().splitlines():
        m = re.match(r'^(\d+) (.+)$', line)
        if m:
            result.append((int(m[1]),m[2]))
    return result

def count(name,key):
    return sum(n for n,k in rows(name) if k == key)

out = {}
names = ['testW_C2b.log','testW_C3.log','testW_C4.log']
ww=[]
for name in names:
    cats = []
    for n,k in rows(name):
        if k.startswith("('units'"):
            t=ast.literal_eval(k)
            cats.append((n,dict(zip(t[::2],t[1::2]))))
    good=sum(n for n,d in cats if d['units'] and d["X,X' both nonempty"] and d['Q_U'])
    meeting=sum(n for n,d in cats if d['units'] and d["X,X' both nonempty"]
                and d['Q_U'] and d['a unit meets an expansion'])
    assert not any(d['Q_U'] and not d["single (B')"] for n,d in cats)
    ww.append({'log':name,'directed_pairs':count(name,'pairs'),
               'maps':count(name,'maps'),'skipped_directed_pairs':count(name,'skipped'),
               'both_sides_units_Q':good,'both_sides_units_Q_meeting':meeting})
assert sum(r['directed_pairs'] for r in ww)==246
assert sum(r['both_sides_units_Q'] for r in ww)==36
assert sum(r['both_sides_units_Q_meeting'] for r in ww)==16
out['testW_census']=ww
out['testW_random_pairs']=count('testW_1.log','pairs')
assert out['testW_random_pairs']==3187
v=[]
for i in range(1,5):
    name=f'testV_{i}.log'
    rr={'pairs':count(name,'pairs'),'Nstar':count(name,'N*'),
        'Bprime_recognized_after_Nstar_failure':count(name,"B'"),
        'none_recognized':count(name,'none'),
        'skipped_more_than_12_admissible_sets':count(name,'skipped: many X')}
    rr['R_after_failed_recognition']=sum(n for n,k in rows(name) if k.startswith('R only') or k.startswith("('R only"))
    v.append(rr)
assert [r['pairs'] for r in v]==[4931,4919,4810,4847]
assert sum(r['pairs'] for r in v)==19507
assert [r['R_after_failed_recognition'] for r in v]==[8,6,2,12]
out['testV']=v
out['testU_final_run']={k:count('testU_3.log',k) for k in ['moves with Q', '("alpha\' is (N*)", True)']}
assert out['testU_final_run']['moves with Q']==110
assert out['testU_final_run']['("alpha\' is (N*)", True)']==117
f4=[]
for name in ['testF4_C.log','testF4_L.log']:
    for n,k in rows(name):
        if k.startswith("('C',") or k.startswith("('L',"):
            f4.append((n,ast.literal_eval(k)))
assert sum(n for n,t in f4)==34080
assert sum(n for n,t in f4 if t[6])==33901
out['F4']={'census_pairs':count('testF4_C.log','pairs'),
           'random_pairs':count('testF4_L.log','pairs'),
           'cases':sum(n for n,t in f4),'equivalence_preserved':sum(n for n,t in f4 if t[6])}
r=[{k:count(f'testR_{i}.log',k) for k in ['pairs','N*','R','flip * single','UNEXPLAINED']}
   for i in range(1,5)]
totals={k:sum(row[k] for row in r) for k in r[0]}
assert totals == {'pairs':10097,'N*':15427,'R':1072,'flip * single':3468,'UNEXPLAINED':272}
assert sum(totals[k] for k in ['N*','R','flip * single','UNEXPLAINED'])==20239
out['testR_totals']=totals
r2=[]
for i in range(1,5):
    name=f'testR2_{i}.log'
    cats=[(n,ast.literal_eval(k)) for n,k in rows(name) if k.startswith("('uuu<->")]
    r2.append({'pairs':count(name,'pairs'),'unrecognized':count(name,'UNEXPLAINED'),
               'power_form':sum(n for n,t in cats if t[1:]==(True,True,True)),
               'other_form':sum(n for n,t in cats if t[1:]==(False,False,False))})
assert sum(r['pairs'] for r in r2)==10572
assert sum(r['unrecognized'] for r in r2)==292
assert sum(r['power_form'] for r in r2)==280
assert sum(r['other_form'] for r in r2)==12
out['testR2']=r2
Path('audit_results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
