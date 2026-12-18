from attack import *
from examples import c12, expected, replace_many
pairs={
'A':((3,)*5+(4,)*3,(6,9,12)),
'B':((3,)*4+(4,)*4,(8,8,12)),
'Ag':((1,)*5+(10,)*3,(2,3,30)),
'Bg':((1,)*4+(10,)*4,(4,20,20)),
'C':((1,)*4+(10,)*3,(4,30))}
ps={}
for name,(w,y) in pairs.items():
    p=interval(w,y);ps[name]=p
    print(name,'blocks',len(w),'realizations',p['rs'],'elements',len(p['zs']),'value_injective',len(p['fams'])==len(p['zs']))
for a,b in [('A','Ag'),('B','Bg'),('Ag','C'),('Bg','C')]:
    assert iso(ps[a],ps[b]) is not None
    print('actual_iso',a,b,'PASS')
w,y=pairs['C'];rs=ps['C']['rs'];ms=group_set(rs)
for g in ((1,4,None),(10,3,None)):
    assert c12(rs,ms,g)==(True,True)
    ww,yy=replace_many(w,y,[g],1)
    assert set(realize(ww,yy))==expected(rs,[g],1)
    print('separated_in_C',g,'PASS')
