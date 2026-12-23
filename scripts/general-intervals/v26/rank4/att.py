# Section 4 invariants claimed in ANS-349 for attachment covers
exec(open('r4.py').read().split("if __name__")[0])
C=Counter()
for c in range(2,15):
    for x in range(1,c):
        e=2*c-x
        for h in range(1,46):
            for side,y in (('3c',[2*c,3*c+h]),('2c',[2*c+h,3*c])):
                W=[c,c,c,x,e,h]
                if not sumfree_reduced(W,y): continue
                d=Diag(W,y);top=d.I.ix[key(y)];ty=Counter(NAME.get(d.ptype(v),'?') for v in range(len(d.I.E)) if d.Prk[v]==3)
                if side=='3c': ok=ty['aabc']+ty['abcd']>0;kind='3c'
                elif h==c: ok=len(d.I.E)==14 and len(d.R)==1;kind='2c h=c'
                elif h in(x,e): ok=ty['E']>0;kind='2c h=x/e'
                else: ok=ty['T_BC']>0 and ty['H']>=2;kind='2c new h'
                C[(kind,ok)]+=1
print(dict(C))
