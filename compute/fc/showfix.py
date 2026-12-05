import sys
sys.argv=[sys.argv[0],'2','2']
exec(open('invol.py').read().split("a=int(sys.argv[1])")[0])
def fixed_walks(a,n):
    return [w for w in walks(a,n) if toggle(w,n) is None]
import sys as S
a=int(S.argv2[0]) if False else None
