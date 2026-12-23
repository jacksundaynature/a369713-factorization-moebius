"""Reproduce the published defect, then test its one-line repair in memory."""
import importlib.util
from pathlib import Path
import signal
import sys
from collections import Counter

signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
signal.alarm(58)
root=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(root/'v26/moves-R'))
source=root/'v27/rplus/repl2.py'
spec=importlib.util.spec_from_file_location('published_repl2',source)
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

from packing import Diagram, canon

fixed=source.read_text().replace('g!=T((u,v))','(v is None or g!=T((u,v)))')
assert fixed != source.read_text()
ns={'__name__':'repl2_repaired'}
exec(compile(fixed,'repl2_repaired.py','exec'),ns)

for w,y,error,accepted in (([3]*3+[5,7],[9,12],True,True),
                           ([3]*4+[5,8],[12,13],True,True),
                           ([3]*4+[5,7],[12,12],True,False),
                           ([7]*3+[11],[32],False,True),
                           ([7]*4+[11],[39],False,True)):
    p=mod.Diag(tuple(w),tuple(y))
    try:
        mod.repl(p)
    except TypeError as exc:
        assert error
        print('ORIGINAL raises',w,y,type(exc).__name__,str(exc),flush=True)
    else:
        assert not error
    out=ns['repl'](p)
    assert bool(out) == accepted
    print('REPAIRED replacements',[(g,q.W,q.y,len(q.D)) for g,q in out],flush=True)
    for g,q in out:
        independent=Diagram(q.W,q.y)
        assert independent.d == q.D and independent.r == frozenset(q.R)

for u,v in ((3,None),(3,5)):
    g=canon([u]*3+([] if v is None else [v]))
    for h in mod.subs(g):
        if len(h)<2:
            continue
        expected=mod.contains(g,h) and Counter(h)[u]>=2
        assert ns['typeG'](h,u,v,g) == expected
        if v is not None:
            assert mod.typeG(h,u,v,g) == ns['typeG'](h,u,v,g)

print('PASS original failures and repair',flush=True)
