"""Inspect only builtin pickle data; never import author modules."""
import builtins
import pickle
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[2] / 'claude' / 'REQ-171'

class DataUnpickler(pickle.Unpickler):
    def find_class(self,module,name):
        if module == 'builtins' and name in ('set','frozenset'):
            return getattr(builtins,name)
        raise ValueError(('non-data pickle global',module,name))

def read(path):
    with open(path,'rb') as f:
        return DataUnpickler(f).load()

def outline(obj,depth=0):
    if depth>3:
        return repr(obj)[:500]
    if isinstance(obj,dict):
        return {'kind':'dict','len':len(obj),'first':[(repr(k)[:300],outline(v,depth+1)) for k,v in list(obj.items())[:2]]}
    if isinstance(obj,(list,tuple,set,frozenset)):
        return {'kind':type(obj).__name__,'len':len(obj),'first':[outline(v,depth+1) for v in list(obj)[:3]]}
    return obj

if __name__ == '__main__':
    import json
    for rel in ('cert_types.pkl','types_4_6.pkl','types_6_8.pkl','sigA2/sig_00000_02500.pkl','transC/tr_00000_08000.pkl'):
        obj=read(SOURCE/rel)
        print(rel,json.dumps(outline(obj)))
        if isinstance(obj,dict):
            print('TOP_KEYS',list(obj)[:15])
