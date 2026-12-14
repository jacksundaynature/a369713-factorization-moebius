import sys, os
sys.dont_write_bytecode=True
from audit import run
from topology import intparts
for n in range(2,10):
    for s in intparts(n):
        if min(s)<2: continue
        if os.path.exists('audit_'+'_'.join(map(str,s))+'.json'):continue
        run(s)
