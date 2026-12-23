"""Replay a supplied saved search without modifying its source directory."""
from pathlib import Path
import signal
import sys
import time

source = Path('../../author')
name = sys.argv[1]
assert name in ('testAP0.py', 'testAP.py')
sys.path.insert(0, str(source))
sys.dont_write_bytecode = True
started = time.monotonic()
signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError('58-second limit')))
signal.alarm(58)
try:
    exec(compile((source / name).read_text(), str(source / name), 'exec'), {'__name__': '__main__'})
finally:
    print('Elapsed seconds:', round(time.monotonic() - started, 3), flush=True)
