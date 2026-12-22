"""Run a catalogue stage with a hard ten-minute wall limit."""
import os
import subprocess
import sys

env = dict(os.environ, WORKERS="1", PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
subprocess.run(["nice", "-n", "15"] + sys.argv[1:], env=env,
               timeout=590, check=True)
