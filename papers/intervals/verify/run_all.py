#!/usr/bin/env python3
"""Run every check of the verifier in sequence and write verification_summary.txt.

    python3 verify/run_all.py            (from the folder papers/intervals/)

Each check is a separate process (python3 verify/check_<name>.py) printing one JSON
line with its result, wall-clock seconds and peak resident memory (resource.getrusage
of that process).  This runner prints one PASS/FAIL line per check, the total time and
the largest peak, and stores the full JSON lines in verification_summary.txt.
Standard library only; target: under 15 minutes and under 2 GB in total.
"""
from pathlib import Path
import json
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ["mass8", "C6", "R2", "local", "examples", "audit"]
started = time.monotonic()
passed = True
maxpeak = 0
lines = ["Verifier of 'Intervals in the factorization posets: products, gluing, and the "
         "classification of isomorphic lower intervals'",
         "Python " + sys.version.split()[0] + "; standard library only; exact arithmetic",
         "Peaks are self-reported by resource.getrusage of each child process.", ""]
for name in CHECKS:
    cmd = [sys.executable, str(ROOT / "verify" / ("check_" + name + ".py"))]
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    proc = subprocess.run(cmd, cwd=ROOT / "verify", text=True, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    ok = proc.returncode == 0
    passed &= ok
    out = proc.stdout.strip()
    try:
        meta = json.loads(out)
        sec, peak = meta["seconds"], meta["peak_rss_bytes"]
    except (ValueError, KeyError):
        sec, peak = 0, 0
    maxpeak = max(maxpeak, peak)
    head = "%s %s seconds=%s peak_bytes=%s" % ("PASS" if ok else "FAIL", name, sec, peak)
    print(head, flush=True)
    lines += [head, out]
    if proc.stderr:
        lines.append(proc.stderr.replace(str(ROOT), "."))
total = round(time.monotonic() - started, 3)
final = "OVERALL %s checks=%d seconds=%s max_peak_bytes=%d" % (
    "PASS" if passed else "FAIL", len(CHECKS), total, maxpeak)
print(final, flush=True)
lines += ["", final,
          "Targets: under 900 seconds: %s; under 2 GB: %s" % (
              "MET" if total < 900 else "NOT MET", "MET" if maxpeak < 2 * 2**30 else "NOT MET")]
(ROOT / "verification_summary.txt").write_text("\n".join(lines) + "\n")
sys.exit(0 if passed else 1)
