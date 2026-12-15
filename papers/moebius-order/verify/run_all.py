#!/usr/bin/env python3
"""Sequential replay, with one public PASS/FAIL line per check.

    python3 verify/run_all.py          # default fast set (target: under ten minutes)
    python3 verify/run_all.py --full   # every check, including the three largest
                                       # positive maxima and the wider rank-three ranges

The fast set omits only the checks listed in FULL_ONLY.  It never reports the
omitted checks as passed: the summary names them as NOT RUN.
"""
from pathlib import Path
import json,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[1]
checks=['recurrence','small_order','rank3','rank3_reduction','disconnected','scalar_positive','sign_witnesses','scalar_negative','boundary']
checks += ['positive_'+s for s in ('19','11_4','5_4_4','7_2_2_2','6_4_2_2','5_4_3_2','4_4_4_2')]
checks += ['extension_boundary','extension_templates','extension_fibre','extension_double_detachment','extension_burnside']
checks += ['rank3_reduction_full','audit']
FULL_ONLY=['positive_6_4_2_2','positive_5_4_3_2','positive_4_4_4_2','rank3_reduction_full']
full='--full' in sys.argv[1:]
selected=[c for c in checks if full or c not in FULL_ONLY]
skipped=[c for c in checks if c not in selected]
summary=ROOT/('verification_summary_full.txt' if full else 'verification_summary.txt')
started=time.monotonic();passed=True;maxpeak=0
with summary.open('w') as log:
    log.write('Exact standalone replay; Python '+sys.version.split()[0]+'\n')
    log.write('Mode: '+('FULL (every check)' if full else 'FAST (default)')+'\n')
    log.write('No Lean run. Peaks below are self-reported by resource.getrusage.\n')
    for check in selected:
        proc=subprocess.run([sys.executable,str(ROOT/'verify/verify.py'),check],cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        ok=proc.returncode==0;passed &= ok
        output=proc.stdout.strip()
        try:
            meta=json.loads(output);elapsed=meta.get('seconds',0);peak=meta.get('peak_rss_bytes',0)
            maxpeak=max(maxpeak,peak)
        except ValueError:elapsed=0;peak=0
        line=('PASS' if ok else 'FAIL')+' '+check+' seconds='+str(elapsed)+' peak_bytes='+str(peak)
        print(line,flush=True);log.write(line+'\n'+output+'\n')
        if proc.stderr:
            # Remove the workspace prefix from any diagnostic before recording it.
            log.write(proc.stderr.replace(str(ROOT),'.'))
        log.flush()
    for check in skipped:
        line='NOT RUN '+check+' (full mode only; run with --full)'
        print(line,flush=True);log.write(line+'\n')
    elapsed=round(time.monotonic()-started,3)
    line='OVERALL '+('PASS' if passed else 'FAIL')+' mode='+('full' if full else 'fast')+' checks_run='+str(len(selected))+' of '+str(len(checks))+' seconds='+str(elapsed)+' peak_bytes='+str(maxpeak)
    print(line,flush=True);log.write(line+'\n')
    if not full:
        log.write('Fast-mode target under 600 seconds: '+('MET' if elapsed<600 else 'NOT MET')+'\n')
sys.exit(0 if passed else 1)
