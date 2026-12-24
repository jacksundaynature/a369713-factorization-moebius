"""Run every check quoted in paper.md, one after another, single-threaded; outputs go to ../output/<name>.txt.
Usage: python3 run_all.py [name ...]   (no argument: all).  Python 3, standard library only."""
import os, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__)); out = os.path.join(here, "..", "output")
D = ["2,2", "3,3", "4,4", "5,5", "6,6", "7,7", "8,8"]
JOBS = [
    ("check_examples", ["check_examples.py"]),
    ("thin_trace", ["thin_trace.py"]),
    ("lemma_levelj", ["lemma_levelj.py", "17", "3", "3"]),
    ("control_levelj_consecutive", ["lj_ctrl1.py", "17", "3", "3"]),
    ("control_levelj_no_big_factor", ["lj_ctrl2.py", "17", "3", "3"]),
    ("lemma_Estar", ["lemma_Estar.py", "17", "6", "6"]),
    ("lemma_Estar_small", ["lemma_Estar.py", "13", "4"]),
    ("control_Estar_no_big_factor", ["lE_ctrl.py", "13", "4"]),
    ("thmD_check_phi", ["thmD_check_phi.py", "15"]),
    ("selfcheck_P2", ["selfcheck_P2.py"]),
    ("a2846", ["a2846.py", "40"]),
    ("count_nonzero", ["count_nonzero.py"]),
    ("abs_chain", ["abs_chain.py"] + D),
    ("signed_levels", ["signed_levels.py"] + D[1:]),
    ("cancellation", ["cancellation.py"]),
    ("graded", [["graded.py", str(k)] for k in range(3, 11)]),
    ("second", [["second.py", str(k)] for k in range(3, 11)]),
    ("compare_second", ["compare_second.py"]),
    ("control_second", [["second.py", "6", "ctrl1"], ["second.py", "6", "ctrl2"]]),
    ("sqrt_loss", ["sqrt_loss.py"]),
]
fail = 0
for name, cmd in JOBS:
    if sys.argv[1:] and name not in sys.argv[1:]: continue
    t = time.time()
    code = 0
    with open(os.path.join(out, name + ".txt"), "w") as fh:
        for c in (cmd if isinstance(cmd[0], list) else [cmd]):
            r = subprocess.run([sys.executable] + c, cwd=here, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            fh.write("$ python3 " + " ".join(c) + "\n" + r.stdout); code = code or r.returncode
    fail += code != 0
    print("%-30s exit %d  %.1f s" % (name, code, time.time() - t), flush=True)
print("failed runs:", fail)
