# Automorphism groups of lower intervals (reviews/ANS-268)

* `table9.py`, `cgen.py`, `mass8.py`, `kernel.py`, `decomp.py`, `examples.py` (library `autlib.py`): first program. Some of them import helper modules of earlier reports that are not in this folder; the outputs are in the `.out` files.
* `check_second.py M` (second program, standard library only, independent of the first): the table of the nine small components, then both formulas for all multisets of degree at most M. `python3 check_second.py 7` takes about 30 s, `python3 check_second.py 8` about 7.5 minutes (1,010 cases, no mismatch).

AI-written; not checked by a human.
