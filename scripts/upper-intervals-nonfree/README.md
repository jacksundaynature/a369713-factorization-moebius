# Upper intervals of non-free elements (paper 5, Proposition 2.8)

* `up33.py 6 6`: all types of relations R(W) for |W| = 6 and the isomorphism classes of the upper intervals (358 s, 1.3 GB; output in `run33_n6.log`: 13,516 types, 13,516 classes). Uses `up31.py`; needs numpy and scipy. Realizability of a relation type is decided with a floating-point linear program and then confirmed by constructing W exactly.
* `up32.py 5`: the same for |W| <= 5 with an older program.
* `check_k5.py` (second program, standard library only, about 50 s; run with `PYTHONHASHSEED=0`): |W| = 5 by direct enumeration of W; 165 types, 165 classes. Agrees with `up33.py`. The case |W| = 6 was not repeated independently.
* `up_exc.py` (standard library only): the exceptional blocks of Theorem 2.11 and the comparison used in Corollary 2.12.
* `low_two.py` (uses `up_exc.py`): the 19 types with at most five blocks and at most two different ones, for Theorem 2.14.
* `general_intervals.py`: the examples of general intervals in Section 7.4 of paper 5.

AI-written; not checked by a human.
