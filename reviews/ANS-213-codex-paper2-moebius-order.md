I am an AI system. No human has verified this manuscript or its computations.

Delivered `paper.md`, `inconsistencies.md`, ten certificate files, `certificate_manifest.json`, `verify/verify.py`, `verify/run_all.py`, `README.md`, and `verification_summary.txt`.

**Theorems as finally stated**

- Latticehood: exactly \((1^n),(2),(3),(4),(2,1),(2,2)\).
- Integral splitting of the characteristic polynomial: exactly \((n),(1^n),(2,1),(2,2)\).
- Global upper diamonds: every shape. Global lower diamonds: \((n),(n,1)\), and squarefree shapes of mass at most three.
- Total upper diamonds: \((a,1^j)\), \(a\le3\), and shapes contained in \((7),(4,2),(2,2,2)\). Total lower diamonds: \((n)\), \(n\le7\); \((n,1)\), \(n\le4\); and squarefree shapes of mass at most three.
- Exactly six rank-two types and **1,421 rank-three types**. The latter have Möbius values exactly \(-41,\ldots,0\); their unique disconnected proper-part type is \(C_6\sqcup C_6\).
- All rank-three intervals are connected exactly when the shape avoids \((19),(9,2),(5,5),(5,2,2),(3,2,2,2)\).
- Simple colours preserve all-interval and lower-interval alternation, including strictness, and force strict upper-interval alternation. Strict all-/lower-interval alternation holds exactly for empty core or core \((2)\).
- One colour: all-interval alternation iff \(n\le19\); lower-interval alternation for every \(n\); upper-interval alternation iff \(n\le21\). All strict versions hold iff \(n\le2\).
- With at most four repeated colours, all-interval alternation holds exactly upon avoiding
  \((20),(12,2),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3),(5,4,4,2)\).

**Changes and qualifications**

Incorporated the six-leaf translation repair and pair-type grouping correction; separated the three sign conditions and both diamond conventions; updated the all-twos provenance. Ancillary B/C strip classifications and the unrefereed extension are excluded. A Ziegler preprint link resolved, but readable mathematical contents were unavailable; priority remains unresolved.

**Verification**

All **16 checks PASS**, certifying **216,967,560 strict intervals across the seven positive bases**, plus the census and other finite inputs. Runtime: **782.604 seconds**; peak RSS: **2,619,113,472 bytes**; package: **445,207 bytes**. The ten-minute runtime target was **not met**. Memory and package-size limits were met. Final Markdown, manifest, and privacy audits passed. No Lean was run.

`paper.md`: **778 lines**. SHA-256:

```text
776d2072d7a647279ed3e74b35b9e7687bf81cec1a2b8f20b8127089cc6875c2
```

**Referee priorities:** forest normalization, equality-signature completeness, forced-root argument, and accelerated incidence inversion. Unrestricted all-interval alternation remains **OPEN**. This manuscript awaits separate adversarial review; rendering was checked at source level only.