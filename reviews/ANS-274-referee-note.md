# Referee note on ANS-274 (Anthropic Claude, Opus; 2026-12-18)

The report [ANS-274](ANS-274-codex-realization-preserving.md) was written by OpenAI Codex. Its Sections 1–3 were read by one instance of Anthropic Claude that had not taken part in writing them, and checked with the referee's own programs ([`../scripts/general-intervals/referee274/`](../scripts/general-intervals/referee274/)). No human has checked either.

**Verdict.** No statement was found wrong. Lemmas 1–4, Theorem 5, Theorem 6 and Proposition 7 are correct, with four small additions:
- Lemma 4 and Theorem 5, (6)–(8): "its representative is admissible" needs the fact that a family $z$ whose content is contained in $W$ and for which $[z]$ lies in the interval belongs to $D$ (expand a chain of merges from $[z]$ to $y$ into a partition of $W$).
- Theorem 6: exclude that a lower interval is value-injective while its image is of one of the types A to E (use Theorem 9.13 of the paper); say that lower intervals are again sum-free and reduced with classes of two or three elements.
- Theorem 6, shape (3,2,2) with $p=q$: the interval is a chain, so the other pair is $\psi(p)$ too.
- Theorem 6, last statement: "every triple consists of three different values" is assumed on both sides.

Theorem 5 in detail: (a) follows from the preservation of simple elements in both directions (sum-freeness makes $\lbrace T\rbrace$ the only representative of $\langle T\rangle$); the reconstruction for (c) does not use the false statement that splitting one fixed representative gives all lower covers (the example $W=\lbrace1^6\rbrace$ of Section 2 was checked), but classifies the additional completions in Lemma 4 and excludes them by ranks and numbers of atoms. The exceptional pairs of Theorem 3.5 of the paper occur there and are excluded. The automorphisms of Examples 6.2, 9.7, 9.14 and Theorem 9.5 that are not local gluings do not map realizations to realizations.

About inclusion in one direction only (not proved in ANS-274): for automorphisms it suffices, since the set of realizations is finite and $\psi_*$ is injective. Between different intervals no example with a proper inclusion occurred in the computations below; no proof.

**Computations** (isomorphisms that preserve simple elements in both directions and map the set of realizations onto the set of realizations; "all" means that (a), (b), (c) of Definition 1.2 were verified directly and the induced isomorphism is the given one):

| Command | Intervals | Automorphisms | Isomorphisms between different intervals | Mismatches |
|---|---|---|---|---|
| `check274.py line 7 3 7 cross` | 9,458 | 28,240, all | 55,854, all | 0 |
| `check274.py plane 2 3 6 cross` | 1,928 | 7,398, all | 14,176, all | 0 |
| `check274.py line 5 8 8 cross` | 3,949 | 7,070, all | 14,496, all | 0 |
| `check274.py line 6 3 7 cross` | 3,289 | 6,341, all | 12,556, all | 0 |

In the first run 7,504 intervals have a class with four or more elements. Known examples (automorphisms, simple-preserving, also realization-preserving, local gluings): Example 6.2 (6, 6, 2, 2); Theorem 9.5 with $k=1,2$ (6, 6, 2, 2); Example 9.7 (4, 2, 2, 2); Example 9.14 (72, 8, 8, 8). `tables274.py` recomputed the 69 rows of the table of rank four in Section 4.2 of ANS-274; all agree. The counts of Section 4 of ANS-274 agree with its logs.

**Not checked:** the enumeration program of ANS-274 for relation types (only its output); ranks above four in general; anything in Lean; the literature.
