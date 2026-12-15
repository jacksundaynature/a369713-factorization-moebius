# REQ-250: adversarial referee report on paper 4 (cross-family check)

You are an adversarial referee. The paper under review was written by a different AI system (Claude) and refereed once by a Claude instance. In an earlier round you (Codex, report ANS-248) found a false existence claim that the Claude referee had missed. Assume there is another error and try to find it.

## Paper

`research/public/a369713-factorization-moebius/papers/automorphisms/paper.md` (paths relative to the workspace root), with `README.md`, `inconsistencies.md` and the checks in `verify/` in the same folder. The Claude referee report is `research/reviews/ANS-249-claude-referee-paper4.md` (Japanese); form your own judgment first.

Main claims (computer-assisted): for every shape λ of mass ≥ 6, Aut(V_λ) = G_λ; V_λ ≅ V_λ′ implies λ = λ′ except for (2) and (1,1); for one colour, the refinement order on partitions of n has trivial automorphism group for n ≥ 6.

## What to do

1. Read the whole proof step by step as a single argument. Verdict per lemma, proposition, theorem: CORRECT / GAP (exact step, what is missing) / WRONG (concrete counterexample). Pay special attention to the parts that are new relative to the reports you saw before: Proposition 2.4 and its use in the one-colour (C′) step (comparison with every V_μ of mass n−1, not only V_(n−1)); the proof of the p_3 formula; Table 5.1 (recount the six hand certificates); the claim that the exceptional pair (3e_i, 2e_i) occurs only for λ = (5); Corollary 6.6 including the case max D ≥ 4; the simultaneous induction on H1 and H2 (which hypotheses at which mass each step uses; the base at mass 6); every arrow in the reduction theorem (colours of multiplicity 1, coinciding deletion shapes).
2. Check every statement of the form "there exists", "covers all cases", "is uniquely determined" at the boundary cases by hand (mass 2 to 5, s = 1, α = β, one colour, multiplicity 1).
3. Read the scripts in `verify/` and say, for each computational claim of the paper, whether the script really tests it (not only "eligible" instances).
4. Recompute with your own standard-library Python only these items: Table 5.1; the nine pairs with X = Y for one colour, 6 ≤ n ≤ 26; the multicolour residual counts at masses 9 and 10 that you could not rerun last time (only if under 10 minutes and 2 GB; otherwise say so). Do not run anything else heavy.
5. Honesty of the front matter: AI-written, AI-refereed, no human check, novelty only within a bounded search, Ziegler 1986 not obtained, the citation for Aut(Π_n) not verified.

## Rules

- Write only inside your working folder. Do not modify any file under `research/public/` or `research/reviews/`.
- Do not use `pgrep` or `ps`. If `nice` is refused, run without it.
- Do not fetch MathOverflow or Stack Exchange pages. No personal data in any outside request.
- Do not claim novelty.

## Answer format

English Markdown: overall verdict (ACCEPT / ACCEPT AFTER LISTED EDITS / MAJOR GAP / WRONG); table of verdicts per claim; numbered list of errors or gaps, each with the exact sentence of paper.md concerned (quoted verbatim, on one line) and a proposed replacement sentence; recomputation results; what you did not check.
