Date: 2026-12-23 (JST), 13:58. Final.

# Independent referee report on Lemma 4.1 of ANS-347 (= Lemma 9.81, `tw.md` Section 1)

Referee: Claude (rank6-enum agent). Sources read: `claude/DIAGTHEORY/frozen347/ANS-347-codex-central-coatom.md` Section 4 (Lemma 4.1) and Section 8.3; `claude/DIAGTHEORY/tw.md` Section 1 (the paper version, Lemma 9.81, with its proof in 1.1–1.5). Both were checked against [P5] = `public/a369713-factorization-moebius/papers/intervals/paper.md`: Section 1.1 (definitions), Definition 1.0, Definition 1.0′, Theorem 1.2, Lemma 2.1, Theorem 2.2, Lemma 3.1, Proposition 3.7, Lemma 5.1 (with its proof), Theorem 5.2, Lemma 5.3, Proposition 5.5. Not checked by a human; not in Lean. The rest of ANS-347 (Theorem 5.1 and later) was not refereed here, apart from the remark in Section 3.

## Verdict

**`tw.md` Section 1 (Lemma 9.81): CORRECT. No gap.**
**ANS-347 Lemma 4.1: CORRECT in substance, with one small GAP (step "the gluing on cJ is induced by a colour bijection"). `tw.md` 1.3(e) closes it.**

A finite check found no counterexample: 337 source families and 70,511 complete principal-ideal isomorphisms. It also reproduces the pure-square counterexample (Section 2).

## 1. Step by step (`tw.md` numbering; ANS-347 wording in brackets)

| Step | Claim | Verdict | Comment |
|---|---|---|---|
| 1.1 | The normal form in two stages; each split is an order isomorphism; Stage 1 is Φ(z)=Φ₀(z₁)+z₂+n·{s} | CORRECT | This is exactly the map in the proof of [P5, Lemma 5.1] (z^X, z^R, m⟨s⟩) with X={T₀}, Y={u²,T₀−u}. The only common part of T₀ with another member is s=uv ([P5, proof of Theorem 5.2]). An s-equivariant Φ₀ exists (counts 1/1, 2/2, 2/1, 1/1 in that proof). Stage 2 is the product of [P5, Lemma 5.3]/Theorem 2.2. The order of the splits within a stage is free ([P5, Proposition 5.5]). |
| 1.2(a) | J, cJ are never split [ANS: "an R2 step is blocked"; "no isolated aab"] | CORRECT | Stage 1, T₀=J=u^kv^ε (k≥3): cJ has u-degree ≥3. T₀=cJ=u^kv^ε: c occurs once in cJ, so c≠u. Since c∈supp cJ={u,v}, we get c=v and J=u^k, with u-degree ≥3 ≥2. Stage 2: J and cJ are adjacent through J (|J|≥2). The argument holds for every intermediate family, because J and cJ stay members. |
| 1.2(b) | ν_R(f)=N(R)−{cJ}+{J} [ANS (4.2)] | CORRECT | T₀ is in no member of G: in Stage 1 by u-degree; in Stage 2 because T₀ is isolated and of degree 3, so a member of G containing it would be adjacent. Every other member of f₁ lies in a member of G (J ⊆ cJ); if it also lies in T₀, it is a common non-unit divisor and so equals s. Hence it is in z₂ or counted in n. The case J=s is included. The remark that this is not N(f) is right and important. |
| 1.3 | Φ=ν_{R′}γν_R⁻¹=Ψ∘α ([P5, Theorem 1.2]; both sides are in normal form) | CORRECT | |
| 1.3(c) | K₁ is not one of the nine kinds [ANS: "sizes n, n+1"] | CORRECT | Every one of the nine kinds has at most two members, so K₁={J,cJ} with sizes (n,n+1). Only n=2 is possible, giving {u³,u²}, {u²v,u²}, {u²v,uv}. These are excluded by c∉J (first and third) and by J≠aa (second). |
| 1.3(d) | α fixes ν_R(f) | CORRECT | ν_R(f) differs from N(R) only inside K₁. On each of the nine-kind components it is the top element, which every automorphism fixes. On K₁, α is the identity. |
| 1.3(e) | T=ψ(cJ)=vQ with v∉Q, Q=ψ(J) not a square [ANS: "cJ is not of shape aab, the only shape allowing the extra pair exchange"] | CORRECT in `tw.md`; **small GAP in ANS-347** | [P5, Proposition 3.7] describes ψ on the maximal blocks. ANS-347 applies it to cJ, which need not be a maximal block. `tw.md` takes a maximal block B ⊇ cJ. It shows that B ≠ u²v (B=cJ would follow, and cJ is not u²v), so ψ on M(B) is a colour bijection λ, and Q=λ(J), T=λ(c)λ(J). This closes the gap. Note: shapes (3,1), (4), (5) in E₄ also admit only colour bijections by Proposition 3.7, so excluding (2,1) is enough. |
| 1.4(f) | Every occurrence of Q, T in N(R′) is an unsplit member of R′ [ANS "Third"] | CORRECT | **|J|≥3:** Stage 2 creates only pairs. A created member of size ≥4 is u³w from u⁴w, so T=u³w, v=w and Q=u³. Q, original or created from u⁴, blocks the split of u⁴w. A created Q=u^{k−1}w^ε has u-degree ≥2, and so does T ⊇ Q, which is an unsplit member different from the split member, so T blocks that split. **|J|=2:** the created triples are u³ and u²w, never three distinct values. Stage 1 creates only squares among pairs. A Stage-2 Q=uw would come from u²w adjacent to T. The ANS-347 version (a created non-pair group contains a²; at most one non-pair descendant per original member) is a correct but terser form of the same argument. |
| 1.4(g) | γf=R′−{T}+{Q} | CORRECT | The computation of 1.2(b) needs only: T and Q are never split, Q ⊆ T, and T₀ is in no member of the rest. All three hold for R′. Then ν_{R′}(f*)=Φ(ν_R f)=ν_{R′}(γf), and γf=f* by injectivity. Q≠T and Q∈R′, so Q occurs at least twice. |
| 1.5 / ANS 8.3 | The pure-square exclusion is necessary | CORRECT | Reproduced; see Section 2. |

Additional observation (not needed by `tw.md`): the ANS-347 statement also claims γ{J}={Q} and γ{cJ}={T}. This is true by the same tracking: ν_R{J}={J}, α is the identity on K₁, Ψ{J}={Q}, and ν_{R′}⁻¹{Q}={Q}. The computation below confirms it in all cases.

Hypotheses used and where they enter:
- c∉J: in 1.2(a) (c≠u), in 1.3(c) (two of the three cases), and in 1.3(e) (v∉Q).
- J≠aa: in 1.3(c), and in 1.4 through the square in the excluded case.
- |J|≥2: for adjacency and for J to be a group.

H is arbitrary. It may contain further copies of J or cJ, members through c, and members that are normalized. The proof covers all of these.

## 2. Computation

Programs: `isoenum.py`, `gen.py`, `run41.py`, `ctl41.py` (this folder); outputs `out41_*.pkl`, `log41_*.txt`. They are written independently of the ANS-347 engine and of my earlier lift code.

**Method.** For a source family R the program builds the whole down-set ↓R in the non-unit model (formal families, packing order, lower covers as in [P5, Lemma 3.1]). It enumerates all order isomorphisms γ: ↓R → ↓R′ with R′ unknown, as follows:
- Target letters are introduced at the atoms, in canonical order.
- Each higher image is reconstructed from its exact set of image lower covers, trying all elements of 𝒰 with that lower-cover set (this includes both members of every twin pair).
- Families are processed in an order that closes the families over the first atoms early.
- A complete assignment is accepted only if it is a bijection onto ↓γ(R). Covers are then preserved in both directions by construction, so it is an isomorphism.
- Isomorphisms that differ only by renaming target letters are not all identified, so the counts include some duplicates.

For each isomorphism the program checks that there are members Q, T of R′ with T=vQ, v∉Q, γf=R′−{T}+{Q}, and also that γ{J}={Q} and γ{cJ}={T}.

**Source families.** R={J,cJ}⊎H with c=7.
- J has one of 9 shapes: ab, aaa, aab, abd, aabb, aaab, abde, aaaa, aabd.
- H is the empty family, one of 25 members, or 2–3 random members (seed 1), 400 families in all. The pool includes members that trigger R2 (u³, u⁴, u³v, u⁴v-type with other members of u-degree ≤1), isolated u²v, members containing c (7, 07, 17, 017, 277, 77), and members sharing pairs with J or cJ.
- Families with |↓R|>2500 were skipped (56), and 60 s per family was allowed (7 timeouts). This leaves 337 families with |↓R| up to 2449.

| | count |
|---|---:|
| source families completed | 337 |
| complete principal-ideal isomorphisms | 70,511 |
| violations of (4.1) | **0** |
| failures of γ{J}={Q}, γ{cJ}={T} | 0 |
| sources not in normal form | 126 |
| families with some target not in normal form | 135 |
| families with a target of a different number of members | 130 |

So normalization on both sides was exercised often. Example: R={012, 0127, 1112} has the targets {00, 002, 012, 0123} and {012, 0123, 022, 22}, among others.

**Negative control J=aa (c=b).** The pure-square case gives violations, as `tw.md` 1.5 and ANS-347 8.3 say:

| R | |↓R| | isomorphisms | violations | example |
|---|---:|---:|---:|---|
| {aa, aab} | 7 | 8 | 6 | R′={aaab}, γf={aaa}; also R′={aab, ab}, γf={ab, ab} (the exchange u²↔uv) |
| {aa, aab, de} | 14 | 40 | 30 | R′={aaab, ad}, γf={aaa, ad} |
| {aa, aab, ad} | 14 | 40 | 30 | same type |
| {aa, aab, bbd} | 28 | 400 | 300 | same type |
| {aa, aab, ddd} | 21 | 56 | 42 | same type |
| {aa, aab, abd} | 33 | 4 | 2 | R′={aaab, abd}, γf={aaa, abd} |

(ANS-347 reports 8 assignments and 2 violations for {aa, aab}. The difference is in the count, not in substance. My count includes renamings and the u²↔uv exchange, which also fails (4.1) because v∈Q there.)

## 3. Remarks for the use in Theorem 5.1 / Theorem 9.83 (not refereed in full)

- The lemma is applied to the BL principal lift γ: ↓R_K → ↓R_K′. That lift is an order isomorphism of formal families in the packing order, so the lemma applies with R′=R_K′.
- In Case 2 the hypotheses c∉J and J≠aa are derived from sum-freeness and from the exclusion of J=cc; this matches the lemma.
- Theorem 5.1 then uses the content difference {V} to identify v=V, and compares member sums. That part was not checked here.
