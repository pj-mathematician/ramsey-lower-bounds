# Additions in v1.1.0

See [the 25-point extension, proof and DS1 comparison](ROW4.md), [the row-eight construction](ROW8.md) and [source notices](SOURCE-NOTICES.tsv). The original v1.0.1 note follows.

# Ordered block lifts and new lower bounds for classical Ramsey numbers

Technical note for version 1.0.1 of this repository (2026-12-27). Statements are marked as follows:

- **[Lean]**: a Lean 4 theorem in `lean/`, with the axioms it uses;
- **[proof + finite check]**: a mathematical argument whose finite cases were decided by exact computer search, not formalised as one Lean theorem;
- **[not proved]**: an observation, a search heuristic or a statement we have not proved.

Notation. All graphs are simple. ω(G) is the clique number and α(G) the independence number. A graph on N vertices with ω < s and α < t shows R(s,t) ≥ N + 1. In Lean, `classicalRamseyNumber s t` is the least `order` such that every `SimpleGraph (Fin order)` has an `s`-clique or its complement has a `t`-clique (`lean/SqPack/T13/RamseyBounds.lean`); the lemma `lower_of_witness` turns a witness on `Fin N` into `N + 1 ≤ classicalRamseyNumber s t`.

## 1. The 21-label block and the chain X_m

Write C = {1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20} (the units of Z/21) and D = {3, 6, 7, 12, 14}.

**Definition.** X_m has vertices (u, x) with u ∈ {0, …, m−1} and x ∈ Z/21, numbered 21u + x. Two vertices of the same block u are joined when y − x ∈ C. For u < v, (u, x) and (v, y) are joined when y − x ∈ D. There are no other edges. The order of the blocks matters: the rule is not symmetric in u and v.

By the Chinese remainder theorem write x = (x mod 3, x mod 7). Then C is the set of differences that change both coordinates, so each block is K_3 × K_7 (the categorical product; clique number 3). This block is not new: the 147-vertex circulant 4-14-147-1 of Nagda, Raghavan and Thakurta (arXiv:2603.09172) contains it on the seven cosets x ↦ 7x + c. The ordered chain of m blocks below, and the bound for every t, are ours. D = {(0,3), (0,5), (0,6), (1,0), (2,0)}: exactly one coordinate changes, and if it is the mod-7 coordinate it changes by an element of N = {3, 5, 6}; note that −N = {1, 2, 4} is disjoint from N.

**Lemma 1 (no K_4).** ω(X_m) ≤ 3. [proof; also Lean, see below]

The only pairs d, d' ∈ D with d + d' ∈ D are d = d', and 3d ∉ D for d ∈ D. Take four pairwise adjacent vertices.
- Four distinct blocks u_1 < u_2 < u_3 < u_4: consecutive steps d_1, d_2, d_3 lie in D and so do d_1 + d_2, d_2 + d_3 and d_1 + d_2 + d_3. So d_1 = d_2 = d_3 = d and 3d ∈ D, impossible.
- Blocks of sizes 2 + 1 + 1 (in any order): the two vertices in one block have equal differences to each of the other two (by the previous fact applied to the triples), so they coincide.
- 2 + 2: let a, b be in the first block and c, d in the second. a, b differ in both coordinates, and so do c, d; each of c, d keeps exactly one coordinate of a and one of b, so {c, d} = {(a_1, b_2), (b_1, a_2)}. Then b_2 − a_2 and a_2 − b_2 both lie in N, impossible since −N ∩ N = ∅.
- 3 + 1: the outside vertex shares one coordinate with each of three vertices that pairwise differ in both coordinates, so two of them share the same coordinate with it, a contradiction.
- 4 + 0: a block has clique number 3.

**Lemma 2 (independent sets).** For m ≥ 5, α(X_m) ≤ m + 5. [proof + finite check; Lean]

Induction on m. For m = 5 this is a finite check. For m ≥ 6, if some block holds at most one vertex of an independent set S, delete that block and apply induction. Otherwise every block holds at least two vertices of S, and a second finite check excludes six blocks with two independent vertices each.

**Theorem 1.** R(4, t) ≥ 21t − 125 for every t ≥ 11. [Lean, kernel only: `SqPack.T13.Opus.R4Kernel.ramsey_4_linear (m) (hm : 5 ≤ m) : 21 * m + 1 ≤ classicalRamseyNumber 4 (m + 6)`, axioms `propext`, `Classical.choice`, `Quot.sound`]

Take m = t − 6. The cells R(4,11) ≥ 106, R(4,13) ≥ 148, R(4,14) ≥ 169, R(4,15) ≥ 190 are X_5, X_7, X_8, X_9 (orders 105, 147, 168, 189). The family is not above the public table for every t (R(4,12), for instance, is not one of the cells).

**Further points.** Adding to a chain some points, each joined to whole classes (block, label mod 3) of the blocks and to some other added points, gives two more families with the same kind of proof [Lean, kernel only]:

- `Opus.W16.family (r) : 21 * (9 + r) + 24 + 1 ≤ classicalRamseyNumber 4 (16 + r)`, i.e. **R(4,t) ≥ 21t − 122 for t ≥ 16** (24 added points);
- `Opus.W19.family (r) : 21 * (12 + r) + 27 + 1 ≤ classicalRamseyNumber 4 (19 + r)`, i.e. **R(4,t) ≥ 21t − 119 for t ≥ 19** (27 added points).

Their structure: `left` old blocks, then `r` free blocks, then `right` old blocks, then the added points (`lean/SqPack/T13/Opus/R4Fam.lean`). They give the cells R(4,16)..R(4,24). The general conditional statement is `Opus.R4Fam.bound`; the closed formulas come from `Opus.R4Walk.bound` instantiated in `W16/Main.lean` and `W19/Main.lean`.

## 2. The 21-label lift of an ordered base

**Definition.** Let B be a graph on {0, …, n−1}. The lift L(B) replaces each point u by a block {u} × Z/21 with the block edges of Section 1. For u < v joined in B, all 441 pairs between the two blocks are edges. For u < v not joined in B, the rule D applies. (`BlockLift.graph`.)

**Lemma 3.** If B has no a + 1 pairwise non-adjacent points and a ≥ 5, then α(L(B)) ≤ a + 5. [Lean: `Opus.BlockLift.blue`; it relies on finite checks closed by `native_decide`]

The blocks met by an independent set are pairwise non-adjacent in B, so there are at most a of them, and they induce a copy of X_k with k ≤ a; then use Lemma 2 (padding to five abstract blocks when k < 5).

**Cliques.** Pairwise non-adjacent blocks carry at most three vertices of a clique (Lemma 1). There is no general formula for ω(L(B)); each cell excludes K_s in the lift by a finite search: a clique is shifted (by the label translation (u, x) ↦ (u, x + c), an automorphism) so that its first vertex is (r, 0), and one exact search per base point r excludes the remaining s − 1 vertices (`Opus.BlockLift.bound`: `21 * n + 1 ≤ classicalRamseyNumber (K + 1) (a + 6)` from two finite checks). For a triangle-free base there is a cheaper criterion: the lift has no K_7 (resp. K_8) when B contains none of 8 (resp. 12) small ordered patterns. This reduction is proved once for all bases by a kernel computation over label sequences, and each base is then checked in the kernel (`Opus.Pat7.bound`, `Opus.Pat8.bound`) [Lean, kernel only].

**How the bases were found** [search, nothing to prove]. The bases of rows 7 and 8 and of R(10,14), R(10,15), R(7,23) were found by computer search: a SAT solver with lazily added clauses, often on bases whose edges depend only on v − u (or on u mod 2 and v − u), and local search with SAT steps. Each base is part of the data of its Lean module.

Cells: R(7,12)..R(7,23); R(8,16), R(8,17), R(8,18), R(8,20), R(8,21), R(8,22); R(10,14), R(10,15) (orders 21n with n = 22 … 89).

## 3. R(10,t) for every t ≥ 11

Let S be the set of positive integers d with d ∈ {1, 2, 4} or (d ≥ 5 and d ≡ 5, 7 or 10 mod 13). The base P_n has points 0, …, n−1, with u < v joined when v − u ∈ S. This base is periodic with period 13 beyond distance 4.

**Theorem 2 (chain).** For every a ≥ 5, R(10, a + 6) ≥ 21(13a − 50) + 1, i.e. R(10,t) ≥ 273t − 2687 for t ≥ 11. [Lean: `Opus.Chain10.ramsey_linear`, uses `native_decide`]

The blue side is Lemma 3 together with α(P_{13a−50}) ≤ a: a potential function on the 118 states of a finite table (`Chain10.T`, checked in the kernel) shows that k pairwise non-adjacent base points need at least 13k − 50 places. The red side: since distances from 5 on matter only modulo 13, a vertex set can be described by 18 folded distances and 21 labels; after the label translation a 10-clique starts at label 0 of its first block, and one finite walk through all reachable masks (`start_free`, closed by `native_decide`) excludes nine further vertices.

**Theorem 3 (one front point).** For every a ≥ 5, R(10, a + 6) ≥ 21(13a − 49) + 1. With t = a + 6: **R(10,t) ≥ 273t − 2666 for every t ≥ 11**. [Lean: `SqPack.T13.Opus.Front10.ramsey_front (a) (ha : 5 ≤ a) : 21 * (13 * a - 49) + 1 ≤ classicalRamseyNumber 10 (a + 6)`; several finite checks use `native_decide`]

One point is added in front of the chain; it is joined to the chain point at distance e when e ∈ {2, 3, 9, 10, 12, 13} or (e ≥ 19 and e ≡ 6, 7 or 0 mod 13). The proof goes through `BlockLift.bound` with a base of 13a − 49 points. The witness graph has 273t − 2667 vertices. Instances in `Front10.lean`: t = 15, 19, 20, 21, 22 give 1429, 2521, 2794, 3067, 3340.

Theorem 3 is a statement for every t ≥ 11, but it is not above the public table for every t: on 2026-12-27 the registry listed a graph of order 6420 for R(10,28), which gives 6421, while Theorem 3 gives 4978. We have not determined the range of t where it improves the public table.

**Theorem 4 (three exceptional points).** For every t ≥ 11, R(10,t) ≥ 273t − 2645. [proof + finite check; **not** a Lean theorem for all t]

Put a = t − 6 and, for a ≥ 7, L = 13a − 51. The base has L + 3 points; points 1, 12 and L + 2 are exceptional (they form a path in this order); the other points, numbered by rank 0, …, L − 1, follow the rule S. For an ordinary rank, the three low bits of a letter of the word

    231201221621140006110040 (0140006110042)^(a−7) 0140046150042014

say which exceptional points it is joined to. The lift is the 21-label lift of Section 2, so N = 21(13a − 48).
- *Red side.* A clique with no vertex in an exceptional block lies in the ordinary chain and is excluded by the certificate of Theorem 2. Otherwise, for a ≥ 17 a vacant period window can be deleted (moving later ranks down by 13 keeps every join), reducing a putative 10-clique to a = 16; for 10 ≤ a < 16 a period can be inserted at a cut that no short join crosses, raising a to 16. At a = 16 one fixes the first occupied exceptional point at label 0; the other nine vertices lie in one of three explicit induced graphs, in which two exact clique programs found no K_9. For a = 7, 8, 9 the same three-way reduction was checked directly, and a = 5, 6 are separate small cases.
- *Blue side.* A dynamic programme over (exception mask, last four take/skip bits, 13 forbidden residues) with a domination check V_{k+1} ≤ 1 + V_k on every reachable state shows α(base) ≤ a at all lengths; then Lemma 3 gives α ≤ a + 5.

The cells R(10,19) ≥ 2542, R(10,20) ≥ 2815, R(10,21) ≥ 3088, R(10,22) ≥ 3361 are the values of Theorem 4, 21 above Theorem 3. R(10,16) ≥ 1723 uses an 82-point base of the same kind (82 = 13·10 − 48). For these five cells there are single Lean theorems (`Opus.X1016` … `Opus.X1022`, through `PartialChain.bound`, with `native_decide`); the original per-cell evidence contains a private build log for each, not a second per-cell build log. They also build in this repository's `lean/` folder (axiom reports in `lean/BUILD_AXIOMS.txt`). The arithmetic lemmas of the reduction are in `ThreeExceptionCompression.lean`; the reduction itself is not formalised.

## 4. The six-fold ordered lift (J. A. Liu)

This construction is J. A. Liu's; we use it as published in his search guide.

**Definition.** Let B be an ordered graph on {0, …, n−1}. Each point u becomes six vertices (u, side, x) with side ∈ {0, 1} and x ∈ Z/3. Inside a block, opposite sides are joined. For u ≠ v joined in B, all 36 pairs are joined. For u < v not joined in B, (u, side, x) is joined to (v, side, x + 1) and to nothing else. (`SqPack.T13.Voltage.graph` with the ordered step `Opus.SixKernel.step`.)

**Lemma 4.** α(lift) ≤ max(6, α(B) + 3); so α(lift) ≤ α(B) + 3 when α(B) ≥ 3. [Lean: `Voltage.indepNum_le`, `Voltage.indepNum_le_add_three`]

**Lemma 5.** For triangle-free B, the lift contains K_5 if and only if B has a point with three neighbours whose three steps sum to 0 in Z/3, or the one-sided lift contains K_5. For the ordered step the first case never occurs. [Lean: `VoltageClique.has_five_iff`, `SixKernel.turn`]

**Theorem 5.** If B on N points is triangle-free, its one-sided lift has no K_5, α(B) ≤ a and a ≥ 3, then R(5, a + 4) ≥ 6N + 1. [Lean, kernel only: `Opus.SixKernel.bound`]

Cells: R(5,17), R(5,18), R(5,20), R(5,21), from bases on 65, 73, 87 and 98 points.

**Applying it twice.** The 6n vertices of the first lift are ordered by (base point, side, label) and lifted again, giving 36n vertices. Five finite checks on the base give a graph with no K_9 and no independent set of size a + 7 [Lean: `Opus.Double.bound`; the finite checks use `native_decide`]. Cells: R(9,14), R(9,15), R(9,16), R(9,18), R(9,19), R(9,20), R(9,21).

The searches for rows 5 and 9 used published inputs and local changes [search]; see [the historical base comparisons](credits/historical-base-provenance.tsv).

## 5. R(6,14): a circulant on Z/359

The graph is the Cayley graph of Z/359 with a symmetric connection set (122-regular, 21,899 edges). Recipe [search, nothing to prove]: in E. Kuznetsov's public (6,14) circulant on 356 vertices, after multiplying by a suitable unit, the distances 1, …, 107 are symmetric under d ↦ 108 − d, so they define a circulant on Z/108. Keeping that pattern (multiplied by 43) for the distances below 108, a SAT solver chose the distances 108, …, 179 for order 359. The bound is proved by `Opus.K614.ramsey_6_14_ge_360` [Lean, kernel only].

## 6. What is not claimed

- No value of any Ramsey number; only lower bounds.
- No priority. "New" means above every bound found in the sources read on 2026-12-27 (`novelty/SOURCES.tsv`); some sources could not be reached that day, and the public table changes often.
- The six-fold lift is J. A. Liu's. For the 21-label block, no outside source naming it was found in the files read for this note, but no dedicated search was run either.
- Theorem 4 (273t − 2645) is not a Lean theorem for all t. The R(10,16) and R(10,19)..R(10,22) Lean theorems (they build in `lean/` of this repository).
- Ten cell theorems (rows 9, R(10,14), R(10,15), R(7,23)) and Theorems 2 and 3 use `native_decide`, which trusts the Lean compiler as well as the kernel.
- Not verified while writing this note: that Liu's proof text matches the Lean lemmas of Section 4 line by line; that the ordered pattern lists used in the R(9,t) clique check coincide with Liu's published list of ordered tests; a separate per-cell build of `Front10.ramsey_front` and `Chain10.ramsey_linear` (the repository build reports their axioms in `lean/BUILD_AXIOMS.txt`). See also the status of each cell in `results.tsv`.

## References

Every URL below was either found in saved copies of the source or fetched on 2026-12-27 (HTTP 200 with matching content). DOIs were confirmed through Crossref (journal papers) or the Zenodo API (Zenodo records). "(URL not confirmed)" marks a source for which no URL could be confirmed.

**Sources of the previous bounds in the results table, and prior work we build on**

1. Ramsey Graph Repository ("the registry"), https://www.ramseygraphs.org/. Each graph has a page `https://www.ramseygraphs.org/graph/<s>-<t>-<n>-<k>` (for example https://www.ramseygraphs.org/graph/4-11-102-1); the cell records were read from `https://www.ramseygraphs.org/api/cell/<s>/<t>.json`, together with the pages https://www.ramseygraphs.org/new, https://www.ramseygraphs.org/numbers, https://www.ramseygraphs.org/review and https://www.ramseygraphs.org/writeups, on 2026-12-27 from 01:03 to 03:5x UTC. Used for: the previous bound and its credit in 25 cells (the entries "registry *s-t-n-k*" in the table).
2. J. A. Liu (GitHub user jamesal1), *New lower bounds for small Ramsey numbers* (repository `ramsey_records`), GitHub, release v1.1.0, 2026-12-23, https://github.com/jamesal1/ramsey_records (release: https://github.com/jamesal1/ramsey_records/releases/tag/v1.1.0). The catalogue file is https://github.com/jamesal1/ramsey_records/blob/main/records.json; each record has a page `https://github.com/jamesal1/ramsey_records/blob/main/records/<ID>.md`. The ordered six-label lift is described in https://github.com/jamesal1/ramsey_records/blob/main/proofs/ORDERED.md and the search guide in https://github.com/jamesal1/ramsey_records/blob/main/LOW_CHOICE.md. Used for: the previous bound in 22 cells (the entries "Liu catalogue *ID*"); the six-fold ordered lift of the R(5,t) and R(9,t) cells. The same repository is the source of the registry graphs credited to "jamesal1 (GitHub user)".
3. D. Munro and contributors, *Leaps in Bounds* (bounds on mathematical constants, with certificates), https://leapsinbounds.org/ (Ramsey page: https://leapsinbounds.org/families/ramsey/) and https://github.com/daniel-munro/leaps-in-bounds (certificate tree: https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/ramsey). Used for: the certificate tree and pages read on 2026-12-27; previous bound in 7 cells (each linked to its certificate file in the table).
4. S. P. Radziszowski, *Small Ramsey Numbers*, Electronic Journal of Combinatorics, Dynamic Survey DS1, revision 18, 2026-04-24, https://doi.org/10.37236/21 (journal page: https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1). Used for: Tables Ia and IIa and the inequalities 2.3.e, 2.3.g/h, 2.3.i, 2.3.o; previous bound in R(7,23), R(8,17), R(8,21) and the reference labels [XSR2], [SLLL], [LinCa], [LiSLW].
5. A. Nagda, P. Raghavan and A. Thakurta (University of California, Berkeley, Google and Google DeepMind), *Reinforced Generation of Combinatorial Structures: Ramsey Numbers*, arXiv:2603.09172, 2026 (AlphaEvolve), https://arxiv.org/abs/2603.09172. Used for: the source of registry graph 4-13-138-1 (previous bound of R(4,13)); the works citing it were read for the comparison.
6. Google Research, `ramsey_number_bounds` (code and witness graphs of [5]), GitHub repository google-research/google-research, 2026, https://github.com/google-research/google-research/tree/master/ramsey_number_bounds. Used for: the database reference of registry graph 4-13-138-1.
7. W. Mitchell, *Thirteen lower bounds for two-colour Ramsey numbers from ordered lifts*, Zenodo, 2026-12-23, https://doi.org/10.5281/zenodo.25579221. Used for: credit for bounds from ordered lifts published before this release. The registry graphs credited to Will Mitchell in the table are linked to their registry pages; their registry records list no publication.
8. L. Kanthan, M. Basios and G. Lavender, *Lower bounds for three classical Ramsey numbers: R(4,18) >= 214, R(4,21) >= 268, R(8,16) >= 921 (colourings)*, Zenodo, 2026-12-19, https://doi.org/10.5281/zenodo.25417647. Used for: the previous bound of R(4,21).
9. L. Kanthan, M. Basios, G. Lavender and C. Ledbetter, *Lower bounds for four classical Ramsey numbers*, arXiv:2612.34717, 2026-12-21, https://arxiv.org/abs/2612.34717; colourings in https://github.com/turintech/ramsey-r5-10. The search used TurinTech AI's Artemis with SimpleRose's optimiser. Used for: the previous bound of R(7,13) (registry graph 7-13-515-1, credited to TurinTech AI (Artemis), with SimpleRose); read in full for the comparison.
10. E. Kuznetsov, witness graphs sent to the ramsey-witnesses project (November 2026), https://github.com/chrispbsmolen/ramsey-witnesses/tree/main/intake/witnesses (project: https://github.com/chrispbsmolen/ramsey-witnesses). Used for: the previous bounds of R(4,16) and R(6,14) (registry graphs 4-16-177-1 and 6-14-356-1); the (6,14) circulant on 356 vertices from which the R(6,14) graph starts.
11. Isaac Liu, *ramsey-lower-bounds: witness graphs, verifiers and Lean 4 certificates for classical Ramsey lower bounds*, GitHub https://github.com/tearsofphoenix/ramsey-lower-bounds and Zenodo, 2026-12-11, https://doi.org/10.5281/zenodo.25075903. Used for: the previous bound of R(4,17) (registry graph 4-17-200-1).
12. P. J. Chrisbacher, *R(4,23) >= 320: a 319-vertex Ramsey graph*, Zenodo, 2026-11-24, https://doi.org/10.5281/zenodo.24515233. Used for: the previous bound of R(4,23) (registry graph 4-23-319-1).
13. Byungkun Jang, *Computational results on classical Ramsey numbers: new lower bounds and nonexistence results for (5,5)-graphs*, GitHub https://github.com/8rulerstar/ramsey-lower-bounds and Zenodo (all versions: https://doi.org/10.5281/zenodo.24128875; version of 2026-12-03: https://doi.org/10.5281/zenodo.24767420). Used for: the previous bounds of R(7,12), R(7,18), R(8,18) (registry graphs) and R(8,20) ≥ 1459 (https://github.com/8rulerstar/ramsey-lower-bounds/tree/main/seven-position-gluing).
14. C. J. Beisel, *A seven-copy construction and new lower bounds for two-color Ramsey numbers*, draft, 2026, posted on the registry: https://www.ramseygraphs.org/pdf/2/beisel-2026-seven-copy-construction.pdf. Used for: the previous bound of R(7,16) (registry graph 7-16-707-1).
15. himin397 (GitHub user, https://github.com/himin397), Leaps in Bounds certificate `ramsey-10-15-lower-1313`, 2026-12-11, https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/ramsey/ramsey-10-15-lower-1313.yml, built by Theorem 9 of [17]. Used for: the previous bound of R(10,15) (registry graph 10-15-1312-1).
16. Petebacher, *Seven Ramsey lower bounds from lifted cyclotomic graphs* (repository `ramsey-lift2`), GitHub, release v1.0 (published 2026-12-18 03:51 UTC), https://github.com/Petebacher/ramsey-lift2/releases/tag/v1.0 (repository: https://github.com/Petebacher/ramsey-lift2). Used for: the previous bound of R(8,22).
17. X. Xu, Z. Xie, G. Exoo and S. P. Radziszowski, Constructive lower bounds on classical multicolor Ramsey numbers, *Electronic Journal of Combinatorics* 11(1) (2004), #R35, https://doi.org/10.37236/1788. Used for: the previous bounds of R(8,17) and R(8,21) (through DS1 §2.3(i)); the theorem behind registry graph 10-15-1312-1.
18. X. Xu, Z. Shao and S. P. Radziszowski, More constructive lower bounds on classical Ramsey numbers, *SIAM Journal on Discrete Mathematics* 25 (2011) 394–400, https://doi.org/10.1137/10080868X (confirmed through Crossref; the publisher page refuses automated requests). DS1 label [XSR2]. Used for: the previous bounds of R(5,17) and R(7,23).
19. W. Su, H. Luo, G. Li and Q. Li, Lower bounds of Ramsey numbers based on cubic residues, *Discrete Mathematics* 250 (2002) 197–209, https://doi.org/10.1016/S0012-365X(01)00283-7. DS1 label [SLLL]. Used for: the previous bound of R(7,21).
20. M. Lindsay and J. W. Cain, Improved lower bounds on the classical Ramsey numbers R(4,22) and R(4,25), preprint, arXiv:1510.06102, 2015, https://arxiv.org/abs/1510.06102. DS1 label [LinCa]. Used for: the previous bound of R(4,22).
21. Q. Li, W. Su, H. Luo and K. Wu, Lower bounds for some two-color Ramsey numbers, manuscript, 2011 (DS1 label [LiSLW]; cited by DS1 for the unpublished bound R(4,22) ≥ 314). (URL not confirmed.) Used for: the "Li et al." entry of R(4,22).
22. E. Tomita and T. Seki, An efficient branch-and-bound algorithm for finding a maximum clique, in *Discrete Mathematics and Theoretical Computer Science (DMTCS 2003)*, Lecture Notes in Computer Science 2731, Springer, 2003, https://doi.org/10.1007/3-540-45066-1_22 (confirmed through Crossref). Used for: the colouring bound in the checkers.

**Other sources read for the comparison** (`novelty/SOURCES.tsv`; none of them gives a previous bound in the table)

23. G. Exoo, Ramsey pages, https://cs.indstate.edu/ge/RAMSEY/ (home: https://cs.indstate.edu/ge/; also https://cs.indstate.edu/ge/SmallRamsey/ and https://cs.indstate.edu/ge/Paley/ramsey.html). Used for: checking for graphs in the 50 cells (none found).
24. B. McKay, Ramsey graph data page, https://users.cecs.anu.edu.au/~bdm/data/ramsey.html. Used for: same check (no file with s ≥ 4 and t ≥ 11).
25. House of Graphs, https://houseofgraphs.org/. Used for: search "ramsey" (no graph in the 50 cells).
26. G. Exoo and M. Tatarevic, New lower bounds for 28 classical Ramsey numbers, *Electronic Journal of Combinatorics* 22(3) (2015), #P3.11, https://doi.org/10.37236/5254; graphs also in https://github.com/milostatarevic/ramsey-numbers. Not a source of a bound in the table: DS1 [4] cites it (label [ExT]) for its R(4,11) lower bound, and [9] starts from its colouring of K_148.
27. Zenodo records named in `novelty/SOURCES.tsv`: C. Hamilton, *Formal Ramsey Theory Across Three Families* (2026-12-23), https://doi.org/10.5281/zenodo.25574630; D. Stevanović and I. Stanković, *Witness colourings for small Ramsey numbers: three new lower bounds and 25 rediscovered ones* (2026-12-26), https://doi.org/10.5281/zenodo.25663227; C. Hamilton, *Classical Ramsey Lower Bounds R(6,7) >= 116, R(6,8) >= 138, and R(8,11) >= 461, with Independent Confirmations* (2026-12-26), https://doi.org/10.5281/zenodo.25657403; P. J. Chrisbacher, *Two constructive increments for Ramsey numbers from Taylor graphs and twin blocks* (2026-12-18), https://doi.org/10.5281/zenodo.25393862.
28. Papers named in `novelty/SOURCES.tsv`: M. Kejriwal, *Small Ramsey numbers in Lean*, arXiv:2612.04412, https://arxiv.org/abs/2612.04412; S. Coniglio, F. Furini, I. Ljubić, P. San Segundo, J. Thüerauf and E. Traversi, *An Integer Programming Approach to Compute Lower Bounds for Ramsey Numbers Using Circulant Graphs*, arXiv:2608.18769, https://arxiv.org/abs/2608.18769; M. Abdelmoneum, P. Beneventano and T. Poggio, *pAI/MSc: ML Theory Research with Humans on the Loop*, arXiv:2604.20622 (the arXiv version of the MIT memo), https://arxiv.org/abs/2604.20622; C. Shangguan, *A tight lower bound for the Ramsey number r(4,t)*, arXiv:2612.25127, https://arxiv.org/abs/2612.25127; K. Chen, *On the Ramsey number r(4,t)*, arXiv:2612.25670, https://arxiv.org/abs/2612.25670; P. Raghavan, *Can AI assist in Mathematics and Computer Science research?*, Companion of the International Conference on Management of Data, 2026, https://doi.org/10.1145/3788853.3801143 (confirmed through Crossref; abstract only).
29. GitHub repositories named in `novelty/SOURCES.tsv`: https://github.com/AlexxRussell/ramsey-lower-bounds, https://github.com/fabiofurini/ramsey-number-lower-bounds, https://github.com/l4rp7/formal-conjectures-proofs, https://github.com/wamlat/ramsey-grind, https://github.com/ypwang61/ScaleAutoResearch-Ramsey, https://github.com/maximusrufus/openai-math-replays, https://github.com/pageman/ramsey-gpu-constructions (retraction note: https://github.com/pageman/ramsey-gpu-constructions/blob/main/docs/A40-4A-VOID-AUDIT.md), https://github.com/al-ramsey/al-ramsey.github.io, https://github.com/trailerswiftcrypto/ramsey-43-656-check; not reached on 2026-12-27: https://github.com/larianna-ramsey/larianna-ramsey.github.io, https://github.com/willkhinz/ramsey-r55, and Ramsey9584/Ramsey9584 (URL not confirmed: HTTP 404).
30. Bibliographic and search services used for the comparison: zbMATH Open, https://zbmath.org/; OpenAlex, https://openalex.org/; Semantic Scholar, https://www.semanticscholar.org/; arXiv, https://arxiv.org/; DataCite, https://datacite.org/; OSF, https://osf.io/; MathOverflow, https://mathoverflow.net/; Mathematics Stack Exchange, https://math.stackexchange.com/; GitLab, https://gitlab.com/; Hugging Face, https://huggingface.co/; Sourcegraph, https://sourcegraph.com/; searchcode, https://searchcode.com/; Codeberg, https://codeberg.org/ and figshare, https://figshare.com/ (both not reached that day); grep.app (URL not confirmed: HTTP 429). Zenodo records are cited by their DOI links above.
