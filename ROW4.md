# A 25-point extension: R(4,t) ≥ 21t − 121 for t ≥ 17

Start with [the numbered 235-vertex graph](graphs/R4_17_n235.g6). The first 210 vertices are `(i,x)`, numbered `21i+x`, for `0 ≤ i < 10` and `x` modulo 21. Within a layer, join labels whose difference is a unit. From an earlier layer to a later layer, join if the later minus the earlier label belongs to `{3,6,7,12,14}` modulo 21. The last 25 vertices are the wing; their edges and neighbours are specified in the file, or equivalently by `stars false` and `links false` in [`RoundSixtyTwoData.lean`](lean/SqPack/T13/RoundSixtyTwoData.lean). This is one specified graph, not a claim about arbitrary wings.

For `r ≥ 0` insert `r` new layers **after the first six old layers**, using the same ordered rule. Keep every old adjacency; join no new vertex to the wing. Call the graph `G_r`. Its order is `235+21r`.

**Finite checks.** For `r=0,…,6`, each `G_r` has clique number 3 and independence number `16+r`. The bare chain of seven layers has independence number 12. Reproduce these finite checks, including the all-pairs core checks, with `python3 -B verify/pump.py` (GCC C++17). The computation considers every independent wing subset. Within each layer it enumerates every independent label subset that can still be used; its state for later layers is the intersection of the earlier sites' non-neighbour masks. Keeping the greatest cardinality at an identical state is exact. Permutations used to identify states are checked against the numbered graph. Red is a separate triangle/common-neighbour test on the complete file. No large-`r` extrapolation is used.

**Why these checks suffice.** Deleting any new layers gives, with the remaining layers in order, exactly the corresponding smaller graph. A red 4-clique would occupy at most four new layers; retain just those to contradict a finite check. If an independent set meets seven new layers in at least two sites each, retaining those seven layers alone gives at least 14 independent sites on the bare seven-layer chain, impossible. Thus at most six new layers meet the set twice or more. Retain just those `h ≤ 6` layers and all old vertices; at most one site is lost per discarded layer. The set therefore has size at most `(16+h)+(r−h)=16+r`. This proves `G_r` has neither a red K4 nor a blue K_(17+r). Setting `r=t−17` gives `R(4,t) ≥ 235+21r+1 = 21t−121`.

**Formal statement.** [`SqPack.T13.RoundSixtyTwoWitness.ramsey_4_linear`](lean/SqPack/T13/RoundSixtyTwoBound.lean) proves this for every natural `target ≥ 17` using `classicalRamseyNumber` (the least unavoidable order). The formal proof uses the verified layer walk and a finite gap test. Its evaluator dependencies are disclosed in [the axiom report](checks/4-17/v1.1/axioms.txt). The order-256 replacement is separately certified; it need not be this one-layer insertion.

**Comparison.** The older pure chain gives `21t−125` for `t≥11`. The earlier 24-point and 27-point wings give `21t−122` for `t≥16` and `21t−119` for `t≥19` respectively. The present line gives the best bounds found on December 31 at **17 and 18**; at every `t≥19` the published 27-point line is two higher. None of these linear constructions asserts optimal asymptotic growth.

| t | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| DS1.18 printed row four | 200 | 205 | 213 | 234 | 242 | 314 | — | — |
| DS1 numerical comparison | 200 | 205 | 213 | 234 | 242 | 314 | 319 | 324 |
| This line | 236 | 257 | 278 | 299 | 320 | 341 | 362 | 383 |
| Earlier 27-point line | — | — | 280 | 301 | 322 | 343 | 364 | 385 |

The numerical comparison uses the explicit seeds of [DS1.18](https://doi.org/10.37236/21), monotonicity in both colours, the applicable §2.3 triangle/increment/union–Xu–Xie and odd-clique recurrences, and the rectangular product, with no project witnesses as seeds. In particular §2.3(i) uses `4R(k,l−1)−3`. The common-induced-subgraph refinement needs an actual common subgraph; upper bounds, conjectures and asymptotic statements are not numerical certificates here. The comparison is not an upper bound on every possible application of DS1 constructions.
