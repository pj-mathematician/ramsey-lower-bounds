# Recovering the numbered graph from the construction

Read `CREDITS-row8.md` before using this description. The same rule builds nine graphs; the ordered base and the numbers of blocks and singles vary. No search or solver is needed to recover the graph6 bytes.

For cell `8-t`, use `block_count = b` and `single_count = m` in `checks/8-16/v1.1/reviewer-r20-review-blue.json` for the included cell. There are `N=21b+m+24` vertices, numbered from zero. The first `21b` are block-label pairs `(i,a)` with number `21i+a` and `0≤a<21`. Next come the `m` singles, in order, and finally the 24 additional label vertices, in order. The ordered base has `b+m` points, block points first. In `lean/SqPack/T13/Opus/Label/G8<t>D.lean`, bit `j−i` of the integer `rows[i]` records the red base edge from `i` to `j` for `i<j` (substitute the actual decimal target for `<t>`). `Rows.lean` in that same directory defines the common `joinRows` table for the additional vertices. Bit zero is the least significant bit.

For a pair of *distinct* vertices, use its smaller numbered endpoint first:

| Pair | Red exactly when |
|---|---|
| Within one block, labels `a,d` | `d−a` is divisible by neither 3 nor 7. |
| Different blocks `i<j`, labels `a,d` respectively | The base edge `ij` is red, **or** `(d−a) mod 21` is one of `3,6,7,12,14`. The order of the blocks matters. |
| A single and a block vertex, or two singles | The two corresponding base points are joined. The label inside the block does not matter. |
| Additional vertex `h` and a block vertex with label `a` | Bit `a` of `joinRows[h][1]` is set. |
| Additional vertex and single | Never. |
| Additional vertices `g<h` | Bit `g` of `joinRows[h][2]` is set. |

The diagonal is zero and all other pairs are blue. Only (8,16) is included in v1.1: 46 blocks, 26 singles and 24 label vertices. `python3 -B verify/row8_bytes.py` checks all 515,620 unordered pairs against the formal tables and both attaining sets. This establishes the byte link, not the two exclusions. `python3 -B verify/verify.py --v11 --jobs 2` recomputes both exclusions.
