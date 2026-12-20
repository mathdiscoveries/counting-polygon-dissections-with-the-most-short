# Counting Polygon Dissections with the Most Shortest Paths

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization
packaged for the Palomar Registry. It proves the exact maximum shortest-path count
`M(2m) = M(2m + 1) = F_{m+1}` (`F_1 = F_2 = 1`) over all labelled dissections of a
convex polygon, classifies all maximizing dissections of the `2m`-gon as alternating
ladders (`2^m` per antipodal pair for `m ≥ 3`, `2` for `m = 2`), proves uniqueness of
the extremal antipodal pair for `m ≥ 4`, and establishes the exact count `m · 2^m`
(`m ≥ 4`) together with the sharp small cases `3` (`m = 2`) and `21` (`m = 3`).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion destination:** https://mathdiscoveries.org/results/counting-polygon-dissections-with-the-most-short
- **License:** Apache-2.0

## Main Results (`Challenge.lean`, 9 compared theorems)

Eight core theorems (`comparator-roles.json` role `core`):

- `PolygonDissectionShortestPaths.shortest_paths_le_fib` (**C1 / Lemma 1**): at shortest distance `k` in any dissection of an `n`-gon (`n ≥ 3`), `σ_D(u, v) ≤ F_{k+1}`.
- `PolygonDissectionShortestPaths.max_shortest_paths_even` (**C2 / Theorem (a) even**): for every `m ≥ 2`, `M(2m) = F_{m+1}`.
- `PolygonDissectionShortestPaths.max_shortest_paths_odd` (**C3 / Theorem (a) odd**): for every `m ≥ 2`, `M(2m + 1) = F_{m+1}`.
- `PolygonDissectionShortestPaths.extremal_pair_antipodal` (**C4 / Theorem (b) antipodality**): for `m ≥ 2`, every pair attaining `F_{m+1}` on a `2m`-gon is antipodal at distance `m`.
- `PolygonDissectionShortestPaths.count_extremal_for_antipodal_pair` (**C5 / Theorem (b) fixed-pair count**): each fixed antipodal pair of the `2m`-gon has `2^m` extremal dissections for `m ≥ 3` (`2` for `m = 2`).
- `PolygonDissectionShortestPaths.extremal_pair_unique` (**C6 / Lemma 4**): for `m ≥ 4`, every extremal dissection of the `2m`-gon has a unique unordered extremal pair.
- `PolygonDissectionShortestPaths.count_extremal_dissections_ge_four` (**C7 / Theorem (c) main**): for every `m ≥ 4`, exactly `m · 2^m` labelled dissections of the `2m`-gon attain `F_{m+1}`.
- `PolygonDissectionShortestPaths.count_extremal_dissections_small` (**C8 / Theorem (c) small cases**): exact count `3` for `m = 2` (square) and `21` for `m = 3` (hexagon).

One auxiliary lemma (`comparator-roles.json` role `aux`):

- `PolygonDissectionShortestPaths.shortest_dist_exists_unique` (**A1**): existence, uniqueness, and `2k ≤ n` bound for shortest-path distances in any dissection of an `n`-gon (`n ≥ 3`).

## Definition Domain Conventions

- Vertices of the convex `n`-gon are cyclically labelled by `Fin n`. A dissection `D : Finset (Sym2 (Fin n))` is any set of pairwise non-crossing diagonals (the empty set and triangulations are both included), and labelled dissections differing by rotation or reflection are distinct.
- Boundary adjacency (`IsBoundaryAdj`) and clockwise open-arc ordering (`StrictlyBetween`) are defined directly with `<` and `+ 1` on `Fin n` values, using zero natural-number subtraction and zero division/modulo operators.
- Walks of length `k` are functions `p : Fin (k + 1) → Fin n` with adjacent consecutive steps; shortest distance (`IsShortestDist`) is stated relationally (avoiding `Nat.find`/`sInf` sentinel values), and `walkCount` counts length-`k` walks via `Nat.card` on the finite subtype.

## Files

- `Challenge.lean`: tactic-free public definitions (15 definitions) and all 9 compared theorem stubs (`sorry` placeholders for Palomar Comparator).
- `Solution.lean`: re-exports `PolygonDissectionShortestPaths` matching all 9 compared theorems in `comparator.json`.
- `PolygonDissectionShortestPaths.lean`: root barrel re-exporting all proof modules.
- `PolygonDissectionShortestPaths/Defs.lean`: the 15 public definitions.
- `PolygonDissectionShortestPaths/SeparationAndFibonacci.lean`: cyclic order, Separation Fact `(S)`, `shortest_dist_exists_unique`, first-step recursion, Claim A, and Lemma 1 (`shortest_paths_le_fib`).
- `PolygonDissectionShortestPaths/LaddersAndCounting.lean`: cyclic rotation symmetry, Lemma 2 (ladders), Lemma 3 (alternating slants transfer recurrence), Theorems (a) even and (b), Lemma 4 (uniqueness for `m ≥ 4`), and Theorem (c) (`m · 2^m`).
- `PolygonDissectionShortestPaths/SmallAndOdd.lean`: Theorem (a) odd `n = 2m + 1` by inserting a degree-2 boundary vertex at index `1` and retaining the old boundary edge as the diagonal `{0, 2}` (`liftDissection`), and Theorem (c) small cases `m = 2` (`3`) and `m = 3` (`21`).
- `PolygonDissectionShortestPaths/Verify.lean`: kernel `#print axioms` harness over 83 explicitly listed theorems and lemmas, including all 9 compared theorems and the supporting-library equivalence `extremal_zero_m_iff_buildAltLadder` (public definitions such as `walkCount` and `buildAltLadder` have no direct axiom query; `Sanity.lean` is built separately).
- `PolygonDissectionShortestPaths/Sanity.lean`: affirmative/negative definition tests covering all 15 public definitions plus 8 canonical hypothesis-satisfiability witnesses covering all conditional compared theorems.
- `PolygonDissectionShortestPaths/BARRIERS.md`: records zero outside-Lean barriers (100% pure-kernel Lean 4 coverage).

## Build and Check

```bash
lake exe cache get
lake build
lake env lean PolygonDissectionShortestPaths/Verify.lean
lake build PolygonDissectionShortestPaths.Sanity
```

`lake build` compiles the default Lake targets (`PolygonDissectionShortestPaths`, `Challenge`, and `Solution`). `Verify.lean` checks kernel axioms across 83 listed theorems and lemmas (including all 9 compared theorems; public definitions such as `walkCount` and `buildAltLadder` are not directly queried), confirming only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` outside `Challenge.lean` and zero `native_decide`. Independent `Challenge`/`Solution` equivalence checking runs via Palomar Comparator after submission.

## Prior Work

- Wang, Győri, Tompkins, and Zhao, [The number of induced paths in outerplanar graphs](https://arxiv.org/abs/2604.11525), `arXiv:2604.11525v1` (13 Apr 2026), Section 4 — proves at most `F_{k+1}` induced paths of length `k` between two fixed vertices of an outerplanar graph and gives the rung-free lower-bound graph `G_t`, which implies the maximum value `M(n) = F_{⌊n/2⌋ + 1}` without counting all maximizing dissections.
- Short and Walker, [Geodesic Rosen continued fractions](https://arxiv.org/abs/1310.1585), `arXiv:1310.1585v2` (2013/2015), Section 6 (Theorem 6.1, Figure 6.2(c)) — proves Fibonacci geodesic-count bounds for `q`-gon corridors (parameterized by corridor polygon count rather than graph edge distance) and exhibits in Figure 6.2(c) the extremal `4`-chain of `r = m - 1` quadrilaterals (`2m` vertices), which is the same rung-free alternating ladder witness attaining `F_{m+1}`, without classifying optional rungs or enumerating all extremal labelled convex `2m`-gon dissections.
- Yu and Zhu, [The Maximum Number of Shortest Paths in Graphs](https://arxiv.org/abs/2609.02334), `arXiv:2609.02334` (2026) — studies maximum shortest-path counts in bounded-degree graphs (distinct graph class from convex polygon dissections).
- Zhai and Wang, [Label-based routing for a family of small-world Farey graphs](https://doi.org/10.1038/srep25621), *Scientific Reports* 6, 25621 (`doi:10.1038/srep25621`, 2016) — computes Fibonacci-product shortest-path counts in a recursive family of small-world Farey graphs without counting extremal labelled `2m`-gon dissections.
- Benjamini and Tzalik, [On the Number of Shortest Paths in Graphs](https://arxiv.org/abs/2311.10014), `arXiv:2311.10014v1` (2023) — proves degree-bounded upper bounds on shortest paths at distance `t` (distinct graph class from outerplanar dissections).
- Knor, Sedlar, Škrekovski, and Zhang, [Counting geodesic paths in graphs](https://arxiv.org/abs/2604.04907), `arXiv:2604.04907v2` (2026) — studies total geodesic subpath counts summed over all vertex pairs rather than single-pair maximization over polygon dissections.
- Matolcsi and Nagy, [Generalized Outerplanar Turán numbers and maximum number of k-vertex subtrees](https://arxiv.org/abs/2102.11746), `arXiv:2102.11746v1` (2021) — determines generalized outerplanar Turán numbers for cycles and paths (different global quantity).
- Paulin, [Largest values of the Stern sequence, alternating binary expansions and continuants](https://arxiv.org/abs/1608.08322), `arXiv:1608.08322v1` (2016) — studies row maxima of Stern's diatomic array via continuants and Fibonacci identities (algebraic context for the alternating adjacent-pair transfers without polygon-dissection classification or enumeration).
- OEIS Foundation Inc., [A103609](https://oeis.org/A103609) (Fibonacci numbers repeated, `a(n) = F_{⌊n/2⌋}` at offset 0, matching `M(n) = a(n+2)`) and [A036289](https://oeis.org/A036289) (`n · 2^n`).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
