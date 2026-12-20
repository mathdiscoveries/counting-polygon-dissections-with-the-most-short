# `PolygonDissectionShortestPaths`: Library Notes

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization of the
exact extremal maximum, classification, and enumeration of labelled polygon dissections
attaining the maximum shortest-path count `F_{m+1}`.

## Proof Architecture

1. **`Defs.lean`**: Defines `IsBoundaryAdj`, `StrictlyBetween`, `IsDiagonalPair`, `PairsCross`,
   `IsDiagonal`, `ChordsCross`, `IsDissection`, `DissectionAdj`, `IsWalk`, `IsShortestDist`,
   `walkCount`, `HasShortestPathCount`, `IsAntipodal`, `IsExtremalPair`, and `IsExtremalDissection`.
2. **`SeparationAndFibonacci.lean`**: Proves Separation Fact `(S)` via cyclic `clockwiseDist`,
   `shortest_dist_exists_unique`, the first-step walk-count recursion `walkCount_succ_eq_sum`,
   Claim A, and Lemma 1 (`shortest_paths_le_fib`).
3. **`LaddersAndCounting.lean`**: Proves cyclic rotation invariance (`rotPerm`/`rotDissection`),
   Lemma 2 (characterization of distance-`m` dissections as ladders), Lemma 3 (transfer-matrix
   recurrence forcing alternating slants with free rungs), `max_shortest_paths_even`,
   `extremal_pair_antipodal`, `count_extremal_for_antipodal_pair`, Lemma 4 (`extremal_pair_unique`
   for `m ≥ 4`), and `count_extremal_dissections_ge_four` (`m · 2^m`).
4. **`SmallAndOdd.lean`**: Proves `max_shortest_paths_odd` by inserting a degree-2 boundary
   vertex at index `1` and retaining the old boundary edge as the diagonal `{0, 2}`
   (`liftDissection`), and `count_extremal_dissections_small` (`3` for `m = 2`, `21` for `m = 3`
   via inclusion-exclusion on the three 8-element antipodal families).
5. **`Sanity.lean`**: 30 affirmative and negative definition tests covering the 15 specification
   definitions in `Challenge.lean`, plus 8 canonical hypothesis-satisfiability witnesses for the
   conditional compared theorems.
6. **`Verify.lean`**: Kernel `#check` and `#print axioms` audit over all 83 explicitly listed
   public theorems and lemmas (including all 9 compared theorems).

## Primary Antecedent Attribution

- **Wang, Győri, Tompkins, and Zhao**, *The number of induced paths in outerplanar graphs*,
  `arXiv:2604.11525v1` (13 Apr 2026), Section 4 (proof of Theorem 1.3): proves that two fixed
  vertices of an outerplanar graph admit at most `F_{k+1}` induced paths of length `k` and
  exhibits the rung-free lower-bound graph `G_t`. Because every shortest path is induced and
  every dissection graph `G(D)` is outerplanar with diameter at most `⌊n/2⌋`, this implies the
  sharp maximum `M(2m) = M(2m+1) = F_{m+1}` (independently formalized self-containedly in C1–C3
  with zero external hypotheses), as well as the immediate corollary C4 (`extremal_pair_antipodal`:
  since `F_{k+1} < F_{m+1}` for all `k < m` with `m ≥ 2` and non-antipodal pairs on the `2m`-gon
  have boundary distance `< m`, any maximizing pair is antipodal at distance `m`, also formalized
  self-containedly with zero external hypotheses).
- **Short and Walker**, *Geodesic Rosen continued fractions*, `arXiv:1310.1585v2` (2013/2015),
  Section 6 (Theorem 6.1 and Figure 6.2(c), pp. 16–17): proves Fibonacci geodesic-count bounds in
  hyperbolic Farey/Rosen `q`-chains (parameterized by corridor polygon count rather than graph
  edge distance) and exhibits in Figure 6.2(c) the extremal `4`-chain of `r = m - 1`
  quadrilaterals (`2m` vertices), which is the same rung-free alternating-slant ladder witness
  attaining `F_{m+1}`, without classifying optional rungs or counting all extremal labelled
  `2m`-gon dissections.
- **Further results beyond the cited antecedents:** Fixed-pair enumeration `2^m` for
  `m ≥ 3` / `2` for `m = 2` (C5, `count_extremal_for_antipodal_pair`) in the 9-theorem Comparator
  selection; the full structural alternating-slant ladder characterization equivalence
  (`extremal_zero_m_iff_buildAltLadder`, proved and axiom-checked in `LaddersAndCounting.lean` /
  `Verify.lean` outside the 9-theorem Comparator selection); uniqueness of the extremal antipodal
  pair for `m ≥ 4` (C6); the exact count `m · 2^m` for `m ≥ 4` (C7); and the sharp small-case
  counts `3` (`m = 2`) and `21` (`m = 3`) (C8).

## Trust Boundary

All 9 compared theorems (8 core + 1 auxiliary) are proved unconditionally in pure-kernel Lean 4
with zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero external hypotheses, and
Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
