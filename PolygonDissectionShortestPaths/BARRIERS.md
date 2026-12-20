# Outside-Lean Barriers (`PolygonDissectionShortestPaths`)

**Outside-Lean barriers: 0** (100% pure-kernel Lean 4 coverage).

All 9 tracked compared claims (8 core theorems C1–C8 covering Lemma 1, Theorems (a) even/odd,
(b) antipodality, distance `m`, and fixed-pair enumeration, Lemma 4, and Theorem (c) `m · 2^m`
plus small cases `3, 21`, and 1 auxiliary lemma A1) — together with the supporting-library
structural alternating-slant ladder characterization `extremal_zero_m_iff_buildAltLadder` in
`LaddersAndCounting.lean` (axiom-checked in `Verify.lean`, outside the 9-theorem Comparator
selection) — are formalized unconditionally in pure-kernel Lean 4 (`v4.35.0` + targeted Mathlib
imports) with zero external hypotheses, zero `sorry` outside `Challenge.lean` Comparator stubs,
zero `native_decide`, and Lean's standard three axioms (`propext`, `Classical.choice`,
`Quot.sound`) only.

## Primary Antecedent Attribution

- **Wang, Győri, Tompkins, and Zhao**, *The number of induced paths in outerplanar graphs*,
  `arXiv:2604.11525v1` (13 Apr 2026), Section 4 (proof of Theorem 1.3): proves that two fixed
  vertices of an outerplanar graph admit at most `F_{k+1}` induced paths of length `k` and
  exhibits the rung-free lower-bound graph `G_t`. Because every shortest path is induced and
  every dissection graph `G(D)` is outerplanar with diameter at most `⌊n/2⌋`, this directly
  implies the sharp maximum `M(2m) = M(2m+1) = F_{m+1}` (formalized self-containedly in C1–C3
  with zero external hypotheses) and the direct corollary C4 (`extremal_pair_antipodal`: since
  `F_{k+1} < F_{m+1}` for all `k < m` with `m ≥ 2` and every non-antipodal pair on the `2m`-gon
  has a boundary walk shorter than `m`, any maximizing pair must be antipodal at distance `m`,
  also formalized self-containedly with zero external hypotheses).
- **Short and Walker**, *Geodesic Rosen continued fractions*, `arXiv:1310.1585v2` (2013/2015),
  Section 6 (Theorem 6.1 and Figure 6.2(c), pp. 16–17): proves Fibonacci geodesic-count bounds in
  `q`-chains parameterized by corridor polygon count (rather than edge distance) and exhibits in
  Figure 6.2(c) the extremal `4`-chain of `r = m - 1` quadrilaterals (`2m` vertices), which is
  the same rung-free alternating-slant ladder witness attaining `F_{m+1}`, without classifying
  optional rungs or counting all extremal labelled `2m`-gon dissections.
- **Further results beyond the cited antecedents:** Fixed-pair enumeration `2^m` for
  `m ≥ 3` / `2` for `m = 2` (C5, `count_extremal_for_antipodal_pair`) in the 9-theorem Comparator
  selection; the supporting-library inverse characterization of all maximizing dissections of the
  `2m`-gon as alternating-slant ladders with `m - 1` free horizontal rungs
  (`extremal_zero_m_iff_buildAltLadder` in `LaddersAndCounting.lean`, axiom-checked in
  `Verify.lean` outside `Challenge.lean` and `comparator.json`); uniqueness of the extremal
  antipodal pair for `m ≥ 4` (C6); the exact count `m · 2^m` for `m ≥ 4` (C7); and the sharp
  small-case counts `3` (`m = 2`) and `21` (`m = 3`) (C8).
