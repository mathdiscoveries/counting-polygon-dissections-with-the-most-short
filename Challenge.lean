module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace PolygonDissectionShortestPaths

/-!
# Polygon Dissections with the Most Shortest Paths

A convex `n`-gon has cyclically labelled vertices `0, 1, ..., n - 1` (`Fin n`).
A dissection `D` is any set of pairwise non-crossing diagonals (the empty set and
triangulations are included). In the graph `G(D)` formed by the boundary cycle plus `D`,
let `d_D(u, v)` be the shortest-path distance and `σ_D(u, v)` the number of shortest
`u`–`v` walks in `G(D)`.

This file states the complete extremal theorem (all `n ≥ 4`, Fibonacci `F_1 = F_2 = 1`):
- **Lemma 1:** At distance `k`, `σ_D(u, v) ≤ F_{k+1}`.
- **Theorem (a):** Maximum `M(2m) = M(2m + 1) = F_{m+1}` for all `m ≥ 2`.
- **Theorem (b):** For the `2m`-gon (`m ≥ 2`), every pair attaining `F_{m+1}` is antipodal
  at distance `m`, and each fixed antipodal pair has exactly `2^m` (`m ≥ 3`) or `2` (`m = 2`)
  extremal dissections.
- **Lemma 4 & Theorem (c):** For `m ≥ 4`, every extremal dissection has a unique extremal
  antipodal pair, so the total count of extremal labelled dissections of the `2m`-gon is
  `m · 2^m` (`m ≥ 4`), with exact small cases `3` (`m = 2`) and `21` (`m = 3`).
-/

/-- Boundary cycle adjacency on the cyclically labelled `n`-gon (`Fin n`). -/
def IsBoundaryAdj (n : ℕ) (u v : Fin n) : Prop :=
  (u.val + 1 = v.val ∨ (u.val + 1 = n ∧ v.val = 0)) ∨
  (v.val + 1 = u.val ∨ (v.val + 1 = n ∧ u.val = 0))

/-- `w` lies strictly on the clockwise open boundary arc from `u` to `v`. -/
def StrictlyBetween (n : ℕ) (u v w : Fin n) : Prop :=
  (u.val < w.val ∧ w.val < v.val) ∨
  (v.val < u.val ∧ (u.val < w.val ∨ w.val < v.val))

/-- `{u, v}` is a diagonal (non-identical, non-consecutive vertices). -/
def IsDiagonalPair (n : ℕ) (u v : Fin n) : Prop :=
  u ≠ v ∧ ¬ IsBoundaryAdj n u v

/-- Two vertex pairs `(a, b)` and `(c, d)` strictly cross as chords of the `n`-gon. -/
def PairsCross (n : ℕ) (a b c d : Fin n) : Prop :=
  (StrictlyBetween n a b c ∧ StrictlyBetween n b a d) ∨
  (StrictlyBetween n a b d ∧ StrictlyBetween n b a c)

/-- Unordered pair `e : Sym2 (Fin n)` is a diagonal of the `n`-gon. -/
def IsDiagonal (n : ℕ) (e : Sym2 (Fin n)) : Prop :=
  ∃ u v : Fin n, e = s(u, v) ∧ IsDiagonalPair n u v

/-- Two unordered chords `e₁, e₂ : Sym2 (Fin n)` cross in the interior of the `n`-gon. -/
def ChordsCross (n : ℕ) (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  ∃ a b c d : Fin n, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧ PairsCross n a b c d

/-- A labelled dissection `D` of the `n`-gon is any set of pairwise non-crossing diagonals. -/
def IsDissection (n : ℕ) (D : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ D, IsDiagonal n e) ∧ (∀ e₁ ∈ D, ∀ e₂ ∈ D, ¬ ChordsCross n e₁ e₂)

/-- Adjacency in the dissection graph `G(D)` (boundary edges together with diagonals in `D`). -/
def DissectionAdj (n : ℕ) (D : Finset (Sym2 (Fin n))) (u v : Fin n) : Prop :=
  IsBoundaryAdj n u v ∨ s(u, v) ∈ D

/-- `p : Fin (k + 1) → Fin n` is a walk of length `k` from `u` to `v` in `G(D)`. -/
def IsWalk (n : ℕ) (D : Finset (Sym2 (Fin n))) (k : ℕ) (u v : Fin n)
    (p : Fin (k + 1) → Fin n) : Prop :=
  p 0 = u ∧ p (Fin.last k) = v ∧
  ∀ i : Fin k, DissectionAdj n D (p i.castSucc) (p i.succ)

/-- `k` is the shortest-path distance from `u` to `v` in `G(D)`. -/
def IsShortestDist (n : ℕ) (D : Finset (Sym2 (Fin n))) (u v : Fin n) (k : ℕ) : Prop :=
  (∃ p : Fin (k + 1) → Fin n, IsWalk n D k u v p) ∧
  (∀ j : ℕ, j < k → ¬ ∃ p : Fin (j + 1) → Fin n, IsWalk n D j u v p)

/-- Number of length-`k` walks from `u` to `v` in `G(D)`. -/
noncomputable def walkCount (n : ℕ) (D : Finset (Sym2 (Fin n))) (k : ℕ) (u v : Fin n) : ℕ :=
  Nat.card {p : Fin (k + 1) → Fin n // IsWalk n D k u v p}

/-- `s` is the number `σ_D(u, v)` of shortest `u`–`v` paths in `G(D)`. -/
def HasShortestPathCount (n : ℕ) (D : Finset (Sym2 (Fin n))) (u v : Fin n) (s : ℕ) : Prop :=
  ∃ k : ℕ, IsShortestDist n D u v k ∧ walkCount n D k u v = s

/-- Two vertices of the `2m`-gon are antipodal (opposite on the boundary cycle). -/
def IsAntipodal (m : ℕ) (u v : Fin (2 * m)) : Prop :=
  u.val + m = v.val ∨ v.val + m = u.val

/-- `(D, u, v)` attains the maximum shortest-path count `F_{m+1}` on the `2m`-gon. -/
def IsExtremalPair (m : ℕ) (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m)) : Prop :=
  IsDissection (2 * m) D ∧ HasShortestPathCount (2 * m) D u v (Nat.fib (m + 1))

/-- Dissection `D` of the `2m`-gon attains `F_{m+1}` shortest paths for at least one pair. -/
def IsExtremalDissection (m : ℕ) (D : Finset (Sym2 (Fin (2 * m)))) : Prop :=
  IsDissection (2 * m) D ∧
  ∃ u v : Fin (2 * m), HasShortestPathCount (2 * m) D u v (Nat.fib (m + 1))

/-! ## Compared Theorems (9 statements: 8 core + 1 auxiliary) -/

/-- Auxiliary: every pair of vertices in any dissection of an `n`-gon (`n ≥ 3`) has a unique
    shortest-path distance `k`, satisfying `2 * k ≤ n`. -/
theorem shortest_dist_exists_unique (n : ℕ) (hn : 3 ≤ n)
    (D : Finset (Sym2 (Fin n))) (hD : IsDissection n D) (u v : Fin n) :
    ∃ k : ℕ, IsShortestDist n D u v k ∧ 2 * k ≤ n ∧
      ∀ k' : ℕ, IsShortestDist n D u v k' → k' = k := by
  sorry

/-- Core (Lemma 1): in any dissection of an `n`-gon (`n ≥ 3`), if `d_D(u, v) = k` then
    `σ_D(u, v) ≤ F_{k+1}`. -/
theorem shortest_paths_le_fib (n : ℕ) (hn : 3 ≤ n)
    (D : Finset (Sym2 (Fin n))) (hD : IsDissection n D)
    (u v : Fin n) (k : ℕ) (hk : IsShortestDist n D u v k) :
    walkCount n D k u v ≤ Nat.fib (k + 1) := by
  sorry

/-- Core (Theorem (a), even `n = 2m`): for every `m ≥ 2`, `M(2m) = F_{m+1}`. -/
theorem max_shortest_paths_even (m : ℕ) (hm : 2 ≤ m) :
    (∀ (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m)) (s : ℕ),
      IsDissection (2 * m) D → HasShortestPathCount (2 * m) D u v s → s ≤ Nat.fib (m + 1)) ∧
    (∃ (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m)), IsExtremalPair m D u v) := by
  sorry

/-- Core (Theorem (a), odd `n = 2m + 1`): for every `m ≥ 2`, `M(2m + 1) = F_{m+1}`. -/
theorem max_shortest_paths_odd (m : ℕ) (hm : 2 ≤ m) :
    (∀ (D : Finset (Sym2 (Fin (2 * m + 1)))) (u v : Fin (2 * m + 1)) (s : ℕ),
      IsDissection (2 * m + 1) D → HasShortestPathCount (2 * m + 1) D u v s →
        s ≤ Nat.fib (m + 1)) ∧
    (∃ (D : Finset (Sym2 (Fin (2 * m + 1)))) (u v : Fin (2 * m + 1)),
      IsDissection (2 * m + 1) D ∧ HasShortestPathCount (2 * m + 1) D u v (Nat.fib (m + 1))) := by
  sorry

/-- Core (Theorem (b), antipodality): for every `m ≥ 2`, any pair `(u, v)` attaining
    `σ_D(u, v) = F_{m+1}` on a dissection of the `2m`-gon is antipodal at distance `m`. -/
theorem extremal_pair_antipodal (m : ℕ) (hm : 2 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m))
    (h : IsExtremalPair m D u v) :
    IsAntipodal m u v ∧ IsShortestDist (2 * m) D u v m := by
  sorry

/-- Core (Theorem (b), fixed-pair count): for a fixed antipodal pair `(u, v)` of the
    `2m`-gon, the number of dissections with `σ_D(u, v) = F_{m+1}` is `2^m` when `m ≥ 3`
    and `2` when `m = 2`. -/
theorem count_extremal_for_antipodal_pair (m : ℕ) (hm : 2 ≤ m)
    (u v : Fin (2 * m)) (huv : IsAntipodal m u v) :
    Nat.card {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalPair m D u v} =
      if m = 2 then 2 else 2 ^ m := by
  sorry

/-- Core (Lemma 4): for `m ≥ 4`, every extremal dissection of the `2m`-gon has a unique
    unordered extremal pair of vertices. -/
theorem extremal_pair_unique (m : ℕ) (hm : 4 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) (u v u' v' : Fin (2 * m))
    (h1 : IsExtremalPair m D u v) (h2 : IsExtremalPair m D u' v') :
    (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) := by
  sorry

/-- Core (Theorem (c), main claim): for every `m ≥ 4`, exactly `m · 2^m` labelled
    dissections of the `2m`-gon attain the maximum shortest-path count `F_{m+1}`. -/
theorem count_extremal_dissections_ge_four (m : ℕ) (hm : 4 ≤ m) :
    Nat.card {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalDissection m D} = m * 2 ^ m := by
  sorry

/-- Core (Theorem (c), sharp small cases): the exact count of extremal labelled dissections
    is `3` for `m = 2` (the square) and `21` for `m = 3` (the hexagon). -/
theorem count_extremal_dissections_small :
    Nat.card {D : Finset (Sym2 (Fin 4)) // IsExtremalDissection 2 D} = 3 ∧
    Nat.card {D : Finset (Sym2 (Fin 6)) // IsExtremalDissection 3 D} = 21 := by
  sorry

end PolygonDissectionShortestPaths
