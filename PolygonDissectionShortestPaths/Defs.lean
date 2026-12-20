module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace PolygonDissectionShortestPaths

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

end PolygonDissectionShortestPaths
