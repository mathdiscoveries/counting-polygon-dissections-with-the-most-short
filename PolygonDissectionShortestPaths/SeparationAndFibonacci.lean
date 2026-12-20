module

public import PolygonDissectionShortestPaths.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace PolygonDissectionShortestPaths

/-!
# Cyclic Separation and the Fibonacci Shortest-Path Bound (Lemma 1)

Establishes:
1. Basic cyclic order facts on `Fin n` via `clockwiseDist` and `StrictlyBetween`.
2. Separation fact `(S)`: an edge `{x, y}` in a non-crossing dissection separates the two
   open arcs of the boundary cycle, so every walk between opposite open arcs hits `x` or `y`.
3. `shortest_dist_exists_unique`: existence, uniqueness, and `2 * k ≤ n` bound for shortest
   distances in any dissection of an `n`-gon (`n ≥ 3`).
4. `walkCount_succ_eq_sum`: first-step recursion `σ(u, v) = ∑_{x ∈ N⁺(u)} σ(x, v)`.
5. `shortest_paths_le_fib` (Lemma 1): `d_D(u, v) = k → σ_D(u, v) ≤ F_{k+1}`.
-/

/-! ## Section 1: Cyclic Order and `clockwiseDist` -/

def clockwiseDist (n : ℕ) (u v : Fin n) : ℕ :=
  if u.val ≤ v.val then v.val - u.val else v.val + n - u.val

lemma clockwiseDist_lt (n : ℕ) (u v : Fin n) : clockwiseDist n u v < n := by
  unfold clockwiseDist
  split_ifs <;> omega

lemma clockwiseDist_eq_zero_iff (n : ℕ) (u v : Fin n) :
    clockwiseDist n u v = 0 ↔ u = v := by
  unfold clockwiseDist
  constructor
  · intro h
    split_ifs at h with hle
    · exact Fin.ext (by omega)
    · exfalso; omega
  · rintro rfl; simp

lemma clockwiseDist_pos_of_ne {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    0 < clockwiseDist n u v := by
  have hne : clockwiseDist n u v ≠ 0 := by
    intro h0; exact h ((clockwiseDist_eq_zero_iff n u v).mp h0)
  omega

lemma clockwiseDist_add_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    clockwiseDist n u v + clockwiseDist n v u = n := by
  unfold clockwiseDist
  have hne : u.val ≠ v.val := fun he => h (Fin.ext he)
  split_ifs <;> omega

lemma strictlyBetween_iff_clockwiseDist {n : ℕ} (u v w : Fin n) :
    StrictlyBetween n u v w ↔
      0 < clockwiseDist n u w ∧ clockwiseDist n u w < clockwiseDist n u v := by
  unfold StrictlyBetween clockwiseDist
  split_ifs <;> omega

lemma strictlyBetween_irrefl_left {n : ℕ} (u v : Fin n) : ¬ StrictlyBetween n u v u := by
  rw [strictlyBetween_iff_clockwiseDist]
  simp [clockwiseDist]

lemma strictlyBetween_irrefl_right {n : ℕ} (u v : Fin n) : ¬ StrictlyBetween n u v v := by
  rw [strictlyBetween_iff_clockwiseDist]
  omega

lemma strictlyBetween_ne {n : ℕ} {u v w : Fin n} (h : StrictlyBetween n u v w) :
    w ≠ u ∧ w ≠ v := by
  constructor
  · intro heq; subst heq; exact strictlyBetween_irrefl_left _ _ h
  · intro heq; subst heq; exact strictlyBetween_irrefl_right _ _ h

lemma strictlyBetween_asymm {n : ℕ} {u v w : Fin n}
    (h1 : StrictlyBetween n u v w) (h2 : StrictlyBetween n v u w) : False := by
  unfold StrictlyBetween at h1 h2
  omega

lemma strictlyBetween_trichotomy {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    StrictlyBetween n u v w ∨ StrictlyBetween n v u w := by
  have h1 : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have h2 : w.val ≠ u.val := fun h => hwu (Fin.ext h)
  have h3 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
  unfold StrictlyBetween
  omega

lemma strictlyBetween_rot_left {n : ℕ} {a b c d : Fin n}
    (h1 : StrictlyBetween n a b c) (h2 : StrictlyBetween n b a d) :
    StrictlyBetween n c d b ∧ StrictlyBetween n d c a := by
  unfold StrictlyBetween at h1 h2 ⊢
  omega

lemma strictlyBetween_trans_right {n : ℕ} {u v w z : Fin n}
    (h1 : StrictlyBetween n u v w) (h2 : StrictlyBetween n w v z) :
    StrictlyBetween n u v z ∧ StrictlyBetween n u z w := by
  unfold StrictlyBetween at h1 h2 ⊢
  omega

lemma strictlyBetween_trans_left {n : ℕ} {u v w z : Fin n}
    (h1 : StrictlyBetween n u v w) (h2 : StrictlyBetween n u w z) :
    StrictlyBetween n u v z ∧ StrictlyBetween n z v w := by
  unfold StrictlyBetween at h1 h2 ⊢
  omega

lemma strictlyBetween_of_clockwiseDist_between {n : ℕ} {u v w z : Fin n}
    (hw : StrictlyBetween n u v w) (hz : StrictlyBetween n u v z)
    (hlt : clockwiseDist n u z < clockwiseDist n u w) :
    StrictlyBetween n u w z ∧ StrictlyBetween n z v w := by
  have hz' := (strictlyBetween_iff_clockwiseDist u v z).mp hz
  have h1 : StrictlyBetween n u w z :=
    (strictlyBetween_iff_clockwiseDist u w z).mpr ⟨hz'.1, hlt⟩
  exact ⟨h1, (strictlyBetween_trans_left hw h1).2⟩

/-! ## Section 2: Boundary Adjacency and Separation Fact `(S)` -/

lemma isBoundaryAdj_symm {n : ℕ} {u v : Fin n} (h : IsBoundaryAdj n u v) :
    IsBoundaryAdj n v u := by
  unfold IsBoundaryAdj at h ⊢; tauto

lemma isBoundaryAdj_irrefl {n : ℕ} (hn : 2 ≤ n) (u : Fin n) : ¬ IsBoundaryAdj n u u := by
  unfold IsBoundaryAdj; omega

lemma dissectionAdj_symm {n : ℕ} {D : Finset (Sym2 (Fin n))} {u v : Fin n}
    (h : DissectionAdj n D u v) : DissectionAdj n D v u := by
  rcases h with hb | hd
  · exact Or.inl (isBoundaryAdj_symm hb)
  · exact Or.inr (by rwa [Sym2.eq_swap])

lemma dissectionAdj_ne {n : ℕ} (hn : 2 ≤ n) {D : Finset (Sym2 (Fin n))}
    (hD : IsDissection n D) {u v : Fin n} (h : DissectionAdj n D u v) : u ≠ v := by
  rcases h with hb | hd
  · rintro rfl; exact isBoundaryAdj_irrefl hn u hb
  · rcases hD.1 _ hd with ⟨a, b, heq, hne, _⟩
    rintro rfl
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

lemma not_strictlyBetween_of_boundaryAdj {n : ℕ} {x y a b : Fin n}
    (hb : IsBoundaryAdj n x y)
    (ha : StrictlyBetween n x y a) (hb' : StrictlyBetween n y x b) : False := by
  unfold IsBoundaryAdj at hb
  unfold StrictlyBetween at ha hb'
  omega

lemma no_boundaryAdj_across {n : ℕ} {x y a b : Fin n}
    (ha : StrictlyBetween n x y a) (hb : StrictlyBetween n y x b) :
    ¬ IsBoundaryAdj n a b := by
  unfold StrictlyBetween at ha hb
  unfold IsBoundaryAdj
  omega

lemma no_edge_across_adj {n : ℕ} {D : Finset (Sym2 (Fin n))}
    (hD : IsDissection n D) {x y a b : Fin n}
    (hxy : DissectionAdj n D x y)
    (ha : StrictlyBetween n x y a) (hb : StrictlyBetween n y x b) :
    ¬ DissectionAdj n D a b := by
  intro hab
  rcases hab with hbab | hdab
  · exact no_boundaryAdj_across ha hb hbab
  · rcases hxy with hbxy | hdxy
    · exact not_strictlyBetween_of_boundaryAdj hbxy ha hb
    · exact hD.2 s(x, y) hdxy s(a, b) hdab ⟨x, y, a, b, rfl, rfl, Or.inl ⟨ha, hb⟩⟩

/-- Clockwise boundary neighbor `u + 1 (mod n)` of `u : Fin n`. -/
def cwNext {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin n :=
  if h : u.val + 1 < n then ⟨u.val + 1, h⟩ else ⟨0, by omega⟩

/-- Counterclockwise boundary neighbor `u - 1 (mod n)` of `u : Fin n`. -/
def ccwNext {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin n :=
  if h : 0 < u.val then ⟨u.val - 1, by omega⟩ else ⟨n - 1, by omega⟩

lemma isBoundaryAdj_cwNext {n : ℕ} (hn : 1 ≤ n) (u : Fin n) :
    IsBoundaryAdj n u (cwNext hn u) := by
  unfold IsBoundaryAdj cwNext
  split_ifs <;> dsimp only <;> omega

lemma isBoundaryAdj_ccwNext {n : ℕ} (hn : 1 ≤ n) (u : Fin n) :
    IsBoundaryAdj n u (ccwNext hn u) := by
  unfold IsBoundaryAdj ccwNext
  split_ifs <;> dsimp only <;> omega

lemma cwNext_strictlyBetween {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (huv : u ≠ v) (hnb : ¬ IsBoundaryAdj n u v) :
    StrictlyBetween n u v (cwNext (by omega) u) := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  unfold IsBoundaryAdj at hnb
  unfold StrictlyBetween cwNext
  split_ifs <;> dsimp only <;> omega

lemma ccwNext_strictlyBetween {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (huv : u ≠ v) (hnb : ¬ IsBoundaryAdj n u v) :
    StrictlyBetween n v u (ccwNext (by omega) u) := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  unfold IsBoundaryAdj at hnb
  unfold StrictlyBetween ccwNext
  split_ifs <;> dsimp only <;> omega

/-! ## Section 3: Walk Operations and Shortest Distance -/

lemma walk_refl {n : ℕ} (D : Finset (Sym2 (Fin n))) (u : Fin n) :
    IsWalk n D 0 u u (fun _ => u) :=
  ⟨rfl, rfl, fun i => Fin.elim0 i⟩

lemma walk_single {n : ℕ} {D : Finset (Sym2 (Fin n))} {u v : Fin n}
    (h : DissectionAdj n D u v) :
    IsWalk n D 1 u v (fun i => if i = 0 then u else v) := by
  refine ⟨by simp, by simp [Fin.last], fun i => ?_⟩
  fin_cases i
  simpa using h

lemma walk_cons {n : ℕ} {D : Finset (Sym2 (Fin n))} {k : ℕ} {u w v : Fin n}
    (huw : DissectionAdj n D u w) {q : Fin (k + 1) → Fin n}
    (hq : IsWalk n D k w v q) :
    IsWalk n D (k + 1) u v (Fin.cons u q) := by
  refine ⟨by simp, ?_, fun i => ?_⟩
  · have hlast : Fin.last (k + 1) = (Fin.last k).succ := rfl
    rw [hlast, Fin.cons_succ]
    exact hq.2.1
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hq.1] using huw
    · simpa using hq.2.2 j

lemma walk_tail {n : ℕ} {D : Finset (Sym2 (Fin n))} {k : ℕ} {u v : Fin n}
    {p : Fin (k + 2) → Fin n} (hp : IsWalk n D (k + 1) u v p) :
    DissectionAdj n D u (p 1) ∧ IsWalk n D k (p 1) v (fun i => p i.succ) := by
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have h0 := hp.2.2 0
    simpa [hp.1] using h0
  · rfl
  · exact hp.2.1
  · exact hp.2.2 i.succ

lemma walk_symm {n : ℕ} {D : Finset (Sym2 (Fin n))} {k : ℕ} {u v : Fin n}
    {p : Fin (k + 1) → Fin n} (hp : IsWalk n D k u v p) :
    IsWalk n D k v u (fun i => p i.rev) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · simpa using hp.2.1
  · simpa using hp.1
  · have hstep := hp.2.2 i.rev
    have h1 : (i.castSucc : Fin (k + 1)).rev = i.rev.succ := by
      apply Fin.ext; simp [Fin.rev]; omega
    have h2 : (i.succ : Fin (k + 1)).rev = i.rev.castSucc := by
      apply Fin.ext; simp [Fin.rev]
    have h1' : p (i.castSucc : Fin (k + 1)).rev = p i.rev.succ := congrArg p h1
    have h2' : p (i.succ : Fin (k + 1)).rev = p i.rev.castSucc := congrArg p h2
    dsimp only
    rw [h1', h2']
    exact dissectionAdj_symm hstep

lemma walk_prefix {n : ℕ} {D : Finset (Sym2 (Fin n))} {k : ℕ} {u v : Fin n}
    {p : Fin (k + 1) → Fin n} (hp : IsWalk n D k u v p) (j : Fin (k + 1)) :
    IsWalk n D j.val u (p j) (fun i => p ⟨i.val, by omega⟩) := by
  refine ⟨hp.1, by simp [Fin.last], fun i => ?_⟩
  have h := hp.2.2 ⟨i.val, by omega⟩
  simpa using h

lemma walk_suffix {n : ℕ} {D : Finset (Sym2 (Fin n))} {k : ℕ} {u v : Fin n}
    {p : Fin (k + 1) → Fin n} (hp : IsWalk n D k u v p) (j : Fin (k + 1)) :
    IsWalk n D (k - j.val) (p j) v (fun i => p ⟨j.val + i.val, by omega⟩) := by
  refine ⟨by simp, ?_, fun i => ?_⟩
  · have hlast : (⟨j.val + (Fin.last (k - j.val)).val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      apply Fin.ext; simp [Fin.last]; omega
    dsimp only
    rw [hlast]
    exact hp.2.1
  · have h := hp.2.2 ⟨j.val + i.val, by omega⟩
    have h1 : p (⟨j.val + i.val, by omega⟩ : Fin k).castSucc =
        p ⟨j.val + i.castSucc.val, by omega⟩ := rfl
    have h2 : p (⟨j.val + i.val, by omega⟩ : Fin k).succ =
        p ⟨j.val + i.succ.val, by omega⟩ := rfl
    dsimp only
    rw [← h1, ← h2]
    exact h

/-- Separation Fact `(S)` for walks: every walk connecting opposite open arcs of an edge
    `x y` in `G(D)` passes through `x` or `y` at some strictly interior index. -/
lemma walk_hits_separator {n : ℕ} {D : Finset (Sym2 (Fin n))}
    (hD : IsDissection n D) {x y a b : Fin n}
    (hxy : DissectionAdj n D x y)
    (ha : StrictlyBetween n x y a) (hb : StrictlyBetween n y x b)
    {k : ℕ} {p : Fin (k + 1) → Fin n} (hp : IsWalk n D k a b p) :
    ∃ i : Fin (k + 1), 0 < i.val ∧ i.val < k ∧ (p i = x ∨ p i = y) := by
  induction k generalizing a with
  | zero =>
    have hab : a = b := hp.1.symm.trans hp.2.1
    subst hab
    exact False.elim (strictlyBetween_asymm ha hb)
  | succ k ih =>
    have ⟨hadj, htail⟩ := walk_tail hp
    have hxy_ne : x ≠ y := by
      intro heq; subst heq; unfold StrictlyBetween at ha; omega
    by_cases h1 : p 1 = x ∨ p 1 = y
    · have hkpos : 0 < k := by
        by_contra hge
        have hk0 : k = 0 := by omega
        subst hk0
        have h1b : p 1 = b := hp.2.1
        rw [h1b] at h1
        rcases h1 with hbx | hby
        · subst hbx; exact strictlyBetween_irrefl_right _ _ hb
        · subst hby; exact strictlyBetween_irrefl_left _ _ hb
      have h1eq : (⟨1, by omega⟩ : Fin (k + 1 + 1)) = 1 := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1 + 1)]
      refine ⟨⟨1, by omega⟩, by simp, by simp; omega, ?_⟩
      rwa [h1eq]
    · push Not at h1
      have htri := strictlyBetween_trichotomy hxy_ne h1.1 h1.2
      rcases htri with hside | hopp
      · rcases ih hside htail with ⟨j, hj0, hjk, hhit⟩
        exact ⟨j.succ, by simp, by simp; omega, hhit⟩
      · exact False.elim (no_edge_across_adj hD hxy ha hopp hadj)

lemma cw_boundary_walk {n : ℕ} (hn : 1 ≤ n) (D : Finset (Sym2 (Fin n)))
    (u : Fin n) (k : ℕ) :
    ∃ p : Fin (k + 1) → Fin n, IsWalk n D k u ⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩ p := by
  refine ⟨fun i => ⟨(u.val + i.val) % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_, fun i => ?_⟩
  · apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
  · apply Fin.ext; simp [Fin.last]
  · left
    unfold IsBoundaryAdj
    left
    dsimp only
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hsucc : (u.val + (i.val + 1)) % n = ((u.val + i.val) % n + 1) % n := by
      simp [← Nat.add_assoc, Nat.add_mod]
    rw [hsucc]
    by_cases hlt : (u.val + i.val) % n + 1 < n
    · left; exact (Nat.mod_eq_of_lt hlt).symm
    · right
      have heq : (u.val + i.val) % n + 1 = n := by
        have := Nat.mod_lt (u.val + i.val) (by omega : 0 < n); omega
      exact ⟨heq, by rw [heq, Nat.mod_self]⟩

lemma boundary_walk_exists {n : ℕ} (hn : 1 ≤ n) (D : Finset (Sym2 (Fin n))) (u v : Fin n) :
    ∃ k : ℕ, 2 * k ≤ n ∧ ∃ p : Fin (k + 1) → Fin n, IsWalk n D k u v p := by
  by_cases huv : u = v
  · subst huv; exact ⟨0, by omega, fun _ => u, walk_refl D u⟩
  · have hsum := clockwiseDist_add_symm huv
    by_cases hle : clockwiseDist n u v ≤ clockwiseDist n v u
    · refine ⟨clockwiseDist n u v, by omega, ?_⟩
      rcases cw_boundary_walk hn D u (clockwiseDist n u v) with ⟨p, hp⟩
      have hval : (u.val + clockwiseDist n u v) % n = v.val := by
        unfold clockwiseDist
        split_ifs with h
        · have : u.val + (v.val - u.val) = v.val := by omega
          rw [this, Nat.mod_eq_of_lt v.isLt]
        · have : u.val + (v.val + n - u.val) = v.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      have heq : (⟨(u.val + clockwiseDist n u v) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v :=
        Fin.ext hval
      rw [heq] at hp
      exact ⟨p, hp⟩
    · refine ⟨clockwiseDist n v u, by omega, ?_⟩
      rcases cw_boundary_walk hn D v (clockwiseDist n v u) with ⟨p, hp⟩
      have hval : (v.val + clockwiseDist n v u) % n = u.val := by
        unfold clockwiseDist
        split_ifs with h
        · have : v.val + (u.val - v.val) = u.val := by omega
          rw [this, Nat.mod_eq_of_lt u.isLt]
        · have : v.val + (u.val + n - v.val) = u.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      have heq : (⟨(v.val + clockwiseDist n v u) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u :=
        Fin.ext hval
      rw [heq] at hp
      exact ⟨fun i => p i.rev, walk_symm hp⟩

lemma isShortestDist_unique {n : ℕ} {D : Finset (Sym2 (Fin n))} {u v : Fin n} {k k' : ℕ}
    (hk : IsShortestDist n D u v k) (hk' : IsShortestDist n D u v k') : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hk'.2 k hlt hk.1
  · exact hk.2 k' hgt hk'.1

lemma isShortestDist_symm {n : ℕ} {D : Finset (Sym2 (Fin n))} {u v : Fin n} {k : ℕ}
    (hk : IsShortestDist n D u v k) : IsShortestDist n D v u k := by
  refine ⟨?_, ?_⟩
  · rcases hk.1 with ⟨p, hp⟩; exact ⟨_, walk_symm hp⟩
  · intro j hj ⟨p, hp⟩; exact hk.2 j hj ⟨_, walk_symm hp⟩

lemma isShortestDist_le_of_walk {n : ℕ} {D : Finset (Sym2 (Fin n))} {u v : Fin n} {k j : ℕ}
    (hk : IsShortestDist n D u v k) (hwalk : ∃ p, IsWalk n D j u v p) : k ≤ j := by
  by_contra hgt
  exact hk.2 j (by omega) hwalk

theorem shortest_dist_exists_unique (n : ℕ) (hn : 3 ≤ n)
    (D : Finset (Sym2 (Fin n))) (hD : IsDissection n D) (u v : Fin n) :
    ∃ k : ℕ, IsShortestDist n D u v k ∧ 2 * k ≤ n ∧
      ∀ k' : ℕ, IsShortestDist n D u v k' → k' = k := by
  have _ := hD
  classical
  have hex : ∃ k : ℕ, ∃ p : Fin (k + 1) → Fin n, IsWalk n D k u v p := by
    rcases boundary_walk_exists (by omega) D u v with ⟨k, _, hp⟩
    exact ⟨k, hp⟩
  let k := Nat.find hex
  have hk : IsShortestDist n D u v k :=
    ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  rcases boundary_walk_exists (by omega) D u v with ⟨kb, hkb, hpb⟩
  have hle : k ≤ kb := isShortestDist_le_of_walk hk hpb
  exact ⟨k, hk, by omega, fun k' hk' => isShortestDist_unique hk' hk⟩

lemma isShortestDist_zero_iff {n : ℕ} {D : Finset (Sym2 (Fin n))} {u v : Fin n} :
    IsShortestDist n D u v 0 ↔ u = v := by
  constructor
  · rintro ⟨⟨p, hp⟩, _⟩
    exact hp.1.symm.trans hp.2.1
  · rintro rfl
    exact ⟨⟨fun _ => u, walk_refl D u⟩, fun j hj => by omega⟩

lemma isShortestDist_one_of_adj {n : ℕ} (hn : 2 ≤ n) {D : Finset (Sym2 (Fin n))}
    (hD : IsDissection n D) {u v : Fin n} (hadj : DissectionAdj n D u v) :
    IsShortestDist n D u v 1 := by
  refine ⟨⟨_, walk_single hadj⟩, fun j hj ⟨p, hp⟩ => ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact dissectionAdj_ne hn hD hadj (hp.1.symm.trans hp.2.1)

lemma isShortestDist_ge_two_iff {n : ℕ} {D : Finset (Sym2 (Fin n))}
    {u v : Fin n} {k : ℕ}
    (hk : IsShortestDist n D u v k) (hk2 : 2 ≤ k) :
    u ≠ v ∧ ¬ DissectionAdj n D u v := by
  constructor
  · rintro rfl
    exact hk.2 0 (by omega) ⟨fun _ => u, walk_refl D u⟩
  · intro hadj
    exact hk.2 1 (by omega) ⟨_, walk_single hadj⟩

/-! ## Section 4: `walkCount` Base Cases and First-Step Recursion -/

lemma walkCount_zero {n : ℕ} (D : Finset (Sym2 (Fin n))) (u : Fin n) :
    walkCount n D 0 u u = 1 := by
  unfold walkCount
  have hsub : Subsingleton {p : Fin 1 → Fin n // IsWalk n D 0 u u p} := by
    refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩
    apply Subtype.ext; funext i; fin_cases i
    exact hp.1.trans hq.1.symm
  have hinh : Nonempty {p : Fin 1 → Fin n // IsWalk n D 0 u u p} :=
    ⟨⟨fun _ => u, walk_refl D u⟩⟩
  exact Nat.card_unique

lemma walkCount_one_of_adj {n : ℕ} (D : Finset (Sym2 (Fin n))) {u v : Fin n}
    (hadj : DissectionAdj n D u v) :
    walkCount n D 1 u v = 1 := by
  unfold walkCount
  have hsub : Subsingleton {p : Fin 2 → Fin n // IsWalk n D 1 u v p} := by
    refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩
    apply Subtype.ext; funext i; fin_cases i
    · exact hp.1.trans hq.1.symm
    · exact hp.2.1.trans hq.2.1.symm
  have hinh : Nonempty {p : Fin 2 → Fin n // IsWalk n D 1 u v p} :=
    ⟨⟨_, walk_single hadj⟩⟩
  exact Nat.card_unique

lemma walkCount_symm {n : ℕ} (D : Finset (Sym2 (Fin n))) (k : ℕ) (u v : Fin n) :
    walkCount n D k u v = walkCount n D k v u := by
  unfold walkCount
  refine Nat.card_congr ?_
  exact {
    toFun := fun ⟨p, hp⟩ => ⟨fun i => p i.rev, walk_symm hp⟩
    invFun := fun ⟨p, hp⟩ => ⟨fun i => p i.rev, walk_symm hp⟩
    left_inv := fun ⟨p, _⟩ => by apply Subtype.ext; funext i; simp
    right_inv := fun ⟨p, _⟩ => by apply Subtype.ext; funext i; simp
  }

/-- First-step shortest-path neighbors `N⁺(u) = {x : adj u x ∧ d(x, v) = k}` for `d(u, v) = k + 1`. -/
noncomputable def nextNeighbors (n : ℕ) (D : Finset (Sym2 (Fin n))) (k : ℕ) (u v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => DissectionAdj n D u x ∧ IsShortestDist n D x v k

lemma mem_nextNeighbors_iff {n : ℕ} {D : Finset (Sym2 (Fin n))} {k : ℕ} {u v x : Fin n} :
    x ∈ nextNeighbors n D k u v ↔ DissectionAdj n D u x ∧ IsShortestDist n D x v k := by
  classical
  simp [nextNeighbors]

lemma walkCount_succ_eq_sum {n : ℕ} (D : Finset (Sym2 (Fin n))) {k : ℕ} {u v : Fin n}
    (hk : IsShortestDist n D u v (k + 1)) :
    walkCount n D (k + 1) u v = ∑ x ∈ nextNeighbors n D k u v, walkCount n D k x v := by
  classical
  let S := nextNeighbors n D k u v
  let e : {p : Fin (k + 2) → Fin n // IsWalk n D (k + 1) u v p} ≃
      Σ x : S, {q : Fin (k + 1) → Fin n // IsWalk n D k x.1 v q} := {
    toFun := fun ⟨p, hp⟩ =>
      let ⟨hadj, htail⟩ := walk_tail hp
      have hshort : IsShortestDist n D (p 1) v k := by
        refine ⟨⟨_, htail⟩, fun j hj ⟨q, hq⟩ => ?_⟩
        exact hk.2 (j + 1) (by omega) ⟨Fin.cons u q, walk_cons hadj hq⟩
      ⟨⟨p 1, mem_nextNeighbors_iff.mpr ⟨hadj, hshort⟩⟩, ⟨fun i => p i.succ, htail⟩⟩
    invFun := fun ⟨⟨x, hx⟩, ⟨q, hq⟩⟩ =>
      ⟨Fin.cons u q, walk_cons (mem_nextNeighbors_iff.mp hx).1 hq⟩
    left_inv := fun ⟨p, hp⟩ => by
      apply Subtype.ext; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hp.1.symm
      · rfl
    right_inv := fun ⟨⟨x, hx⟩, ⟨q, hq⟩⟩ => by
      have hq0 : q 0 = x := hq.1
      cases hq0
      rfl
  }
  unfold walkCount
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hconv : ∀ x : S, Fintype.card {q : Fin (k + 1) → Fin n // IsWalk n D k x.1 v q} =
      Nat.card {q : Fin (k + 1) → Fin n // IsWalk n D k x.1 v q} := fun _ =>
    (Nat.card_eq_fintype_card).symm
  simp_rw [hconv]
  rw [Finset.sum_coe_sort S (fun x => Nat.card {q : Fin (k + 1) → Fin n // IsWalk n D k x v q})]

/-! ## Section 5: Claim A and Lemma 1 (`σ_D(u, v) ≤ F_{k+1}`) -/

/-- Claim A: For `d(u, v) = k + 1 ≥ 2`, on each open boundary arc of `C \ {u, v}`, at most
    the neighbor of `u` nearest to `v` along that arc can lie in `N⁺(u)`. -/
private lemma claimA_arc_unique {n : ℕ} (hn : 3 ≤ n) {D : Finset (Sym2 (Fin n))}
    (hD : IsDissection n D) {u v : Fin n} {k : ℕ}
    (hk : IsShortestDist n D u v (k + 1)) (hk2 : 1 ≤ k) :
    ∃ x₁ x₂ : Fin n,
      DissectionAdj n D u x₁ ∧ StrictlyBetween n u v x₁ ∧
      DissectionAdj n D u x₂ ∧ StrictlyBetween n v u x₂ ∧
      (∀ z : Fin n, DissectionAdj n D u z → StrictlyBetween n u v z →
        z = x₁ ∨ StrictlyBetween n u x₁ z) ∧
      (∀ z : Fin n, DissectionAdj n D u z → StrictlyBetween n v u z →
        z = x₂ ∨ StrictlyBetween n x₂ u z) ∧
      (∀ x ∈ nextNeighbors n D k u v, x = x₁ ∨ x = x₂) := by
  classical
  have ⟨huv, hnb⟩ := isShortestDist_ge_two_iff hk (by omega)
  have hnb_bd : ¬ IsBoundaryAdj n u v := fun h => hnb (Or.inl h)
  let A₁ := Finset.univ.filter fun z => DissectionAdj n D u z ∧ StrictlyBetween n u v z
  let A₂ := Finset.univ.filter fun z => DissectionAdj n D u z ∧ StrictlyBetween n v u z
  have hA₁_ne : A₁.Nonempty :=
    ⟨cwNext (by omega) u, by
      simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl (isBoundaryAdj_cwNext (by omega) u), cwNext_strictlyBetween hn huv hnb_bd⟩⟩
  have hA₂_ne : A₂.Nonempty :=
    ⟨ccwNext (by omega) u, by
      simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl (isBoundaryAdj_ccwNext (by omega) u), ccwNext_strictlyBetween hn huv hnb_bd⟩⟩
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := Finset.exists_max_image A₁ (clockwiseDist n u) hA₁_ne
  obtain ⟨x₂, hx₂_mem, hx₂_max⟩ := Finset.exists_max_image A₂ (fun z => clockwiseDist n z u) hA₂_ne
  simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁_mem
  simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂_mem
  have hA₁_ord : ∀ z : Fin n, DissectionAdj n D u z → StrictlyBetween n u v z →
      z = x₁ ∨ StrictlyBetween n u x₁ z := by
    intro z hzu hzb
    by_cases hzx : z = x₁
    · exact Or.inl hzx
    · right
      have hle : clockwiseDist n u z ≤ clockwiseDist n u x₁ :=
        hx₁_max z (by simp [A₁, hzu, hzb])
      have hne_d : clockwiseDist n u z ≠ clockwiseDist n u x₁ := by
        intro heq
        unfold clockwiseDist at heq
        apply hzx; apply Fin.ext
        split_ifs at heq <;> omega
      exact (strictlyBetween_of_clockwiseDist_between hx₁_mem.2 hzb (by omega)).1
  have hA₂_ord : ∀ z : Fin n, DissectionAdj n D u z → StrictlyBetween n v u z →
      z = x₂ ∨ StrictlyBetween n x₂ u z := by
    intro z hzu hzb
    by_cases hzx : z = x₂
    · exact Or.inl hzx
    · right
      have hle : clockwiseDist n z u ≤ clockwiseDist n x₂ u :=
        hx₂_max z (by simp [A₂, hzu, hzb])
      have hne_d : clockwiseDist n z u ≠ clockwiseDist n x₂ u := by
        intro heq
        unfold clockwiseDist at heq
        apply hzx; apply Fin.ext
        split_ifs at heq <;> omega
      have hlt : clockwiseDist n z u < clockwiseDist n x₂ u := by omega
      have hx2b := hx₂_mem.2
      unfold StrictlyBetween at hzb hx2b ⊢
      unfold clockwiseDist at hlt
      split_ifs at hlt <;> omega
  refine ⟨x₁, x₂, hx₁_mem.1, hx₁_mem.2, hx₂_mem.1, hx₂_mem.2, hA₁_ord, hA₂_ord, ?_⟩
  intro x hx_mem
  have ⟨hux, hx_dist⟩ := mem_nextNeighbors_iff.mp hx_mem
  have hxu : x ≠ u := (dissectionAdj_ne (by omega) hD hux).symm
  have hxv : x ≠ v := by
    rintro rfl; exact hnb hux
  rcases strictlyBetween_trichotomy huv hxu hxv with h1 | h2
  · rcases hA₁_ord x hux h1 with rfl | hsep
    · exact Or.inl rfl
    · exfalso
      have hv_side : StrictlyBetween n x₁ u v := by
        have := hx₁_mem.2; unfold StrictlyBetween at this ⊢; omega
      rcases hx_dist.1 with ⟨p, hp⟩
      rcases walk_hits_separator hD hx₁_mem.1 hsep hv_side hp with ⟨i, hi0, hik, hhit⟩
      have hsuf := walk_suffix hp i
      rcases hhit with hpx | hpx
      · rw [hpx] at hsuf
        exact hk.2 (k - i.val) (by omega) ⟨_, hsuf⟩
      · rw [hpx] at hsuf
        exact hk.2 (k - i.val + 1) (by omega) ⟨Fin.cons u _, walk_cons hx₁_mem.1 hsuf⟩
  · rcases hA₂_ord x hux h2 with rfl | hsep
    · exact Or.inr rfl
    · exfalso
      have hv_side : StrictlyBetween n u x₂ v := by
        have := hx₂_mem.2; unfold StrictlyBetween at this ⊢; omega
      rcases hx_dist.1 with ⟨p, hp⟩
      rcases walk_hits_separator hD (dissectionAdj_symm hx₂_mem.1) hsep hv_side hp with ⟨i, hi0, hik, hhit⟩
      have hsuf := walk_suffix hp i
      rcases hhit with hpx | hpx
      · rw [hpx] at hsuf
        exact hk.2 (k - i.val + 1) (by omega) ⟨Fin.cons u _, walk_cons hx₂_mem.1 hsuf⟩
      · rw [hpx] at hsuf
        exact hk.2 (k - i.val) (by omega) ⟨_, hsuf⟩

theorem shortest_paths_le_fib (n : ℕ) (hn : 3 ≤ n)
    (D : Finset (Sym2 (Fin n))) (hD : IsDissection n D)
    (u v : Fin n) (k : ℕ) (hk : IsShortestDist n D u v k) :
    walkCount n D k u v ≤ Nat.fib (k + 1) := by
  classical
  induction k using Nat.strongRecOn generalizing u v with
  | ind k ih =>
    match k with
    | 0 =>
      have huv := isShortestDist_zero_iff.mp hk
      subst huv
      rw [walkCount_zero]
      decide
    | 1 =>
      rcases hk.1 with ⟨p, hp⟩
      have hadj : DissectionAdj n D u v := by
        have h0 := hp.2.2 0
        have hc : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
        have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
        rw [hc, hs, hp.1, hp.2.1] at h0
        exact h0
      rw [walkCount_one_of_adj D hadj]
      decide
    | 2 =>
      obtain ⟨x₁, x₂, hux1, hb1, hux2, hb2, _, _, hsub⟩ :=
        claimA_arc_unique hn hD hk (by omega)
      rw [walkCount_succ_eq_sum D hk]
      set S := nextNeighbors n D 1 u v
      have hsub_fin : S ⊆ ({x₁, x₂} : Finset (Fin n)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsub x hx
      have hx12_ne : x₁ ≠ x₂ := by
        rintro rfl; exact strictlyBetween_asymm hb1 hb2
      have hstep : ∀ x ∈ S, walkCount n D 1 x v ≤ 1 := by
        intro x hx
        have hxd := (mem_nextNeighbors_iff.mp hx).2
        simpa using ih 1 (by omega) x v hxd
      have hcard : S.card ≤ 2 := by
        calc S.card ≤ ({x₁, x₂} : Finset (Fin n)).card := Finset.card_le_card hsub_fin
          _ = 2 := Finset.card_pair hx12_ne
      calc ∑ x ∈ S, walkCount n D 1 x v
          ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum hstep
        _ = S.card := by simp
        _ ≤ 2 := hcard
        _ = Nat.fib 3 := by decide
    | k'' + 3 =>
      obtain ⟨x₁, x₂, hux1, hb1, hux2, hb2, _, _, hsub⟩ :=
        claimA_arc_unique hn hD hk (by omega)
      rw [walkCount_succ_eq_sum D hk]
      set S := nextNeighbors n D (k'' + 2) u v
      have hsub_fin : S ⊆ ({x₁, x₂} : Finset (Fin n)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsub x hx
      have hx12_ne : x₁ ≠ x₂ := by
        rintro rfl; exact strictlyBetween_asymm hb1 hb2
      have hfib_rec : Nat.fib (k'' + 3 + 1) = Nat.fib (k'' + 2) + Nat.fib (k'' + 3) := Nat.fib_add_two
      by_cases hboth : x₁ ∈ S ∧ x₂ ∈ S
      · have hx1_dist : IsShortestDist n D x₁ v (k'' + 2) := (mem_nextNeighbors_iff.mp hboth.1).2
        have hx2_dist : IsShortestDist n D x₂ v (k'' + 2) := (mem_nextNeighbors_iff.mp hboth.2).2
        have hS_eq : S = {x₁, x₂} :=
          Finset.Subset.antisymm hsub_fin (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hboth.1
            · exact hboth.2)
        rw [hS_eq, Finset.sum_pair hx12_ne]
        obtain ⟨y₁, z, hx1y1, hy1b, hx1z, hzb, _, _, hsub_x1⟩ :=
          claimA_arc_unique hn hD hx1_dist (by omega)
        by_cases hz_mem : z ∈ nextNeighbors n D (k'' + 1) x₁ v
        · -- Case 2: z ∈ N⁺(x₁), so d(z, v) = k'' + 1
          have hz_dist : IsShortestDist n D z v (k'' + 1) := (mem_nextNeighbors_iff.mp hz_mem).2
          have hz_ne_u : z ≠ u := by
            rintro rfl
            have := isShortestDist_unique hz_dist hk
            omega
          have hz_not_ux1 : ¬ StrictlyBetween n u x₁ z := by
            intro hzu
            have hv_side : StrictlyBetween n x₁ u v := by
              unfold StrictlyBetween at hb1 ⊢; omega
            rcases hz_dist.1 with ⟨p, hp⟩
            rcases walk_hits_separator hD hux1 hzu hv_side hp with ⟨i, hi0, hik, hhit⟩
            have hsuf := walk_suffix hp i
            rcases hhit with hpx | hpx
            · rw [hpx] at hsuf
              exact hk.2 (k'' + 1 - i.val) (by omega) ⟨_, hsuf⟩
            · rw [hpx] at hsuf
              exact hx1_dist.2 (k'' + 1 - i.val) (by omega) ⟨_, hsuf⟩
          have hz_in_C2 : StrictlyBetween n v u z := by
            have hzu_ne : z ≠ u := hz_ne_u
            have hzv_ne : z ≠ v := (strictlyBetween_ne hzb).1
            have huv_ne : u ≠ v := (isShortestDist_ge_two_iff hk (by omega)).1
            rcases strictlyBetween_trichotomy huv_ne hzu_ne hzv_ne with h1 | h2
            · exfalso
              have : StrictlyBetween n u x₁ z := by
                unfold StrictlyBetween at hb1 hzb h1 ⊢; omega
              exact hz_not_ux1 this
            · exact h2
          have hu_side : StrictlyBetween n z x₁ u := by
            unfold StrictlyBetween at hb1 hz_in_C2 ⊢; omega
          have hv_side : StrictlyBetween n x₁ z v := by
            unfold StrictlyBetween at hb1 hz_in_C2 ⊢; omega
          have hx2_ne_z : x₂ ≠ z := by
            rintro rfl
            have := isShortestDist_unique hx2_dist hz_dist
            omega
          have hx2_side : StrictlyBetween n z x₁ x₂ := by
            have hx1z_ne : x₁ ≠ z := dissectionAdj_ne (by omega) hD hx1z
            rcases strictlyBetween_trichotomy hx1z_ne hx12_ne.symm hx2_ne_z with hbad | hgood
            · exfalso
              exact no_edge_across_adj hD (dissectionAdj_symm hx1z) hu_side hbad hux2
            · exact hgood
          have hNx2_sub : nextNeighbors n D (k'' + 1) x₂ v ⊆ {z} := by
            intro w hw
            simp only [Finset.mem_singleton]
            have ⟨hx2w, hw_dist⟩ := mem_nextNeighbors_iff.mp hw
            by_contra hwz
            have hwx1 : w ≠ x₁ := by
              rintro rfl
              have := isShortestDist_unique hw_dist hx1_dist
              omega
            have hx1z_ne : x₁ ≠ z := dissectionAdj_ne (by omega) hD hx1z
            have hw_side : StrictlyBetween n z x₁ w := by
              rcases strictlyBetween_trichotomy hx1z_ne hwx1 hwz with hbad | hgood
              · exfalso
                exact no_edge_across_adj hD (dissectionAdj_symm hx1z) hx2_side hbad hx2w
              · exact hgood
            rcases hw_dist.1 with ⟨p, hp⟩
            rcases walk_hits_separator hD (dissectionAdj_symm hx1z) hw_side hv_side hp with
              ⟨i, hi0, hik, hhit⟩
            have hsuf := walk_suffix hp i
            rcases hhit with hpx | hpx
            · rw [hpx] at hsuf
              exact hz_dist.2 (k'' + 1 - i.val) (by omega) ⟨_, hsuf⟩
            · rw [hpx] at hsuf
              exact hx1_dist.2 (k'' + 1 - i.val) (by omega) ⟨_, hsuf⟩
          have hwx2_le : walkCount n D (k'' + 2) x₂ v ≤ Nat.fib (k'' + 2) := by
            rw [walkCount_succ_eq_sum D hx2_dist]
            calc ∑ w ∈ nextNeighbors n D (k'' + 1) x₂ v, walkCount n D (k'' + 1) w v
                ≤ ∑ w ∈ ({z} : Finset (Fin n)), walkCount n D (k'' + 1) w v :=
                  Finset.sum_le_sum_of_subset hNx2_sub
              _ = walkCount n D (k'' + 1) z v := by simp
              _ ≤ Nat.fib (k'' + 2) := ih (k'' + 1) (by omega) z v hz_dist
          have hwx1_le : walkCount n D (k'' + 2) x₁ v ≤ Nat.fib (k'' + 3) :=
            ih (k'' + 2) (by omega) x₁ v hx1_dist
          omega
        · -- Case 1: z ∉ N⁺(x₁), so N⁺(x₁) ⊆ {y₁}
          have hNx1_sub : nextNeighbors n D (k'' + 1) x₁ v ⊆ {y₁} := by
            intro w hw
            simp only [Finset.mem_singleton]
            rcases hsub_x1 w hw with rfl | rfl
            · rfl
            · exact False.elim (hz_mem hw)
          have hwx1_le : walkCount n D (k'' + 2) x₁ v ≤ Nat.fib (k'' + 2) := by
            rw [walkCount_succ_eq_sum D hx1_dist]
            by_cases hy1_mem : y₁ ∈ nextNeighbors n D (k'' + 1) x₁ v
            · have hy1_dist : IsShortestDist n D y₁ v (k'' + 1) :=
                (mem_nextNeighbors_iff.mp hy1_mem).2
              calc ∑ w ∈ nextNeighbors n D (k'' + 1) x₁ v, walkCount n D (k'' + 1) w v
                  ≤ ∑ w ∈ ({y₁} : Finset (Fin n)), walkCount n D (k'' + 1) w v :=
                    Finset.sum_le_sum_of_subset hNx1_sub
                _ = walkCount n D (k'' + 1) y₁ v := by simp
                _ ≤ Nat.fib (k'' + 2) := ih (k'' + 1) (by omega) y₁ v hy1_dist
            · have hempty : nextNeighbors n D (k'' + 1) x₁ v = ∅ := by
                ext w; simp only [Finset.notMem_empty, iff_false]
                intro hw
                have hw' := hNx1_sub hw
                simp only [Finset.mem_singleton] at hw'
                subst hw'; exact hy1_mem hw
              rw [hempty]; simp
          have hwx2_le : walkCount n D (k'' + 2) x₂ v ≤ Nat.fib (k'' + 3) :=
            ih (k'' + 2) (by omega) x₂ v hx2_dist
          omega
      · -- At most one of x₁, x₂ is in S
        have hfib_mono : Nat.fib (k'' + 2 + 1) ≤ Nat.fib (k'' + 3 + 1) := Nat.fib_mono (by omega)
        by_cases hx1 : x₁ ∈ S
        · have hx2 : x₂ ∉ S := fun h => hboth ⟨hx1, h⟩
          have hS_eq : S = {x₁} := by
            ext x; simp only [Finset.mem_singleton]
            constructor
            · intro hx
              rcases hsub x hx with rfl | rfl
              · rfl
              · exact False.elim (hx2 hx)
            · rintro rfl; exact hx1
          rw [hS_eq, Finset.sum_singleton]
          have hx1_dist := (mem_nextNeighbors_iff.mp hx1).2
          have := ih (k'' + 2) (by omega) x₁ v hx1_dist
          omega
        · by_cases hx2 : x₂ ∈ S
          · have hS_eq : S = {x₂} := by
              ext x; simp only [Finset.mem_singleton]
              constructor
              · intro hx
                rcases hsub x hx with rfl | rfl
                · exact False.elim (hx1 hx)
                · rfl
              · rintro rfl; exact hx2
            rw [hS_eq, Finset.sum_singleton]
            have hx2_dist := (mem_nextNeighbors_iff.mp hx2).2
            have := ih (k'' + 2) (by omega) x₂ v hx2_dist
            omega
          · have hS_eq : S = ∅ := by
              ext x; simp only [Finset.notMem_empty, iff_false]
              intro hx
              rcases hsub x hx with rfl | rfl
              · exact hx1 hx
              · exact hx2 hx
            rw [hS_eq]; simp

end PolygonDissectionShortestPaths
