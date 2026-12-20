module

public import PolygonDissectionShortestPaths.Defs
public import PolygonDissectionShortestPaths.SeparationAndFibonacci
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace PolygonDissectionShortestPaths

/-!
# Ladders, Alternating Slants, Uniqueness, and Exact Counts (Lemmas 2–4 & Theorems (a),(b),(c))

Establishes:
1. Cyclic rotation symmetry `rotPerm` on `Fin n` preserving dissections, distances, and walk counts.
2. **Lemma 2** (`isShortestDist_zero_m_iff_ladder`): at canonical antipodal pair `(0, m)` of
   the `2m`-gon, `d_D(0, m) = m` iff every diagonal in `D` is a ladder edge `a_i b_j` with
   `1 ≤ i, j ≤ m - 1`, `|i - j| ≤ 1`.
3. **Lemma 3** (`extremal_zero_m_iff_altLadder`): a ladder attains `σ_D(0, m) = F_{m+1}` iff
   all `m - 2` slants are present and alternate directions (rungs free), giving `2^m` (`m ≥ 3`)
   or `2` (`m = 2`) dissections per antipodal pair (`count_extremal_for_antipodal_pair`).
4. **Theorem (a) even** (`max_shortest_paths_even`) and **Theorem (b)** (`extremal_pair_antipodal`).
5. **Lemma 4** (`extremal_pair_unique`): unique extremal pair for `m ≥ 4`.
6. **Theorem (c) main** (`count_extremal_dissections_ge_four`): exact count `m · 2^m` for `m ≥ 4`.
-/

/-! ## Section 1: Cyclic Rotation Automorphism -/

def rotFin {n : ℕ} (r : ℕ) (x : Fin n) : Fin n :=
  ⟨(x.val + r) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 x))⟩

def rotPerm {n : ℕ} (r : ℕ) : Equiv.Perm (Fin n) where
  toFun := rotFin r
  invFun := fun x =>
    if h : n = 0 then x
    else ⟨(x.val + (n - r % n)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
  left_inv := fun x => by
    have hn : n ≠ 0 := by intro h; subst h; exact Fin.elim0 x
    simp only [hn, ↓reduceDIte, rotFin]
    apply Fin.ext
    dsimp only
    have hlt := x.isLt
    have hr := Nat.mod_lt r (Nat.pos_of_ne_zero hn)
    have h1 : ((x.val + r) % n + (n - r % n)) % n = (x.val + r + (n - r % n)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + r + (n - r % n) = x.val + (r / n + 1) * n := by
      have hdiv := Nat.div_add_mod r n
      have hle : r % n ≤ n := le_of_lt hr
      have hmul : (r / n + 1) * n = n * (r / n) + n := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  right_inv := fun x => by
    have hn : n ≠ 0 := by intro h; subst h; exact Fin.elim0 x
    simp only [hn, ↓reduceDIte, rotFin]
    apply Fin.ext
    dsimp only
    have hlt := x.isLt
    have hr := Nat.mod_lt r (Nat.pos_of_ne_zero hn)
    have h1 : ((x.val + (n - r % n)) % n + r) % n = (x.val + (n - r % n) + r) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + (n - r % n) + r = x.val + (r / n + 1) * n := by
      have hdiv := Nat.div_add_mod r n
      have hle : r % n ≤ n := le_of_lt hr
      have hmul : (r / n + 1) * n = n * (r / n) + n := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma rotFin_one_step {n : ℕ} (x y : Fin n) (h : x.val + 1 = y.val ∨ (x.val + 1 = n ∧ y.val = 0))
    (r : ℕ) :
    (rotFin r x).val + 1 = (rotFin r y).val ∨ ((rotFin r x).val + 1 = n ∧ (rotFin r y).val = 0) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 x)
  dsimp [rotFin]
  have hy : (y.val + r) % n = ((x.val + r) % n + 1) % n := by
    rcases h with h1 | ⟨h1, h2⟩
    · have : y.val + r = (x.val + r) + 1 := by omega
      simp [this, Nat.add_mod]
    · have : y.val + r + n = (x.val + r) + 1 := by omega
      have hmod : (y.val + r) % n = ((y.val + r) + n) % n := (Nat.add_mod_right _ _).symm
      rw [hmod, this]
      simp [Nat.add_mod]
  rw [hy]
  by_cases hlt : (x.val + r) % n + 1 < n
  · left; exact (Nat.mod_eq_of_lt hlt).symm
  · right
    have heq : (x.val + r) % n + 1 = n := by
      have := Nat.mod_lt (x.val + r) hn; omega
    exact ⟨heq, by rw [heq, Nat.mod_self]⟩

lemma rotFin_isBoundaryAdj_iff {n : ℕ} (r : ℕ) (u v : Fin n) :
    IsBoundaryAdj n (rotPerm r u) (rotPerm r v) ↔ IsBoundaryAdj n u v := by
  constructor
  · intro h
    have hinv : IsBoundaryAdj n (rotFin (n - r % n) (rotPerm r u))
        (rotFin (n - r % n) (rotPerm r v)) := by
      rcases h with h1 | h2
      · exact Or.inl (rotFin_one_step _ _ h1 _)
      · exact Or.inr (rotFin_one_step _ _ h2 _)
    have hn : n ≠ 0 := by intro h0; subst h0; exact Fin.elim0 u
    have hu : rotFin (n - r % n) (rotPerm r u) = u := by
      have := (rotPerm r).left_inv u
      simpa [rotPerm, rotFin, hn] using this
    have hv : rotFin (n - r % n) (rotPerm r v) = v := by
      have := (rotPerm r).left_inv v
      simpa [rotPerm, rotFin, hn] using this
    rwa [hu, hv] at hinv
  · intro h
    rcases h with h1 | h2
    · exact Or.inl (rotFin_one_step _ _ h1 r)
    · exact Or.inr (rotFin_one_step _ _ h2 r)

lemma rotFin_clockwiseDist {n : ℕ} (r : ℕ) (u v : Fin n) :
    clockwiseDist n (rotPerm r u) (rotPerm r v) = clockwiseDist n u v := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 u)
  dsimp [rotPerm, rotFin, clockwiseDist]
  have hmod_eq : ∀ a b : ℕ, a < n → b < n →
      (if (a + r) % n ≤ (b + r) % n then (b + r) % n - (a + r) % n
       else (b + r) % n + n - (a + r) % n) =
      (if a ≤ b then b - a else b + n - a) := by
    intro a b ha hb
    have har : (a + r) % n = (a + r % n) % n := by simp [Nat.add_mod]
    have hbr : (b + r) % n = (b + r % n) % n := by simp [Nat.add_mod]
    rw [har, hbr]
    set s := r % n
    have hs : s < n := Nat.mod_lt r hn
    have hma : (a + s) % n = if a + s < n then a + s else a + s - n := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have h1 : a + s = (a + s - n) + n := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmb : (b + s) % n = if b + s < n then b + s else b + s - n := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have h1 : b + s = (b + s - n) + n := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hma, hmb]
    split_ifs <;> omega
  exact hmod_eq u.val v.val u.isLt v.isLt

lemma rotFin_strictlyBetween_iff {n : ℕ} (r : ℕ) (u v w : Fin n) :
    StrictlyBetween n (rotPerm r u) (rotPerm r v) (rotPerm r w) ↔ StrictlyBetween n u v w := by
  rw [strictlyBetween_iff_clockwiseDist, strictlyBetween_iff_clockwiseDist,
      rotFin_clockwiseDist, rotFin_clockwiseDist]

noncomputable def rotDissection {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact D.image (Sym2.map (rotPerm r))

lemma mem_rotDissection_iff {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n))) (u v : Fin n) :
    s(rotPerm r u, rotPerm r v) ∈ rotDissection r D ↔ s(u, v) ∈ D := by
  classical
  unfold rotDissection
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨e, he, heq⟩
    have hinj : Function.Injective (Sym2.map (rotPerm r)) :=
      Sym2.map.injective (f := (rotPerm r : Fin n → Fin n)) (rotPerm r).injective
    have hmap : Sym2.map (rotPerm r) s(u, v) = s(rotPerm r u, rotPerm r v) := rfl
    rw [← hmap] at heq
    rwa [hinj heq] at he
  · intro h
    exact Finset.mem_image.mpr ⟨s(u, v), h, rfl⟩

lemma rotDissection_isDissection_iff {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n))) :
    IsDissection n (rotDissection r D) ↔ IsDissection n D := by
  classical
  have hdiag : ∀ u v : Fin n,
      IsDiagonalPair n (rotPerm r u) (rotPerm r v) ↔ IsDiagonalPair n u v := by
    intro u v
    unfold IsDiagonalPair
    rw [rotFin_isBoundaryAdj_iff]
    exact ⟨fun ⟨hne, hnb⟩ => ⟨fun h => hne (congrArg _ h), hnb⟩,
           fun ⟨hne, hnb⟩ => ⟨fun h => hne ((rotPerm r).injective h), hnb⟩⟩
  have hcross : ∀ a b c d : Fin n,
      PairsCross n (rotPerm r a) (rotPerm r b) (rotPerm r c) (rotPerm r d) ↔
      PairsCross n a b c d := by
    intro a b c d
    unfold PairsCross
    simp only [rotFin_strictlyBetween_iff]
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨?_, ?_⟩
    · intro e he
      have he' : Sym2.map (rotPerm r) e ∈ rotDissection r D :=
        Finset.mem_image.mpr ⟨e, he, rfl⟩
      rcases hd _ he' with ⟨u', v', heq, hdp⟩
      let u := (rotPerm r).symm u'
      let v := (rotPerm r).symm v'
      have hu' : rotPerm r u = u' := (rotPerm r).apply_symm_apply u'
      have hv' : rotPerm r v = v' := (rotPerm r).apply_symm_apply v'
      rw [← hu', ← hv'] at heq hdp
      have he_eq : e = s(u, v) :=
        Sym2.map.injective (f := (rotPerm r : Fin n → Fin n)) (rotPerm r).injective heq
      exact ⟨u, v, he_eq, (hdiag u v).mp hdp⟩
    · intro e1 he1 e2 he2 ⟨a, b, c, d, h1, h2, hcr⟩
      have he1' : s(rotPerm r a, rotPerm r b) ∈ rotDissection r D := by
        rw [mem_rotDissection_iff]; rwa [← h1]
      have he2' : s(rotPerm r c, rotPerm r d) ∈ rotDissection r D := by
        rw [mem_rotDissection_iff]; rwa [← h2]
      exact hc _ he1' _ he2' ⟨_, _, _, _, rfl, rfl, (hcross a b c d).mpr hcr⟩
  · rintro ⟨hd, hc⟩
    refine ⟨?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rcases hd e he with ⟨u, v, rfl, hdp⟩
      exact ⟨rotPerm r u, rotPerm r v, rfl, (hdiag u v).mpr hdp⟩
    · intro e1' he1' e2' he2' ⟨a', b', c', d', h1, h2, hcr⟩
      let a := (rotPerm r).symm a'; let b := (rotPerm r).symm b'
      let c := (rotPerm r).symm c'; let d := (rotPerm r).symm d'
      have ha : rotPerm r a = a' := (rotPerm r).apply_symm_apply a'
      have hb : rotPerm r b = b' := (rotPerm r).apply_symm_apply b'
      have hc' : rotPerm r c = c' := (rotPerm r).apply_symm_apply c'
      have hd' : rotPerm r d = d' := (rotPerm r).apply_symm_apply d'
      rw [← ha, ← hb] at h1; rw [← hc', ← hd'] at h2
      rw [← ha, ← hb, ← hc', ← hd'] at hcr
      rw [h1, mem_rotDissection_iff] at he1'
      rw [h2, mem_rotDissection_iff] at he2'
      exact hc _ he1' _ he2' ⟨a, b, c, d, rfl, rfl, (hcross a b c d).mp hcr⟩

lemma rotDissection_adj_iff {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n))) (u v : Fin n) :
    DissectionAdj n (rotDissection r D) (rotPerm r u) (rotPerm r v) ↔ DissectionAdj n D u v := by
  unfold DissectionAdj
  rw [rotFin_isBoundaryAdj_iff, mem_rotDissection_iff]

lemma rotDissection_walk_iff {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n))) {k : ℕ}
    (u v : Fin n) (p : Fin (k + 1) → Fin n) :
    IsWalk n (rotDissection r D) k (rotPerm r u) (rotPerm r v) (fun i => rotPerm r (p i)) ↔
    IsWalk n D k u v p := by
  unfold IsWalk
  simp only [(rotPerm r).injective.eq_iff, rotDissection_adj_iff]

lemma rotDissection_shortestDist_iff {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n)))
    (u v : Fin n) (k : ℕ) :
    IsShortestDist n (rotDissection r D) (rotPerm r u) (rotPerm r v) k ↔
    IsShortestDist n D u v k := by
  have hex : ∀ j, (∃ p : Fin (j + 1) → Fin n,
      IsWalk n (rotDissection r D) j (rotPerm r u) (rotPerm r v) p) ↔
      (∃ p : Fin (j + 1) → Fin n, IsWalk n D j u v p) := by
    intro j
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨fun i => (rotPerm r).symm (p i), ?_⟩
      rw [← rotDissection_walk_iff r D u v]
      simpa using hp
    · rintro ⟨p, hp⟩
      exact ⟨fun i => rotPerm r (p i), (rotDissection_walk_iff r D u v p).mpr hp⟩
  unfold IsShortestDist
  simp only [hex]

lemma rotDissection_walkCount {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n)))
    (k : ℕ) (u v : Fin n) :
    walkCount n (rotDissection r D) k (rotPerm r u) (rotPerm r v) = walkCount n D k u v := by
  unfold walkCount
  refine Nat.card_congr ?_
  exact {
    toFun := fun ⟨p, hp⟩ => ⟨fun i => (rotPerm r).symm (p i), by
      rw [← rotDissection_walk_iff r D u v]; simpa using hp⟩
    invFun := fun ⟨p, hp⟩ => ⟨fun i => rotPerm r (p i), (rotDissection_walk_iff r D u v p).mpr hp⟩
    left_inv := fun ⟨p, _⟩ => by apply Subtype.ext; funext i; simp
    right_inv := fun ⟨p, _⟩ => by apply Subtype.ext; funext i; simp
  }

lemma rotDissection_hasShortestPathCount_iff {n : ℕ} (r : ℕ) (D : Finset (Sym2 (Fin n)))
    (u v : Fin n) (s : ℕ) :
    HasShortestPathCount n (rotDissection r D) (rotPerm r u) (rotPerm r v) s ↔
    HasShortestPathCount n D u v s := by
  unfold HasShortestPathCount
  simp only [rotDissection_shortestDist_iff, rotDissection_walkCount]

noncomputable def rotDissectionEquiv {n : ℕ} (r : ℕ) :
    Finset (Sym2 (Fin n)) ≃ Finset (Sym2 (Fin n)) where
  toFun := rotDissection r
  invFun := fun D => by
    classical
    exact D.image (Sym2.map (rotPerm r).symm)
  left_inv := fun D => by
    classical
    ext e
    simp only [rotDissection, Finset.mem_image]
    constructor
    · rintro ⟨e', ⟨e'', he'', rfl⟩, heq⟩
      have hcomp : Sym2.map (rotPerm r).symm (Sym2.map (rotPerm r) e'') = e'' := by
        rw [Sym2.map_map]; simp
      rw [hcomp] at heq; rwa [← heq]
    · intro he
      refine ⟨Sym2.map (rotPerm r) e, ⟨e, he, rfl⟩, ?_⟩
      rw [Sym2.map_map]; simp
  right_inv := fun D => by
    classical
    ext e
    simp only [rotDissection, Finset.mem_image]
    constructor
    · rintro ⟨e', ⟨e'', he'', rfl⟩, heq⟩
      have hcomp : Sym2.map (rotPerm r) (Sym2.map (rotPerm r).symm e'') = e'' := by
        rw [Sym2.map_map]; simp
      rw [hcomp] at heq; rwa [← heq]
    · intro he
      refine ⟨Sym2.map (rotPerm r).symm e, ⟨e, he, rfl⟩, ?_⟩
      rw [Sym2.map_map]; simp

/-! ## Section 2: Canonical Antipodal Pair `(0, m)` and Ladder Structure (Lemma 2) -/

def vZero {m : ℕ} (hm : 1 ≤ m) : Fin (2 * m) := ⟨0, by omega⟩
def vAntip {m : ℕ} (hm : 1 ≤ m) : Fin (2 * m) := ⟨m, by omega⟩

def arcA {m : ℕ} (i : ℕ) (hi : i ≤ m) (hm : 1 ≤ m) : Fin (2 * m) := ⟨i, by omega⟩
def arcB {m : ℕ} (i : ℕ) (hi : 1 ≤ i) (him : i < m) : Fin (2 * m) := ⟨2 * m - i, by omega⟩

def level (m : ℕ) (x : Fin (2 * m)) : ℕ :=
  if x.val ≤ m then x.val else 2 * m - x.val

lemma level_le (m : ℕ) (x : Fin (2 * m)) : level m x ≤ m := by
  unfold level; split_ifs <;> omega

lemma level_vZero {m : ℕ} (hm : 1 ≤ m) : level m (vZero hm) = 0 := by
  simp [level, vZero]

lemma level_vAntip {m : ℕ} (hm : 1 ≤ m) : level m (vAntip hm) = m := by
  simp [level, vAntip]

lemma level_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m)) :
    level m x = 0 ↔ x = vZero hm := by
  unfold level vZero
  constructor
  · intro h; apply Fin.ext; split_ifs at h <;> omega
  · rintro rfl; simp

lemma level_eq_m_iff {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m)) :
    level m x = m ↔ x = vAntip hm := by
  unfold level vAntip
  constructor
  · intro h; apply Fin.ext; split_ifs at h <;> omega
  · rintro rfl; simp

lemma level_arcA {m : ℕ} (i : ℕ) (hi : i ≤ m) (hm : 1 ≤ m) :
    level m (arcA i hi hm) = i := by
  simp [level, arcA, hi]

lemma level_arcB {m : ℕ} (i : ℕ) (hi : 1 ≤ i) (him : i < m) :
    level m (arcB i hi him) = i := by
  unfold level arcB
  have hgt : ¬ (2 * m - i ≤ m) := by omega
  simp only [hgt, ↓reduceIte]
  omega

lemma level_cases {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    {x : Fin (2 * m)} (hx : level m x = i) :
    x = arcA i (by omega) hm ∨ x = arcB i hi1 him := by
  unfold level at hx
  split_ifs at hx with hle
  · left; exact Fin.ext hx
  · right; exact Fin.ext (by dsimp [arcB]; omega)

lemma arcA_ne_arcB {m : ℕ} (hm : 1 ≤ m) {i j : ℕ} (hi : i ≤ m) (hj1 : 1 ≤ j) (hjm : j < m) :
    arcA i hi hm ≠ arcB j hj1 hjm := by
  intro h
  have := congrArg Fin.val h
  dsimp [arcA, arcB] at this
  omega

lemma boundaryAdj_level_diff {m : ℕ} (_hm : 1 ≤ m) {x y : Fin (2 * m)}
    (h : IsBoundaryAdj (2 * m) x y) :
    level m y ≤ level m x + 1 ∧ level m x ≤ level m y + 1 := by
  unfold IsBoundaryAdj at h
  unfold level
  split_ifs <;> omega

lemma boundary_walk_to_zero {m : ℕ} (hm : 1 ≤ m) (D : Finset (Sym2 (Fin (2 * m))))
    (x : Fin (2 * m)) :
    ∃ p : Fin (level m x + 1) → Fin (2 * m), IsWalk (2 * m) D (level m x) (vZero hm) x p := by
  by_cases hle : x.val ≤ m
  · have hl : level m x = x.val := by unfold level; simp [hle]
    rw [hl]
    rcases cw_boundary_walk (by omega : 1 ≤ 2 * m) D (vZero hm) x.val with ⟨p, hp⟩
    have heq : (⟨((vZero hm).val + x.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = x := by
      ext; simp [vZero, Nat.mod_eq_of_lt x.isLt]
    rw [heq] at hp
    exact ⟨p, hp⟩
  · have hl : level m x = 2 * m - x.val := by unfold level; simp [hle]
    rw [hl]
    rcases cw_boundary_walk (by omega : 1 ≤ 2 * m) D x (2 * m - x.val) with ⟨p, hp⟩
    have heq : (⟨(x.val + (2 * m - x.val)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = vZero hm := by
      ext; dsimp [vZero]
      have : x.val + (2 * m - x.val) = 2 * m := by omega
      rw [this, Nat.mod_self]
    rw [heq] at hp
    exact ⟨fun i => p i.rev, walk_symm hp⟩

lemma boundary_walk_to_antip {m : ℕ} (hm : 1 ≤ m) (D : Finset (Sym2 (Fin (2 * m))))
    (x : Fin (2 * m)) :
    ∃ p : Fin (m - level m x + 1) → Fin (2 * m),
      IsWalk (2 * m) D (m - level m x) x (vAntip hm) p := by
  by_cases hle : x.val ≤ m
  · have hl : level m x = x.val := by unfold level; simp [hle]
    rw [hl]
    rcases cw_boundary_walk (by omega : 1 ≤ 2 * m) D x (m - x.val) with ⟨p, hp⟩
    have heq : (⟨(x.val + (m - x.val)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = vAntip hm := by
      ext; dsimp [vAntip]
      have : x.val + (m - x.val) = m := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [heq] at hp
    exact ⟨p, hp⟩
  · have hl : level m x = 2 * m - x.val := by unfold level; simp [hle]
    rw [hl]
    rcases cw_boundary_walk (by omega : 1 ≤ 2 * m) D (vAntip hm) (m - (2 * m - x.val)) with ⟨p, hp⟩
    have heq : (⟨((vAntip hm).val + (m - (2 * m - x.val))) % (2 * m),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = x := by
      ext; dsimp [vAntip]
      have : m + (m - (2 * m - x.val)) = x.val := by omega
      rw [this, Nat.mod_eq_of_lt x.isLt]
    rw [heq] at hp
    exact ⟨fun i => p i.rev, walk_symm hp⟩

lemma walk_concat {n : ℕ} {D : Finset (Sym2 (Fin n))} {k₁ k₂ : ℕ} {a b c : Fin n}
    {p₁ : Fin (k₁ + 1) → Fin n} {p₂ : Fin (k₂ + 1) → Fin n}
    (h1 : IsWalk n D k₁ a b p₁) (h2 : IsWalk n D k₂ b c p₂) :
    ∃ p : Fin (k₁ + k₂ + 1) → Fin n, IsWalk n D (k₁ + k₂) a c p := by
  refine ⟨fun i => if h : i.val ≤ k₁ then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - k₁, by omega⟩,
    ?_, ?_, fun i => ?_⟩
  · simp [h1.1]
  · by_cases hk2 : k₂ = 0
    · subst hk2
      have hbc : b = c := h2.1.symm.trans h2.2.1
      dsimp only
      have hle : (Fin.last (k₁ + 0)).val ≤ k₁ := by simp [Fin.last]
      simp only [hle, ↓reduceDIte]
      have hidx : (⟨(Fin.last (k₁ + 0)).val, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
        ext; simp [Fin.last]
      rw [hidx, h1.2.1, hbc]
    · have hnot : ¬ ((Fin.last (k₁ + k₂)).val ≤ k₁) := by simp [Fin.last]; omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨(Fin.last (k₁ + k₂)).val - k₁, by simp only [Fin.last]; omega⟩ : Fin (k₂ + 1)) =
          Fin.last k₂ := by
        ext; simp [Fin.last]
      rw [hidx]; exact h2.2.1
  · by_cases hi : i.val < k₁
    · have h1le : (i.castSucc : Fin (k₁ + k₂ + 1)).val ≤ k₁ := by simp; omega
      have h2le : (i.succ : Fin (k₁ + k₂ + 1)).val ≤ k₁ := by simp; omega
      simp only [h1le, h2le, ↓reduceDIte]
      exact h1.2.2 ⟨i.val, hi⟩
    · by_cases heq : i.val = k₁
      · have h1le : (i.castSucc : Fin (k₁ + k₂ + 1)).val ≤ k₁ := by simp; omega
        have h2gt : ¬ ((i.succ : Fin (k₁ + k₂ + 1)).val ≤ k₁) := by simp; omega
        simp only [h1le, h2gt, ↓reduceDIte]
        have hleft : (⟨(i.castSucc : Fin (k₁ + k₂ + 1)).val, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
          ext; simp [Fin.last, heq]
        have hright : (⟨(i.succ : Fin (k₁ + k₂ + 1)).val - k₁, by omega⟩ : Fin (k₂ + 1)) =
            (⟨0, by omega⟩ : Fin k₂).succ := by
          ext; simp [heq]
        rw [hleft, h1.2.1, ← h2.1, hright]
        exact h2.2.2 ⟨0, by omega⟩
      · have h1gt : ¬ ((i.castSucc : Fin (k₁ + k₂ + 1)).val ≤ k₁) := by simp; omega
        have h2gt : ¬ ((i.succ : Fin (k₁ + k₂ + 1)).val ≤ k₁) := by simp; omega
        simp only [h1gt, h2gt, ↓reduceDIte]
        have hidx : i.val - k₁ < k₂ := by omega
        have hst := h2.2.2 ⟨i.val - k₁, hidx⟩
        have hl : (⟨i.val - k₁, hidx⟩ : Fin k₂).castSucc =
            (⟨(i.castSucc : Fin (k₁ + k₂ + 1)).val - k₁, by omega⟩ : Fin (k₂ + 1)) := by
          ext; simp
        have hr : (⟨i.val - k₁, hidx⟩ : Fin k₂).succ =
            (⟨(i.succ : Fin (k₁ + k₂ + 1)).val - k₁, by omega⟩ : Fin (k₂ + 1)) := by
          ext; simp; omega
        rw [← hl, ← hr]; exact hst

/-- A ladder diagonal for the canonical antipodal pair `(0, m)` joins `a_i` and `b_j` with
    `1 ≤ i, j ≤ m - 1` and `|i - j| ≤ 1`. -/
def IsLadderEdge (m : ℕ) (hm : 1 ≤ m) (e : Sym2 (Fin (2 * m))) : Prop :=
  ∃ (i j : ℕ) (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m),
    (i = j ∨ i + 1 = j ∨ j + 1 = i) ∧ e = s(arcA i (by omega) hm, arcB j hj1 hjm)

/-- Lemma 2: At canonical antipodal pair `(0, m)`, `d_D(0, m) = m` iff every diagonal in `D`
    is a ladder edge `a_i b_j` with `1 ≤ i, j ≤ m - 1`, `|i - j| ≤ 1`. -/
lemma isShortestDist_zero_m_iff_ladder {m : ℕ} (hm : 2 ≤ m)
    {D : Finset (Sym2 (Fin (2 * m)))} (hD : IsDissection (2 * m) D) :
    IsShortestDist (2 * m) D (vZero (by omega)) (vAntip (by omega)) m ↔
    ∀ e ∈ D, IsLadderEdge m (by omega) e := by
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro hshort e he
    -- First, every vertex x has shortest distance from vZero equal to level m x
    have hdist_x : ∀ x : Fin (2 * m), IsShortestDist (2 * m) D (vZero hm1) x (level m x) := by
      intro x
      refine ⟨boundary_walk_to_zero hm1 D x, fun j hj ⟨p1, hp1⟩ => ?_⟩
      rcases boundary_walk_to_antip hm1 D x with ⟨p2, hp2⟩
      rcases walk_concat hp1 hp2 with ⟨p, hp⟩
      have hlen : j + (m - level m x) < m := by have := level_le m x; omega
      exact hshort.2 (j + (m - level m x)) hlen ⟨p, hp⟩
    rcases hD.1 e he with ⟨x, y, rfl, hne, hnb⟩
    have hadj : DissectionAdj (2 * m) D x y := Or.inr he
    -- Triangle inequality: |level x - level y| ≤ 1
    have hle1 : level m y ≤ level m x + 1 := by
      rcases (hdist_x x).1 with ⟨p, hp⟩
      rcases walk_concat hp (walk_single hadj) with ⟨p', hp'⟩
      exact isShortestDist_le_of_walk (hdist_x y) ⟨p', hp'⟩
    have hle2 : level m x ≤ level m y + 1 := by
      rcases (hdist_x y).1 with ⟨p, hp⟩
      rcases walk_concat hp (walk_single (dissectionAdj_symm hadj)) with ⟨p', hp'⟩
      exact isShortestDist_le_of_walk (hdist_x x) ⟨p', hp'⟩
    -- Neither x nor y can be 0 or m, nor on the same arc!
    have hx_ne0 : x.val ≠ 0 := by
      intro h0
      have hlx : level m x = 0 := by simp [level, h0]
      have hly : level m y ≤ 1 := by omega
      have hbad : x = y ∨ IsBoundaryAdj (2 * m) x y := by
        unfold level at hly; unfold IsBoundaryAdj
        by_cases hxy : x.val = y.val
        · left; exact Fin.ext hxy
        · right; split_ifs at hly <;> omega
      rcases hbad with rfl | hb
      · exact hne rfl
      · exact hnb hb
    have hy_ne0 : y.val ≠ 0 := by
      intro h0
      have hly : level m y = 0 := by simp [level, h0]
      have hlx : level m x ≤ 1 := by omega
      have hbad : x = y ∨ IsBoundaryAdj (2 * m) x y := by
        unfold level at hlx; unfold IsBoundaryAdj
        by_cases hxy : x.val = y.val
        · left; exact Fin.ext hxy
        · right; split_ifs at hlx <;> omega
      rcases hbad with rfl | hb
      · exact hne rfl
      · exact hnb hb
    have hx_nem : x.val ≠ m := by
      intro hmx
      have hlx : level m x = m := by simp [level, hmx]
      have hly : m - 1 ≤ level m y := by omega
      have hbad : x = y ∨ IsBoundaryAdj (2 * m) x y := by
        unfold level at hly; unfold IsBoundaryAdj
        by_cases hxy : x.val = y.val
        · left; exact Fin.ext hxy
        · right; split_ifs at hly <;> omega
      rcases hbad with rfl | hb
      · exact hne rfl
      · exact hnb hb
    have hy_nem : y.val ≠ m := by
      intro hmy
      have hly : level m y = m := by simp [level, hmy]
      have hlx : m - 1 ≤ level m x := by omega
      have hbad : x = y ∨ IsBoundaryAdj (2 * m) x y := by
        unfold level at hlx; unfold IsBoundaryAdj
        by_cases hxy : x.val = y.val
        · left; exact Fin.ext hxy
        · right; split_ifs at hlx <;> omega
      rcases hbad with rfl | hb
      · exact hne rfl
      · exact hnb hb
    -- x and y must lie on opposite arcs
    by_cases hxa : x.val < m
    · have hyb : m < y.val := by
        by_contra hya
        have : y.val < m := by omega
        have hlx : level m x = x.val := by unfold level; simp [show x.val ≤ m by omega]
        have hly : level m y = y.val := by unfold level; simp [show y.val ≤ m by omega]
        have : x = y ∨ IsBoundaryAdj (2 * m) x y := by
          unfold IsBoundaryAdj
          by_cases hxy : x.val = y.val
          · left; exact Fin.ext hxy
          · right; omega
        rcases this with rfl | hb
        · exact hne rfl
        · exact hnb hb
      refine ⟨x.val, 2 * m - y.val, by omega, hxa, by omega, by omega, ?_, ?_⟩
      · have hlx : level m x = x.val := by unfold level; simp [show x.val ≤ m by omega]
        have hly : level m y = 2 * m - y.val := by unfold level; simp [show ¬ (y.val ≤ m) by omega]
        omega
      · have hx_eq : x = arcA x.val (by omega) hm1 := Fin.ext rfl
        have hy_eq : y = arcB (2 * m - y.val) (by omega) (by omega) := Fin.ext (by dsimp [arcB]; omega)
        rw [← hx_eq, ← hy_eq]
    · have hxb : m < x.val := by omega
      have hya : y.val < m := by
        by_contra hyb
        have : m < y.val := by omega
        have hlx : level m x = 2 * m - x.val := by unfold level; simp [show ¬ (x.val ≤ m) by omega]
        have hly : level m y = 2 * m - y.val := by unfold level; simp [show ¬ (y.val ≤ m) by omega]
        have : x = y ∨ IsBoundaryAdj (2 * m) x y := by
          unfold IsBoundaryAdj
          by_cases hxy : x.val = y.val
          · left; exact Fin.ext hxy
          · right; omega
        rcases this with rfl | hb
        · exact hne rfl
        · exact hnb hb
      refine ⟨y.val, 2 * m - x.val, by omega, hya, by omega, by omega, ?_, ?_⟩
      · have hlx : level m x = 2 * m - x.val := by unfold level; simp [show ¬ (x.val ≤ m) by omega]
        have hly : level m y = y.val := by unfold level; simp [show y.val ≤ m by omega]
        omega
      · rw [Sym2.eq_swap]
        have hy_eq : y = arcA y.val (by omega) hm1 := Fin.ext rfl
        have hx_eq : x = arcB (2 * m - x.val) (by omega) (by omega) := Fin.ext (by dsimp [arcB]; omega)
        rw [← hy_eq, ← hx_eq]
  · intro hlad
    have hadj_step : ∀ x y : Fin (2 * m), DissectionAdj (2 * m) D x y →
        level m y ≤ level m x + 1 := by
      intro x y hxy
      rcases hxy with hb | hd
      · exact (boundaryAdj_level_diff hm1 hb).1
      · rcases hlad _ hd with ⟨i, j, hi1, him, hj1, hjm, hdiff, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [level_arcA, level_arcB]; omega
        · rw [level_arcB, level_arcA]; omega
    have hwalk_le : ∀ (j : ℕ) (x : Fin (2 * m)) (p : Fin (j + 1) → Fin (2 * m)),
        IsWalk (2 * m) D j (vZero hm1) x p → level m x ≤ j := by
      intro j
      induction j with
      | zero =>
        intro x p hp
        have hx0 : x = vZero hm1 := hp.2.1.symm.trans hp.1
        rw [hx0, level_vZero]
      | succ j ih =>
        intro x p hp
        have hpre := walk_prefix hp (Fin.last j).castSucc
        have hlast_step := hp.2.2 (Fin.last j)
        have hstep := hadj_step _ _ hlast_step
        have hind := ih (p (Fin.last j).castSucc) _ hpre
        have hpx : p (Fin.last j).succ = x := hp.2.1
        rw [hpx] at hstep
        omega
    refine ⟨?_, fun j hj ⟨p, hp⟩ => ?_⟩
    · have := boundary_walk_to_zero hm1 D (vAntip hm1)
      rwa [level_vAntip] at this
    · have := hwalk_le j (vAntip hm1) p hp
      rw [level_vAntip] at this
      omega

/-! ## Section 3: Explicit Extremal Alternating Ladders and Transfer Recurrence (Lemma 3) -/

/-- Build the alternating extremal ladder for canonical antipodal pair `(0, m)`:
    - `rungs : Fin (m - 1) → Bool` selects optional rungs `a_i b_i` (`1 ≤ i ≤ m - 1`);
    - `dir : Bool` selects the orientation of the first slant (`false`: `a_1 b_2`, `true`: `b_1 a_2`),
      and subsequent slants alternate (`m ≥ 3`); for `m = 2` there are no slants. -/
noncomputable def buildAltLadder (m : ℕ) (hm : 2 ≤ m) (dir : Bool)
    (rungs : Fin (m - 1) → Bool) : Finset (Sym2 (Fin (2 * m))) := by
  classical
  let rungEdges : Finset (Sym2 (Fin (2 * m))) :=
    (Finset.univ.filter fun i : Fin (m - 1) => rungs i = true).image fun i =>
      s(arcA (i.val + 1) (by omega) (by omega), arcB (i.val + 1) (by omega) (by omega))
  let slantEdges : Finset (Sym2 (Fin (2 * m))) :=
    (Finset.univ : Finset (Fin (m - 2))).image fun j =>
      if (j.val % 2 == 0) ^^ dir then
        s(arcA (j.val + 1) (by omega) (by omega), arcB (j.val + 2) (by omega) (by omega))
      else
        s(arcA (j.val + 2) (by omega) (by omega), arcB (j.val + 1) (by omega) (by omega))
  exact rungEdges ∪ slantEdges

lemma ladder_edges_cross_iff {m : ℕ} (hm : 2 ≤ m)
    {i j i' j' : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hj1 : 1 ≤ j) (hjm : j < m)
    (hi1' : 1 ≤ i') (him' : i' < m) (hj1' : 1 ≤ j') (hjm' : j' < m)
    (hdiff : i = j ∨ i + 1 = j ∨ j + 1 = i)
    (hdiff' : i' = j' ∨ i' + 1 = j' ∨ j' + 1 = i') :
    ChordsCross (2 * m)
      s(arcA i (by omega) (by omega), arcB j hj1 hjm)
      s(arcA i' (by omega) (by omega), arcB j' hj1' hjm') ↔
    (i' = i + 1 ∧ j = i + 1 ∧ j' = i) ∨ (i = i' + 1 ∧ j' = i' + 1 ∧ j = i') := by
  have hpc : ∀ (a b c d : ℕ) (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbm : b < m)
      (hc1 : 1 ≤ c) (hcm : c < m) (hd1 : 1 ≤ d) (hdm : d < m),
      (PairsCross (2 * m)
        (arcA a (by omega) (by omega)) (arcB b hb1 hbm)
        (arcA c (by omega) (by omega)) (arcB d hd1 hdm) ↔
      (a < c ∧ d < b) ∨ (c < a ∧ b < d)) := by
    intro a b c d ha1 ham hb1 hbm hc1 hcm hd1 hdm
    unfold PairsCross StrictlyBetween arcA arcB
    dsimp only
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨Or.inl (by omega), Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
      · right; exact ⟨Or.inl (by omega), Or.inr ⟨by omega, Or.inr (by omega)⟩⟩
  constructor
  · rintro ⟨x, y, z, w, h1, h2, hcr⟩
    rw [Sym2.eq_iff] at h1 h2
    have hcr' : PairsCross (2 * m)
        (arcA i (by omega) (by omega)) (arcB j hj1 hjm)
        (arcA i' (by omega) (by omega)) (arcB j' hj1' hjm') := by
      have hsym1 : ∀ p q r s : Fin (2 * m), PairsCross (2 * m) p q r s → PairsCross (2 * m) q p r s := by
        rintro p q r s (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      have hsym2 : ∀ p q r s : Fin (2 * m), PairsCross (2 * m) p q r s → PairsCross (2 * m) p q s r := by
        rintro p q r s (h | h)
        · exact Or.inr h
        · exact Or.inl h
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcr
      · exact hsym2 _ _ _ _ hcr
      · exact hsym1 _ _ _ _ hcr
      · exact hsym1 _ _ _ _ (hsym2 _ _ _ _ hcr)
    have hlt := (hpc i j i' j' hi1 him hj1 hjm hi1' him' hj1' hjm').mp hcr'
    omega
  · intro hcase
    refine ⟨arcA i (by omega) (by omega), arcB j hj1 hjm,
      arcA i' (by omega) (by omega), arcB j' hj1' hjm', rfl, rfl, ?_⟩
    rw [hpc i j i' j' hi1 him hj1 hjm hi1' him' hj1' hjm']
    omega

lemma buildAltLadder_isDissection {m : ℕ} (hm : 2 ≤ m) (dir : Bool)
    (rungs : Fin (m - 1) → Bool) :
    IsDissection (2 * m) (buildAltLadder m hm dir rungs) := by
  classical
  have hmem_ladder : ∀ e ∈ buildAltLadder m hm dir rungs, IsLadderEdge m (by omega) e := by
    intro e he
    unfold buildAltLadder at he
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨i, _, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨i.val + 1, i.val + 1, by omega, by omega, by omega, by omega, Or.inl rfl, rfl⟩
    · split_ifs
      · exact ⟨j.val + 1, j.val + 2, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨j.val + 2, j.val + 1, by omega, by omega, by omega, by omega, Or.inr (Or.inr rfl), rfl⟩
  refine ⟨?_, ?_⟩
  · intro e he
    rcases hmem_ladder e he with ⟨i, j, hi1, him, hj1, hjm, _, rfl⟩
    refine ⟨arcA i (by omega) (by omega), arcB j hj1 hjm, rfl,
      arcA_ne_arcB (by omega) (by omega) hj1 hjm, ?_⟩
    unfold IsBoundaryAdj arcA arcB; dsimp only; omega
  · intro e1 he1 e2 he2 hcr
    rcases hmem_ladder e1 he1 with ⟨i, j, hi1, him, hj1, hjm, hdiff, rfl⟩
    rcases hmem_ladder e2 he2 with ⟨i', j', hi1', him', hj1', hjm', hdiff', rfl⟩
    have hc := (ladder_edges_cross_iff hm hi1 him hj1 hjm hi1' him' hj1' hjm' hdiff hdiff').mp hcr
    -- Both must be opposing slants at the same level, impossible since buildAltLadder picks one per level!
    have hsl : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbm : b < m),
        a ≠ b →
        s(arcA a (by omega) (by omega), arcB b hb1 hbm) ∈ buildAltLadder m hm dir rungs →
        ∃ t : Fin (m - 2),
          (a = t.val + 1 ∧ b = t.val + 2 ∧ ((t.val % 2 == 0) ^^ dir) = true) ∨
          (a = t.val + 2 ∧ b = t.val + 1 ∧ ((t.val % 2 == 0) ^^ dir) = false) := by
      intro a b ha1 ham hb1 hbm hab hmem
      unfold buildAltLadder at hmem
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨r, _, hreq⟩ | ⟨t, hteq⟩
      · exfalso
        rw [Sym2.eq_iff] at hreq
        rcases hreq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp [arcA, arcB] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val h1; dsimp [arcA, arcB] at hv1; omega
      · refine ⟨t, ?_⟩
        cases hcond : ((t.val % 2 == 0) ^^ dir)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hteq
          rw [Sym2.eq_iff] at hteq
          rcases hteq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp [arcA, arcB] at hv1 hv2
            exact Or.inr ⟨by omega, by omega, rfl⟩
          · have hv1 := congrArg Fin.val h1; dsimp [arcA, arcB] at hv1; omega
        · simp only [hcond, ↓reduceIte] at hteq
          rw [Sym2.eq_iff] at hteq
          rcases hteq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp [arcA, arcB] at hv1 hv2
            exact Or.inl ⟨by omega, by omega, rfl⟩
          · have hv1 := congrArg Fin.val h1; dsimp [arcA, arcB] at hv1; omega
    rcases hc with ⟨hi', hj, hj'⟩ | ⟨hi, hj', hj⟩
    · rcases hsl i j hi1 him hj1 hjm (by omega) he1 with ⟨t1, h1 | h1⟩
      · rcases hsl i' j' hi1' him' hj1' hjm' (by omega) he2 with ⟨t2, h2 | h2⟩
        · omega
        · have ht : t1 = t2 := Fin.ext (by omega)
          rw [ht] at h1; rw [h1.2.2] at h2; cases h2.2.2
      · omega
    · rcases hsl i j hi1 him hj1 hjm (by omega) he1 with ⟨t1, h1 | h1⟩
      · omega
      · rcases hsl i' j' hi1' him' hj1' hjm' (by omega) he2 with ⟨t2, h2 | h2⟩
        · have ht : t1 = t2 := Fin.ext (by omega)
          rw [ht] at h1; rw [h1.2.2] at h2; cases h2.2.2
        · omega

/-- Exact walk-count transfer step on any ladder dissection `D` at `(0, m)`. -/
private lemma ladder_walkCount_step {m : ℕ} (hm : 2 ≤ m)
    {D : Finset (Sym2 (Fin (2 * m)))} (hD : IsDissection (2 * m) D)
    (hlad : ∀ e ∈ D, IsLadderEdge m (by omega) e)
    (j : ℕ) (hj1 : 1 ≤ j) (hjm : j + 1 < m) :
    walkCount (2 * m) D (j + 1) (vZero (by omega)) (arcA (j + 1) (by omega) (by omega)) =
      walkCount (2 * m) D j (vZero (by omega)) (arcA j (by omega) (by omega)) +
      (if s(arcA (j + 1) (by omega) (by omega), arcB j hj1 (by omega)) ∈ D
       then walkCount (2 * m) D j (vZero (by omega)) (arcB j hj1 (by omega)) else 0) ∧
    walkCount (2 * m) D (j + 1) (vZero (by omega)) (arcB (j + 1) (by omega) hjm) =
      walkCount (2 * m) D j (vZero (by omega)) (arcB j hj1 (by omega)) +
      (if s(arcA j (by omega) (by omega), arcB (j + 1) (by omega) hjm) ∈ D
       then walkCount (2 * m) D j (vZero (by omega)) (arcA j (by omega) (by omega)) else 0) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hshort_m : IsShortestDist (2 * m) D (vZero hm1) (vAntip hm1) m :=
    (isShortestDist_zero_m_iff_ladder hm hD).mpr hlad
  have hdist_x : ∀ x : Fin (2 * m), IsShortestDist (2 * m) D (vZero hm1) x (level m x) := by
    intro x
    refine ⟨boundary_walk_to_zero hm1 D x, fun l hl ⟨p1, hp1⟩ => ?_⟩
    rcases boundary_walk_to_antip hm1 D x with ⟨p2, hp2⟩
    rcases walk_concat hp1 hp2 with ⟨p, hp⟩
    exact hshort_m.2 (l + (m - level m x)) (by have := level_le m x; omega) ⟨p, hp⟩
  have hshort_a : IsShortestDist (2 * m) D (arcA (j + 1) (by omega) hm1) (vZero hm1) (j + 1) := by
    have := isShortestDist_symm (hdist_x (arcA (j + 1) (by omega) hm1))
    rwa [level_arcA] at this
  have hshort_b : IsShortestDist (2 * m) D (arcB (j + 1) (by omega) hjm) (vZero hm1) (j + 1) := by
    have := isShortestDist_symm (hdist_x (arcB (j + 1) (by omega) hjm))
    rwa [level_arcB] at this
  have hshort_aj : IsShortestDist (2 * m) D (arcA j (by omega) hm1) (vZero hm1) j := by
    have := isShortestDist_symm (hdist_x (arcA j (by omega) hm1))
    rwa [level_arcA] at this
  have hshort_bj : IsShortestDist (2 * m) D (arcB j hj1 (by omega)) (vZero hm1) j := by
    have := isShortestDist_symm (hdist_x (arcB j hj1 (by omega)))
    rwa [level_arcB] at this
  have hne_ab : arcA j (by omega) hm1 ≠ arcB j hj1 (by omega) :=
    arcA_ne_arcB hm1 (by omega) hj1 (by omega)
  have hbd_a : DissectionAdj (2 * m) D (arcA (j + 1) (by omega) hm1) (arcA j (by omega) hm1) := by
    left; unfold IsBoundaryAdj arcA; dsimp only; right; left; omega
  have hbd_b : DissectionAdj (2 * m) D (arcB (j + 1) (by omega) hjm) (arcB j hj1 (by omega)) := by
    left; unfold IsBoundaryAdj arcB; dsimp only; left; left; omega
  have hnb_ab : ¬ IsBoundaryAdj (2 * m) (arcA (j + 1) (by omega) hm1) (arcB j hj1 (by omega)) := by
    unfold IsBoundaryAdj arcA arcB; dsimp only; omega
  have hnb_ba : ¬ IsBoundaryAdj (2 * m) (arcB (j + 1) (by omega) hjm) (arcA j (by omega) hm1) := by
    unfold IsBoundaryAdj arcA arcB; dsimp only; omega
  constructor
  · rw [walkCount_symm D (j + 1) (vZero hm1), walkCount_succ_eq_sum D hshort_a]
    rw [walkCount_symm D j (vZero hm1) (arcA j (by omega) hm1)]
    rw [walkCount_symm D j (vZero hm1) (arcB j hj1 (by omega))]
    have hsub : ∀ x, x ∈ nextNeighbors (2 * m) D j (arcA (j + 1) (by omega) hm1) (vZero hm1) ↔
        x = arcA j (by omega) hm1 ∨
        (x = arcB j hj1 (by omega) ∧ s(arcA (j + 1) (by omega) hm1, arcB j hj1 (by omega)) ∈ D) := by
      intro x
      rw [mem_nextNeighbors_iff]
      constructor
      · rintro ⟨hadj, hxdist⟩
        have hlx : level m x = j := isShortestDist_unique (isShortestDist_symm (hdist_x x)) hxdist
        rcases level_cases hm1 hj1 (by omega) hlx with hxa | hxb
        · exact Or.inl hxa
        · right; refine ⟨hxb, ?_⟩
          rw [hxb] at hadj
          rcases hadj with hb | hd
          · exact False.elim (hnb_ab hb)
          · exact hd
      · rintro (rfl | ⟨rfl, hmem⟩)
        · exact ⟨hbd_a, hshort_aj⟩
        · exact ⟨Or.inr hmem, hshort_bj⟩
    split_ifs with hmem
    · have hS : nextNeighbors (2 * m) D j (arcA (j + 1) (by omega) hm1) (vZero hm1) =
          {arcA j (by omega) hm1, arcB j hj1 (by omega)} := by
        ext x; rw [hsub]; simp [hmem]
      rw [hS, Finset.sum_pair hne_ab]
    · have hS : nextNeighbors (2 * m) D j (arcA (j + 1) (by omega) hm1) (vZero hm1) =
          {arcA j (by omega) hm1} := by
        ext x; rw [hsub]; simp [hmem]
      rw [hS, Finset.sum_singleton, add_zero]
  · rw [walkCount_symm D (j + 1) (vZero hm1), walkCount_succ_eq_sum D hshort_b]
    rw [walkCount_symm D j (vZero hm1) (arcB j hj1 (by omega))]
    rw [walkCount_symm D j (vZero hm1) (arcA j (by omega) hm1)]
    have hsub : ∀ x, x ∈ nextNeighbors (2 * m) D j (arcB (j + 1) (by omega) hjm) (vZero hm1) ↔
        x = arcB j hj1 (by omega) ∨
        (x = arcA j (by omega) hm1 ∧ s(arcA j (by omega) hm1, arcB (j + 1) (by omega) hjm) ∈ D) := by
      intro x
      rw [mem_nextNeighbors_iff]
      constructor
      · rintro ⟨hadj, hxdist⟩
        have hlx : level m x = j := isShortestDist_unique (isShortestDist_symm (hdist_x x)) hxdist
        rcases level_cases hm1 hj1 (by omega) hlx with hxa | hxb
        · right; refine ⟨hxa, ?_⟩
          rw [hxa] at hadj
          rcases hadj with hb | hd
          · exact False.elim (hnb_ba hb)
          · rwa [Sym2.eq_swap] at hd
        · exact Or.inl hxb
      · rintro (rfl | ⟨rfl, hmem⟩)
        · exact ⟨hbd_b, hshort_bj⟩
        · exact ⟨Or.inr (by rwa [Sym2.eq_swap]), hshort_aj⟩
    split_ifs with hmem
    · have hS : nextNeighbors (2 * m) D j (arcB (j + 1) (by omega) hjm) (vZero hm1) =
          {arcB j hj1 (by omega), arcA j (by omega) hm1} := by
        ext x; rw [hsub]; simp [hmem]
      rw [hS, Finset.sum_pair hne_ab.symm]
    · have hS : nextNeighbors (2 * m) D j (arcB (j + 1) (by omega) hjm) (vZero hm1) =
          {arcB j hj1 (by omega)} := by
        ext x; rw [hsub]; simp [hmem]
      rw [hS, Finset.sum_singleton, add_zero]

/-- Final step at level `m`: `σ(0, m) = σ(0, a_{m-1}) + σ(0, b_{m-1})`. -/
private lemma ladder_walkCount_top {m : ℕ} (hm : 2 ≤ m)
    {D : Finset (Sym2 (Fin (2 * m)))} (hD : IsDissection (2 * m) D)
    (hlad : ∀ e ∈ D, IsLadderEdge m (by omega) e) :
    walkCount (2 * m) D m (vZero (by omega)) (vAntip (by omega)) =
      walkCount (2 * m) D (m - 1) (vZero (by omega)) (arcA (m - 1) (by omega) (by omega)) +
      walkCount (2 * m) D (m - 1) (vZero (by omega)) (arcB (m - 1) (by omega) (by omega)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hshort_m : IsShortestDist (2 * m) D (vAntip hm1) (vZero hm1) m :=
    isShortestDist_symm ((isShortestDist_zero_m_iff_ladder hm hD).mpr hlad)
  have hdist_x : ∀ x : Fin (2 * m), IsShortestDist (2 * m) D (vZero hm1) x (level m x) := by
    intro x
    refine ⟨boundary_walk_to_zero hm1 D x, fun l hl ⟨p1, hp1⟩ => ?_⟩
    rcases boundary_walk_to_antip hm1 D x with ⟨p2, hp2⟩
    rcases walk_concat hp1 hp2 with ⟨p, hp⟩
    exact (isShortestDist_symm hshort_m).2 (l + (m - level m x)) (by have := level_le m x; omega) ⟨p, hp⟩
  have hm_eq : m = (m - 1) + 1 := by omega
  rw [walkCount_symm D m (vZero hm1) (vAntip hm1)]
  rw [walkCount_symm D (m - 1) (vZero hm1) (arcA (m - 1) (by omega) hm1)]
  rw [walkCount_symm D (m - 1) (vZero hm1) (arcB (m - 1) (by omega) (by omega))]
  have hshort_m' : IsShortestDist (2 * m) D (vAntip hm1) (vZero hm1) ((m - 1) + 1) := by
    rwa [← hm_eq]
  have hsum := walkCount_succ_eq_sum D hshort_m'
  have hS : nextNeighbors (2 * m) D (m - 1) (vAntip hm1) (vZero hm1) =
      {arcA (m - 1) (by omega) hm1, arcB (m - 1) (by omega) (by omega)} := by
    ext x
    rw [mem_nextNeighbors_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hxdist⟩
      have hlx : level m x = m - 1 := isShortestDist_unique (isShortestDist_symm (hdist_x x)) hxdist
      exact level_cases hm1 (by omega) (by omega) hlx
    · rintro (rfl | rfl)
      · refine ⟨Or.inl ?_, ?_⟩
        · unfold IsBoundaryAdj vAntip arcA; dsimp only; right; left; omega
        · have := isShortestDist_symm (hdist_x (arcA (m - 1) (by omega) hm1))
          rwa [level_arcA] at this
      · refine ⟨Or.inl ?_, ?_⟩
        · unfold IsBoundaryAdj vAntip arcB; dsimp only; left; left; omega
        · have := isShortestDist_symm (hdist_x (arcB (m - 1) (by omega) (by omega)))
          rwa [level_arcB] at this
  rw [hS, Finset.sum_pair (arcA_ne_arcB hm1 (by omega) (by omega) (by omega))] at hsum
  rwa [← hm_eq] at hsum

/-- Pure arithmetic transfer-matrix induction for Lemma 3:
    At step `t`, `(x, y)` starts at `(1, 1)` and each step applies one of
    `0` (none), `1` (`(x, x + y)`), or `2` (`(x + y, y)`).
    Then `max x y ≤ F_{t+2}`, `x + y ≤ F_{t+3}`, with equality `x + y = F_{t+3}` iff
    every step is `1` or `2` and consecutive steps alternate! -/
private def transferStep (s : ℕ × ℕ) (c : Fin 3) : ℕ × ℕ :=
  match c with
  | ⟨0, _⟩ => (s.1, s.2)
  | ⟨1, _⟩ => (s.1, s.1 + s.2)
  | ⟨2, _⟩ => (s.1 + s.2, s.2)

private def runTransfer : (t : ℕ) → (Fin t → Fin 3) → ℕ × ℕ
  | 0, _ => (1, 1)
  | t + 1, cs => transferStep (runTransfer t (fun i => cs i.castSucc)) (cs (Fin.last t))

private lemma runTransfer_bound (t : ℕ) (cs : Fin t → Fin 3) :
    let p := runTransfer t cs
    max p.1 p.2 ≤ Nat.fib (t + 2) ∧
    p.1 + p.2 ≤ Nat.fib (t + 3) ∧
    (p.1 + p.2 = Nat.fib (t + 3) ↔
      ∃ dir : Bool, ∀ j : Fin t,
        cs j = if (j.val % 2 == 0) ^^ dir then 1 else 2) ∧
    (∀ dir : Bool, (∀ j : Fin t, cs j = if (j.val % 2 == 0) ^^ dir then 1 else 2) →
      if t = 0 then p = (1, 1)
      else if ((t - 1) % 2 == 0) ^^ dir then p = (Nat.fib (t + 1), Nat.fib (t + 2))
      else p = (Nat.fib (t + 2), Nat.fib (t + 1))) := by
  induction t with
  | zero =>
    dsimp [runTransfer]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · constructor
      · intro _; exact ⟨false, fun j => Fin.elim0 j⟩
      · intro _; decide
    · intro dir _; simp
  | succ t ih =>
    let cs' : Fin t → Fin 3 := fun i => cs i.castSucc
    have ⟨hmax, hsum, hiff, hstate⟩ := ih cs'
    set p := runTransfer t cs'
    set c := cs (Fin.last t)
    have hfib3 : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
    have hfib4 : Nat.fib (t + 4) = Nat.fib (t + 2) + Nat.fib (t + 3) := Nat.fib_add_two
    have hfib_pos : ∀ k, 1 ≤ k → 1 ≤ Nat.fib k := by
      intro k hk
      have h1 : Nat.fib 1 = 1 := rfl
      have := Nat.fib_mono hk
      omega
    have hfib_lt : ∀ k, 1 ≤ k → Nat.fib (k + 1) < Nat.fib (k + 2) := by
      intro k hk
      have hr : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have hp := hfib_pos k hk
      omega
    -- Step bounds
    have hp1_le : p.1 ≤ Nat.fib (t + 2) := le_trans (le_max_left _ _) hmax
    have hp2_le : p.2 ≤ Nat.fib (t + 2) := le_trans (le_max_right _ _) hmax
    have hnew_max : max (transferStep p c).1 (transferStep p c).2 ≤ Nat.fib (t + 3) := by
      match c with
      | ⟨0, _⟩ => simp only [transferStep]; omega
      | ⟨1, _⟩ => simp only [transferStep]; omega
      | ⟨2, _⟩ => simp only [transferStep]; omega
    have hnew_sum : (transferStep p c).1 + (transferStep p c).2 ≤ Nat.fib (t + 4) := by
      match c with
      | ⟨0, _⟩ => simp only [transferStep]; omega
      | ⟨1, _⟩ => simp only [transferStep]; omega
      | ⟨2, _⟩ => simp only [transferStep]; omega
    have hnew_state : ∀ dir : Bool,
        (∀ j : Fin (t + 1), cs j = if (j.val % 2 == 0) ^^ dir then 1 else 2) →
        if t + 1 = 0 then transferStep p c = (1, 1)
        else if ((t + 1 - 1) % 2 == 0) ^^ dir then
          transferStep p c = (Nat.fib (t + 2), Nat.fib (t + 3))
        else transferStep p c = (Nat.fib (t + 3), Nat.fib (t + 2)) := by
      intro dir hdir
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hprev := hstate dir (fun i => hdir i.castSucc)
      have hlast : c = if (t % 2 == 0) ^^ dir then 1 else 2 := by
        simpa [c, Fin.last] using hdir (Fin.last t)
      cases t with
      | zero =>
        simp only [↓reduceIte] at hprev
        rw [hprev, hlast]
        cases dir <;> simp [transferStep, Nat.fib]
      | succ t' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hprev
        have hflip : (((t' + 1) % 2 == 0) ^^ dir) = !((t' % 2 == 0) ^^ dir) := by
          have : ((t' + 1) % 2 == 0) = !(t' % 2 == 0) := by
            rcases (by omega : t' % 2 = 0 ∨ t' % 2 = 1) with h0 | h1
            · have : (t' + 1) % 2 = 1 := by omega
              simp [h0, this]
            · have : (t' + 1) % 2 = 0 := by omega
              simp [h1, this]
          rw [this]
          generalize (t' % 2 == 0) = b
          cases b <;> cases dir <;> rfl
        rw [hlast, hflip]
        cases hb : ((t' % 2 == 0) ^^ dir)
        · rw [hb] at hprev
          simp only [Bool.false_eq_true, ↓reduceIte] at hprev
          rw [hprev]
          simp only [Bool.not_false, ↓reduceIte, transferStep]
          exact Prod.ext rfl (by omega)
        · rw [hb] at hprev
          simp only [↓reduceIte] at hprev
          rw [hprev]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, transferStep]
          exact Prod.ext (by omega) rfl
    refine ⟨hnew_max, hnew_sum, ?_, hnew_state⟩
    constructor
    · intro heq
      change (transferStep p c).1 + (transferStep p c).2 = Nat.fib (t + 4) at heq
      have hfib2_pos : 1 ≤ Nat.fib (t + 2) := hfib_pos (t + 2) (by omega)
      -- c cannot be 0
      have hc_ne0 : c ≠ ⟨0, by decide⟩ := by
        intro hc0; rw [hc0] at heq; simp only [transferStep] at heq; omega
      have hsum_eq : p.1 + p.2 = Nat.fib (t + 3) := by
        match c with
        | ⟨0, _⟩ => exact False.elim (hc_ne0 rfl)
        | ⟨1, _⟩ => simp only [transferStep] at heq; omega
        | ⟨2, _⟩ => simp only [transferStep] at heq; omega
      rcases hiff.mp hsum_eq with ⟨dir, hdir⟩
      cases t with
      | zero =>
        -- c = 1 or 2; pick dir accordingly!
        have hc0 : cs (Fin.last 0) = c := rfl
        match hc : cs (Fin.last 0) with
        | ⟨0, _⟩ => exact False.elim (hc_ne0 (hc0.symm.trans hc))
        | ⟨1, _⟩ =>
          refine ⟨false, fun j => ?_⟩
          fin_cases j; exact hc
        | ⟨2, _⟩ =>
          refine ⟨true, fun j => ?_⟩
          fin_cases j; exact hc
      | succ t' =>
        have hprev := hstate dir hdir
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hprev
        have hlt_fib : Nat.fib (t' + 1 + 1) < Nat.fib (t' + 1 + 2) := hfib_lt (t' + 1) (by omega)
        have hflip : (((t' + 1) % 2 == 0) ^^ dir) = !((t' % 2 == 0) ^^ dir) := by
          have : ((t' + 1) % 2 == 0) = !(t' % 2 == 0) := by
            rcases (by omega : t' % 2 = 0 ∨ t' % 2 = 1) with h0 | h1
            · have : (t' + 1) % 2 = 1 := by omega
              simp [h0, this]
            · have : (t' + 1) % 2 = 0 := by omega
              simp [h1, this]
          rw [this]
          generalize (t' % 2 == 0) = b
          cases b <;> cases dir <;> rfl
        refine ⟨dir, fun j => ?_⟩
        refine Fin.lastCases ?_ (fun i => hdir i) j
        change c = if ((t' + 1) % 2 == 0) ^^ dir then 1 else 2
        rw [hflip]
        cases hb : ((t' % 2 == 0) ^^ dir)
        · rw [hb] at hprev; simp only [Bool.false_eq_true, ↓reduceIte] at hprev
          rw [hprev] at heq
          match c with
          | ⟨0, _⟩ => exact False.elim (hc_ne0 rfl)
          | ⟨1, _⟩ => rfl
          | ⟨2, _⟩ => simp only [transferStep] at heq; omega
        · rw [hb] at hprev; simp only [↓reduceIte] at hprev
          rw [hprev] at heq
          match c with
          | ⟨0, _⟩ => exact False.elim (hc_ne0 rfl)
          | ⟨1, _⟩ => simp only [transferStep] at heq; omega
          | ⟨2, _⟩ => rfl
    · rintro ⟨dir, hdir⟩
      change (transferStep p c).1 + (transferStep p c).2 = Nat.fib (t + 4)
      have hs := hnew_state dir hdir
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hs
      split_ifs at hs
      · rw [hs]; dsimp only; omega
      · rw [hs]; dsimp only; omega

/-- Helper: extract the slant code `Fin 3` at level `j` (`0 ≤ j < m - 2`) of a ladder `D`. -/
private noncomputable def ladderSlantCode {m : ℕ} (hm : 2 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) (j : Fin (m - 2)) : Fin 3 := by
  classical
  exact if s(arcA (j.val + 1) (by omega) (by omega), arcB (j.val + 2) (by omega) (by omega)) ∈ D
        then 1
        else if s(arcA (j.val + 2) (by omega) (by omega), arcB (j.val + 1) (by omega) (by omega)) ∈ D
        then 2
        else 0

/-- Helper: `walkCount` at level `t + 1` of a ladder equals `runTransfer t` of its slant codes! -/
private lemma ladder_walkCount_eq_runTransfer {m : ℕ} (hm : 2 ≤ m)
    {D : Finset (Sym2 (Fin (2 * m)))} (hD : IsDissection (2 * m) D)
    (hlad : ∀ e ∈ D, IsLadderEdge m (by omega) e)
    (t : ℕ) (ht : t ≤ m - 2) :
    (walkCount (2 * m) D (t + 1) (vZero (by omega)) (arcA (t + 1) (by omega) (by omega)),
     walkCount (2 * m) D (t + 1) (vZero (by omega)) (arcB (t + 1) (by omega) (by omega))) =
    runTransfer t (fun i : Fin t => ladderSlantCode hm D ⟨i.val, by omega⟩) := by
  classical
  have hm1 : 1 ≤ m := by omega
  induction t with
  | zero =>
    dsimp [runTransfer]
    have ha1 : DissectionAdj (2 * m) D (vZero hm1) (arcA 1 (by omega) hm1) := by
      left; unfold IsBoundaryAdj vZero arcA; dsimp only; left; left; omega
    have hb1 : DissectionAdj (2 * m) D (vZero hm1) (arcB 1 (by omega) (by omega)) := by
      left; unfold IsBoundaryAdj vZero arcB; dsimp only; right; right; omega
    rw [walkCount_one_of_adj D ha1, walkCount_one_of_adj D hb1]
  | succ t ih =>
    have hprev := ih (by omega)
    have hstep := ladder_walkCount_step hm hD hlad (t + 1) (by omega) (by omega)
    dsimp [runTransfer]
    rw [← hprev]
    -- The two slants at level t + 1 cannot both be in D (they cross!)
    have hnotboth : ¬ (s(arcA (t + 1) (by omega) hm1, arcB (t + 2) (by omega) (by omega)) ∈ D ∧
        s(arcA (t + 2) (by omega) hm1, arcB (t + 1) (by omega) (by omega)) ∈ D) := by
      rintro ⟨h1, h2⟩
      have hcr : ChordsCross (2 * m)
          s(arcA (t + 1) (by omega) hm1, arcB (t + 2) (by omega) (by omega))
          s(arcA (t + 2) (by omega) hm1, arcB (t + 1) (by omega) (by omega)) := by
        rw [ladder_edges_cross_iff hm (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
        exact Or.inl ⟨rfl, rfl, rfl⟩
      exact hD.2 _ h1 _ h2 hcr
    unfold ladderSlantCode
    split_ifs with h1 h2
    · dsimp only at h1
      have hnot2 : s(arcA (t + 2) (by omega) hm1, arcB (t + 1) (by omega) (by omega)) ∉ D :=
        fun h2 => hnotboth ⟨h1, h2⟩
      rw [hstep.1, hstep.2]
      simp only [h1, hnot2, ↓reduceIte, transferStep, add_zero]
      exact Prod.ext rfl (Nat.add_comm _ _)
    · dsimp only at h1 h2
      rw [hstep.1, hstep.2]
      simp only [h1, h2, ↓reduceIte, transferStep, add_zero]
    · dsimp only at h1 h2
      rw [hstep.1, hstep.2]
      simp only [h1, h2, ↓reduceIte, transferStep, add_zero]

/-- Complete characterization of extremal dissections for canonical antipodal pair `(0, m)`:
    `D` is extremal at `(0, m)` iff `D = buildAltLadder m hm dir rungs` for some `dir, rungs`. -/
lemma extremal_zero_m_iff_buildAltLadder {m : ℕ} (hm : 2 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) :
    IsExtremalPair m D (vZero (by omega)) (vAntip (by omega)) ↔
    ∃ (dir : Bool) (rungs : Fin (m - 1) → Bool), D = buildAltLadder m hm dir rungs := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hfib_strict : ∀ k, k < m → Nat.fib (k + 1) < Nat.fib (m + 1) := by
    intro k hk
    have hle : Nat.fib (k + 1) ≤ Nat.fib m := Nat.fib_mono (by omega)
    have hrec : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, Nat.fib_add_two]
      have : (m - 1) + 1 = m := by omega
      rw [this]
    have hpos : 1 ≤ Nat.fib (m - 1) := by
      have := Nat.fib_mono (show 1 ≤ m - 1 by omega)
      simpa using this
    omega
  constructor
  · rintro ⟨hD, k, hk_dist, hk_cnt⟩
    -- Distance k must be m!
    rcases shortest_dist_exists_unique (2 * m) (by omega) D hD (vZero hm1) (vAntip hm1) with
      ⟨k', hk', hk2m, huniq⟩
    have hkk' : k = k' := huniq k hk_dist
    subst hkk'
    have hkm : k = m := by
      by_contra hne
      have hlt : k < m := by omega
      have hle := shortest_paths_le_fib (2 * m) (by omega) D hD (vZero hm1) (vAntip hm1) k hk_dist
      have hstrict := hfib_strict k hlt
      omega
    subst k
    have hlad : ∀ e ∈ D, IsLadderEdge m hm1 e :=
      (isShortestDist_zero_m_iff_ladder hm hD).mp hk_dist
    have htop := ladder_walkCount_top hm hD hlad
    have htrans := ladder_walkCount_eq_runTransfer hm hD hlad (m - 2) le_rfl
    have hsub1 : (m - 2) + 1 = m - 1 := by omega
    have hsum_eq : (runTransfer (m - 2) (fun i : Fin (m - 2) => ladderSlantCode hm D i)).1 +
        (runTransfer (m - 2) (fun i : Fin (m - 2) => ladderSlantCode hm D i)).2 =
        Nat.fib ((m - 2) + 3) := by
      have h1 : (m - 2) + 3 = m + 1 := by omega
      rw [h1, ← hk_cnt, htop]
      have h2 := congrArg Prod.fst htrans
      have h3 := congrArg Prod.snd htrans
      simp only [hsub1] at h2 h3
      rw [← h2, ← h3]
    have hbound := runTransfer_bound (m - 2) (fun i : Fin (m - 2) => ladderSlantCode hm D i)
    rcases hbound.2.2.1.mp hsum_eq with ⟨dir, hdir⟩
    let rungs : Fin (m - 1) → Bool := fun i =>
      decide (s(arcA (i.val + 1) (by omega) hm1, arcB (i.val + 1) (by omega) (by omega)) ∈ D)
    refine ⟨dir, rungs, ?_⟩
    ext e
    constructor
    · intro he
      rcases hlad e he with ⟨i, j, hi1, him, hj1, hjm, hdiff, rfl⟩
      unfold buildAltLadder
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdiff with rfl | h1 | h2
      · left
        refine ⟨⟨i - 1, by omega⟩, ?_, ?_⟩
        · dsimp [rungs]; simp only [decide_eq_true_eq]
          have : i - 1 + 1 = i := by omega
          simpa [this] using he
        · congr 1 <;> (apply Fin.ext; dsimp [arcA, arcB]; omega)
      · right
        have hcode := hdir ⟨i - 1, by omega⟩
        unfold ladderSlantCode at hcode
        have hmem1 : s(arcA ((i - 1) + 1) (by omega) hm1, arcB ((i - 1) + 2) (by omega) (by omega)) ∈ D := by
          have ha : arcA ((i - 1) + 1) (by omega) hm1 = arcA i (by omega) hm1 := Fin.ext (by dsimp [arcA]; omega)
          have hb : arcB ((i - 1) + 2) (by omega) (by omega) = arcB j hj1 hjm := Fin.ext (by dsimp [arcB]; omega)
          rwa [ha, hb]
        simp only [hmem1, ↓reduceIte] at hcode
        have hcond : (((i - 1) % 2 == 0) ^^ dir) = true := by
          by_contra hf
          simp only [hf, ↓reduceIte] at hcode; revert hcode; decide
        refine ⟨⟨i - 1, by omega⟩, ?_⟩
        simp only [hcond, ↓reduceIte]
        congr 1 <;> (apply Fin.ext; dsimp [arcA, arcB]; omega)
      · right
        have hcode := hdir ⟨j - 1, by omega⟩
        unfold ladderSlantCode at hcode
        have hmem2 : s(arcA ((j - 1) + 2) (by omega) hm1, arcB ((j - 1) + 1) (by omega) (by omega)) ∈ D := by
          have ha : arcA ((j - 1) + 2) (by omega) hm1 = arcA i (by omega) hm1 := Fin.ext (by dsimp [arcA]; omega)
          have hb : arcB ((j - 1) + 1) (by omega) (by omega) = arcB j hj1 hjm := Fin.ext (by dsimp [arcB]; omega)
          rwa [ha, hb]
        have hnot1 : s(arcA ((j - 1) + 1) (by omega) hm1, arcB ((j - 1) + 2) (by omega) (by omega)) ∉ D := by
          intro h1
          have hcr : ChordsCross (2 * m)
              s(arcA ((j - 1) + 1) (by omega) hm1, arcB ((j - 1) + 2) (by omega) (by omega))
              s(arcA ((j - 1) + 2) (by omega) hm1, arcB ((j - 1) + 1) (by omega) (by omega)) := by
            rw [ladder_edges_cross_iff hm (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
            exact Or.inl ⟨rfl, rfl, rfl⟩
          exact hD.2 _ h1 _ hmem2 hcr
        simp only [hnot1, hmem2, ↓reduceIte] at hcode
        have hcond : (((j - 1) % 2 == 0) ^^ dir) = false := by
          by_contra ht
          have ht' : (((j - 1) % 2 == 0) ^^ dir) = true := by
            generalize (((j - 1) % 2 == 0) ^^ dir) = b at ht ⊢
            cases b
            · exact False.elim (ht rfl)
            · rfl
          simp only [ht', ↓reduceIte] at hcode; revert hcode; decide
        refine ⟨⟨j - 1, by omega⟩, ?_⟩
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        congr 1 <;> (apply Fin.ext; dsimp [arcA, arcB]; omega)
    · intro he
      unfold buildAltLadder at he
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨r, hr, rfl⟩ | ⟨t, rfl⟩
      · dsimp [rungs] at hr; exact of_decide_eq_true hr
      · have hcode := hdir t
        unfold ladderSlantCode at hcode
        cases hcond : ((t.val % 2 == 0) ^^ dir)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          by_contra hnot2
          by_cases h1 : s(arcA (t.val + 1) (by omega) hm1, arcB (t.val + 2) (by omega) (by omega)) ∈ D
          · simp only [h1, ↓reduceIte] at hcode; revert hcode; decide
          · simp only [h1, hnot2, ↓reduceIte] at hcode; revert hcode; decide
        · simp only [hcond, ↓reduceIte] at hcode ⊢
          by_contra hnot1
          simp only [hnot1, ↓reduceIte] at hcode
          split_ifs at hcode <;> (revert hcode; decide)
  · rintro ⟨dir, rungs, rfl⟩
    have hD := buildAltLadder_isDissection hm dir rungs
    have hlad : ∀ e ∈ buildAltLadder m hm dir rungs, IsLadderEdge m hm1 e := by
      intro e he
      unfold buildAltLadder at he
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨i, _, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨i.val + 1, i.val + 1, by omega, by omega, by omega, by omega, Or.inl rfl, rfl⟩
      · split_ifs
        · exact ⟨j.val + 1, j.val + 2, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨j.val + 2, j.val + 1, by omega, by omega, by omega, by omega, Or.inr (Or.inr rfl), rfl⟩
    have hshort : IsShortestDist (2 * m) (buildAltLadder m hm dir rungs) (vZero hm1) (vAntip hm1) m :=
      (isShortestDist_zero_m_iff_ladder hm hD).mpr hlad
    have htop := ladder_walkCount_top hm hD hlad
    have htrans := ladder_walkCount_eq_runTransfer hm hD hlad (m - 2) le_rfl
    have hcodes : ∀ j : Fin (m - 2),
        ladderSlantCode hm (buildAltLadder m hm dir rungs) j =
        if (j.val % 2 == 0) ^^ dir then 1 else 2 := by
      intro j
      unfold ladderSlantCode
      cases hcond : ((j.val % 2 == 0) ^^ dir)
      · have hmem2 : s(arcA (j.val + 2) (by omega) hm1, arcB (j.val + 1) (by omega) (by omega)) ∈
            buildAltLadder m hm dir rungs := by
          unfold buildAltLadder
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨j, by simp only [hcond, Bool.false_eq_true, ↓reduceIte]⟩
        have hnot1 : s(arcA (j.val + 1) (by omega) hm1, arcB (j.val + 2) (by omega) (by omega)) ∉
            buildAltLadder m hm dir rungs := by
          intro h1
          have hcr : ChordsCross (2 * m)
              s(arcA (j.val + 1) (by omega) hm1, arcB (j.val + 2) (by omega) (by omega))
              s(arcA (j.val + 2) (by omega) hm1, arcB (j.val + 1) (by omega) (by omega)) := by
            rw [ladder_edges_cross_iff hm (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
            exact Or.inl ⟨rfl, rfl, rfl⟩
          exact hD.2 _ h1 _ hmem2 hcr
        simp only [hnot1, hmem2, Bool.false_eq_true, ↓reduceIte]
      · have hmem : s(arcA (j.val + 1) (by omega) hm1, arcB (j.val + 2) (by omega) (by omega)) ∈
            buildAltLadder m hm dir rungs := by
          unfold buildAltLadder
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨j, by simp only [hcond, ↓reduceIte]⟩
        simp only [hmem, ↓reduceIte]
    have hbound := runTransfer_bound (m - 2) (fun i : Fin (m - 2) =>
      ladderSlantCode hm (buildAltLadder m hm dir rungs) i)
    have hsum_eq := hbound.2.2.1.mpr ⟨dir, hcodes⟩
    have hsub1 : (m - 2) + 1 = m - 1 := by omega
    have hfib_eq : (m - 2) + 3 = m + 1 := by omega
    refine ⟨hD, m, hshort, ?_⟩
    rw [htop]
    have h2 := congrArg Prod.fst htrans
    have h3 := congrArg Prod.snd htrans
    simp only [hsub1] at h2 h3
    rw [h2, h3, hsum_eq, hfib_eq]

/-! ## Section 4: Theorems (a) Even, (b), Lemma 4, and Theorem (c) for `m ≥ 4` -/

theorem max_shortest_paths_even (m : ℕ) (hm : 2 ≤ m) :
    (∀ (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m)) (s : ℕ),
      IsDissection (2 * m) D → HasShortestPathCount (2 * m) D u v s → s ≤ Nat.fib (m + 1)) ∧
    (∃ (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m)), IsExtremalPair m D u v) := by
  constructor
  · intro D u v s hD ⟨k, hk, hs⟩
    rcases shortest_dist_exists_unique (2 * m) (by omega) D hD u v with ⟨k', hk', hk2m, huniq⟩
    have hkk' : k = k' := huniq k hk
    subst hkk'
    have hle := shortest_paths_le_fib (2 * m) (by omega) D hD u v k hk
    have hmono : Nat.fib (k + 1) ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
    omega
  · refine ⟨buildAltLadder m hm false (fun _ => false), vZero (by omega), vAntip (by omega), ?_⟩
    exact (extremal_zero_m_iff_buildAltLadder hm _).mpr ⟨false, fun _ => false, rfl⟩

theorem extremal_pair_antipodal (m : ℕ) (hm : 2 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m))
    (h : IsExtremalPair m D u v) :
    IsAntipodal m u v ∧ IsShortestDist (2 * m) D u v m := by
  rcases h with ⟨hD, k, hk, hcnt⟩
  rcases shortest_dist_exists_unique (2 * m) (by omega) D hD u v with ⟨k', hk', hk2m, huniq⟩
  have hkk' : k = k' := huniq k hk
  subst hkk'
  have hkm : k = m := by
    by_contra hne
    have hlt : k < m := by omega
    have hle := shortest_paths_le_fib (2 * m) (by omega) D hD u v k hk
    have hmono : Nat.fib (k + 1) ≤ Nat.fib m := Nat.fib_mono (by omega)
    have hrec : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
      have h1 : m + 1 = (m - 1) + 2 := by omega
      have h2 : (m - 1) + 1 = m := by omega
      rw [h1, Nat.fib_add_two, h2]
    have hpos : 1 ≤ Nat.fib (m - 1) := by
      have := Nat.fib_mono (show 1 ≤ m - 1 by omega); simpa using this
    omega
  subst k
  refine ⟨?_, hk⟩
  -- Any non-antipodal pair has boundary walk of length < m
  by_contra hnot
  unfold IsAntipodal at hnot
  have huv_ne : u ≠ v := by
    rintro rfl; exact hk.2 0 (by omega) ⟨fun _ => u, walk_refl D u⟩
  have hsum := clockwiseDist_add_symm huv_ne
  have hlt_min : min (clockwiseDist (2 * m) u v) (clockwiseDist (2 * m) v u) < m := by
    unfold clockwiseDist at hsum ⊢
    have h1 : ¬ (u.val + m = v.val) := fun he => hnot (Or.inl he)
    have h2 : ¬ (v.val + m = u.val) := fun he => hnot (Or.inr he)
    split_ifs at hsum ⊢ <;> omega
  rcases boundary_walk_exists (by omega : 1 ≤ 2 * m) D u v with ⟨kb, _, hpb⟩
  -- Use clockwise or counterclockwise walk explicitly
  by_cases hle : clockwiseDist (2 * m) u v ≤ clockwiseDist (2 * m) v u
  · have hlt : clockwiseDist (2 * m) u v < m := by omega
    rcases cw_boundary_walk (by omega : 1 ≤ 2 * m) D u (clockwiseDist (2 * m) u v) with ⟨p, hp⟩
    have hval : (u.val + clockwiseDist (2 * m) u v) % (2 * m) = v.val := by
      unfold clockwiseDist
      split_ifs with h
      · have : u.val + (v.val - u.val) = v.val := by omega
        rw [this, Nat.mod_eq_of_lt v.isLt]
      · have : u.val + (v.val + 2 * m - u.val) = v.val + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have heq : (⟨(u.val + clockwiseDist (2 * m) u v) % (2 * m),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = v := Fin.ext hval
    rw [heq] at hp
    exact hk.2 _ hlt ⟨p, hp⟩
  · have hlt : clockwiseDist (2 * m) v u < m := by omega
    rcases cw_boundary_walk (by omega : 1 ≤ 2 * m) D v (clockwiseDist (2 * m) v u) with ⟨p, hp⟩
    have hval : (v.val + clockwiseDist (2 * m) v u) % (2 * m) = u.val := by
      unfold clockwiseDist
      split_ifs with h
      · have : v.val + (u.val - v.val) = u.val := by omega
        rw [this, Nat.mod_eq_of_lt u.isLt]
      · have : v.val + (u.val + 2 * m - v.val) = u.val + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have heq : (⟨(v.val + clockwiseDist (2 * m) v u) % (2 * m),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = u := Fin.ext hval
    rw [heq] at hp
    exact hk.2 _ hlt ⟨fun i => p i.rev, walk_symm hp⟩

lemma buildAltLadder_inj_ge_three {m : ℕ} (hm : 3 ≤ m)
    {d1 d2 : Bool} {r1 r2 : Fin (m - 1) → Bool}
    (heq : buildAltLadder m (by omega) d1 r1 = buildAltLadder m (by omega) d2 r2) :
    d1 = d2 ∧ r1 = r2 := by
  classical
  have hm1 : 1 ≤ m := by omega
  -- Recover dir from the unique slant at j = 0 (levels 1 and 2)
  have hd : d1 = d2 := by
    have hmem1 : (if (0 % 2 == 0) ^^ d1 then
        s(arcA 1 (by omega) hm1, arcB 2 (by omega) (by omega))
      else s(arcA 2 (by omega) hm1, arcB 1 (by omega) (by omega))) ∈
        buildAltLadder m (by omega) d1 r1 := by
      unfold buildAltLadder
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; exact ⟨⟨0, by omega⟩, rfl⟩
    rw [heq] at hmem1
    have hD2 := buildAltLadder_isDissection (by omega : 2 ≤ m) d2 r2
    have hmem2 : (if (0 % 2 == 0) ^^ d2 then
        s(arcA 1 (by omega) hm1, arcB 2 (by omega) (by omega))
      else s(arcA 2 (by omega) hm1, arcB 1 (by omega) (by omega))) ∈
        buildAltLadder m (by omega) d2 r2 := by
      unfold buildAltLadder
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; exact ⟨⟨0, by omega⟩, rfl⟩
    by_contra hne
    have hcr : ChordsCross (2 * m)
        s(arcA 1 (by omega) hm1, arcB 2 (by omega) (by omega))
        s(arcA 2 (by omega) hm1, arcB 1 (by omega) (by omega)) := by
      rw [ladder_edges_cross_iff (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
      exact Or.inl ⟨rfl, rfl, rfl⟩
    cases d1 <;> cases d2
    · exact hne rfl
    · simp at hmem1 hmem2; exact hD2.2 _ hmem1 _ hmem2 hcr
    · simp at hmem1 hmem2; exact hD2.2 _ hmem2 _ hmem1 hcr
    · exact hne rfl
  subst hd
  refine ⟨rfl, ?_⟩
  funext i
  -- Check membership of rung s(a_{i+1}, b_{i+1}) in both sides
  have hmem_rung : ∀ (r : Fin (m - 1) → Bool),
      s(arcA (i.val + 1) (by omega) hm1, arcB (i.val + 1) (by omega) (by omega)) ∈
        buildAltLadder m (by omega) d1 r ↔ r i = true := by
    intro r
    unfold buildAltLadder
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, hkeq⟩ | ⟨j, hjeq⟩)
      · rw [Sym2.eq_iff] at hkeq
        rcases hkeq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val h1; dsimp [arcA] at hv
          have : k = i := Fin.ext (by omega)
          rwa [← this]
        · have hv := congrArg Fin.val h1; dsimp [arcA, arcB] at hv; omega
      · exfalso
        split_ifs at hjeq <;> rw [Sym2.eq_iff] at hjeq <;>
        rcases hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp [arcA, arcB] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val h1; dsimp [arcA, arcB] at hv1; omega
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp [arcA, arcB] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val h1; dsimp [arcA, arcB] at hv1; omega
    · intro hi; left; exact ⟨i, hi, rfl⟩
  have hiff : r1 i = true ↔ r2 i = true := by
    rw [← hmem_rung r1, heq, hmem_rung r2]
  cases hr1 : r1 i <;> cases hr2 : r2 i <;> simp_all

private lemma count_extremal_zero_m {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {D : Finset (Sym2 (Fin (2 * m))) //
      IsExtremalPair m D (vZero (by omega)) (vAntip (by omega))} =
    if m = 2 then 2 else 2 ^ m := by
  classical
  by_cases hm2 : m = 2
  · subst hm2
    simp only [↓reduceIte]
    let e : (Fin 1 → Bool) ≃ {D : Finset (Sym2 (Fin 4)) //
        IsExtremalPair 2 D (vZero (by omega)) (vAntip (by omega))} :=
      Equiv.ofBijective
        (fun r => ⟨buildAltLadder 2 (by omega) false r,
          (extremal_zero_m_iff_buildAltLadder (by omega) _).mpr ⟨false, r, rfl⟩⟩)
        ⟨by
          intro r1 r2 h
          have heq : buildAltLadder 2 (by omega) false r1 = buildAltLadder 2 (by omega) false r2 :=
            congrArg Subtype.val h
          funext i
          fin_cases i
          have hmem : ∀ r : Fin 1 → Bool,
              s(arcA 1 (by omega) (by omega), arcB 1 (by omega) (by omega)) ∈
                buildAltLadder 2 (by omega) false r ↔ r 0 = true := by
            intro r; unfold buildAltLadder
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨k, hk, _⟩ | ⟨j, _⟩)
              · fin_cases k; exact hk
              · exact Fin.elim0 j
            · intro hr; left; exact ⟨0, hr, rfl⟩
          have hiff : r1 0 = true ↔ r2 0 = true := by rw [← hmem r1, heq, hmem r2]
          cases h1 : r1 0 <;> cases h2 : r2 0 <;> simp_all,
         by
          rintro ⟨D, hD⟩
          rcases (extremal_zero_m_iff_buildAltLadder (by omega) D).mp hD with ⟨dir, r, rfl⟩
          refine ⟨r, Subtype.ext ?_⟩
          unfold buildAltLadder
          simp⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    simp
  · simp only [hm2, ↓reduceIte]
    have hm3 : 3 ≤ m := by omega
    let e : (Bool × (Fin (m - 1) → Bool)) ≃ {D : Finset (Sym2 (Fin (2 * m))) //
        IsExtremalPair m D (vZero (by omega)) (vAntip (by omega))} :=
      Equiv.ofBijective
        (fun p => ⟨buildAltLadder m hm p.1 p.2,
          (extremal_zero_m_iff_buildAltLadder hm _).mpr ⟨p.1, p.2, rfl⟩⟩)
        ⟨by
          rintro ⟨d1, r1⟩ ⟨d2, r2⟩ h
          have ⟨hd, hr⟩ := buildAltLadder_inj_ge_three hm3 (congrArg Subtype.val h)
          exact Prod.ext hd hr,
         by
          rintro ⟨D, hD⟩
          rcases (extremal_zero_m_iff_buildAltLadder hm D).mp hD with ⟨dir, r, rfl⟩
          exact ⟨⟨dir, r⟩, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    exact hpow

theorem count_extremal_for_antipodal_pair (m : ℕ) (hm : 2 ≤ m)
    (u v : Fin (2 * m)) (huv : IsAntipodal m u v) :
    Nat.card {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalPair m D u v} =
      if m = 2 then 2 else 2 ^ m := by
  have hu : rotPerm u.val (vZero (by omega)) = u := by
    ext; simp [rotPerm, rotFin, vZero, Nat.mod_eq_of_lt u.isLt]
  have hv : rotPerm u.val (vAntip (by omega)) = v := by
    ext; dsimp [rotPerm, rotFin, vAntip]
    rcases huv with h1 | h2
    · have : m + u.val = v.val := by omega
      rw [this, Nat.mod_eq_of_lt v.isLt]
    · have : m + u.val = v.val + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  let e : {D : Finset (Sym2 (Fin (2 * m))) //
        IsExtremalPair m D (vZero (by omega)) (vAntip (by omega))} ≃
      {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalPair m D u v} := {
    toFun := fun ⟨D, hD⟩ => ⟨rotDissection u.val D, by
      have h1 := (rotDissection_isDissection_iff u.val D).mpr hD.1
      have h2 := (rotDissection_hasShortestPathCount_iff u.val D (vZero (by omega)) (vAntip (by omega)) (Nat.fib (m + 1))).mpr hD.2
      rw [hu, hv] at h2
      exact ⟨h1, h2⟩⟩
    invFun := fun ⟨D, hD⟩ => ⟨(rotDissectionEquiv u.val).symm D, by
      unfold IsExtremalPair at hD ⊢
      have hrt : rotDissection u.val ((rotDissectionEquiv u.val).symm D) = D :=
        (rotDissectionEquiv u.val).apply_symm_apply D
      rw [← rotDissection_isDissection_iff u.val,
          ← rotDissection_hasShortestPathCount_iff u.val, hrt, hu, hv]
      exact hD⟩
    left_inv := fun ⟨D, _⟩ => Subtype.ext ((rotDissectionEquiv u.val).symm_apply_apply D)
    right_inv := fun ⟨D, _⟩ => Subtype.ext ((rotDissectionEquiv u.val).apply_symm_apply D)
  }
  rw [← Nat.card_congr e]
  exact count_extremal_zero_m hm

/-- Spine vertex `s_j` and middle vertex `w_j` (`1 ≤ j ≤ m - 1`) of `buildAltLadder m hm dir rungs`.
    At level `j`: `s_j = a_j` when `(j % 2 == 1) ^^ dir`, else `b_j`; `w_j` is the other vertex. -/
private def spineVert {m : ℕ} (hm : 2 ≤ m) (dir : Bool) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) :
    Fin (2 * m) :=
  if ((j % 2 == 1) ^^ dir) then arcA j (by omega) (by omega) else arcB j hj1 hjm

private def midVert {m : ℕ} (hm : 2 ≤ m) (dir : Bool) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) :
    Fin (2 * m) :=
  if ((j % 2 == 1) ^^ dir) then arcB j hj1 hjm else arcA j (by omega) (by omega)

private lemma spine_slant_mem {m : ℕ} (hm : 3 ≤ m) (dir : Bool) (rungs : Fin (m - 1) → Bool)
    (j : ℕ) (hj1 : 1 ≤ j) (hjm : j + 1 < m) :
    s(spineVert (by omega) dir j hj1 (by omega), spineVert (by omega) dir (j + 1) (by omega) hjm) ∈
      buildAltLadder m (by omega) dir rungs := by
  classical
  unfold buildAltLadder
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  right
  refine ⟨⟨j - 1, by omega⟩, ?_⟩
  have hj_eq : (j - 1) + 1 = j := by omega
  have hj2_eq : (j - 1) + 2 = j + 1 := by omega
  have hmod1 : ((j - 1) % 2 == 0) = (j % 2 == 1) := by
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
    · have : (j - 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (j - 1) % 2 = 0 := by omega
      simp [h1, this]
  have hmod2 : ((j + 1) % 2 == 1) = !(j % 2 == 1) := by
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
    · have : (j + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (j + 1) % 2 = 0 := by omega
      simp [h1, this]
  unfold spineVert
  simp only [hmod1, hmod2]
  cases hb : ((j % 2 == 1) ^^ dir)
  · have hb' : (!(j % 2 == 1) ^^ dir) = true := by
      generalize (j % 2 == 1) = b at hb ⊢
      cases b <;> cases dir <;> simp_all
    simp only [Bool.false_eq_true, ↓reduceIte, hb']
    rw [Sym2.eq_swap]
    congr 1 <;> (apply Fin.ext; dsimp [arcA, arcB]; omega)
  · have hb' : (!(j % 2 == 1) ^^ dir) = false := by
      generalize (j % 2 == 1) = b at hb ⊢
      cases b <;> cases dir <;> simp_all
    simp only [↓reduceIte, hb', Bool.false_eq_true]
    congr 1 <;> (apply Fin.ext; dsimp [arcA, arcB]; omega)

private lemma mid_spine_boundary {m : ℕ} (hm : 2 ≤ m) (dir : Bool)
    (j k : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hdiff : k = j + 1 ∨ j = k + 1) :
    IsBoundaryAdj (2 * m) (midVert hm dir j hj1 hjm) (spineVert hm dir k hk1 hkm) := by
  have hpar : (k % 2 == 1) = !(j % 2 == 1) := by
    rcases hdiff with rfl | rfl
    · rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
      · have : (j + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (j + 1) % 2 = 0 := by omega
        simp [h1, this]
    · rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
      · have : (k + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (k + 1) % 2 = 0 := by omega
        simp [h1, this]
  unfold midVert spineVert
  rw [hpar]
  cases hb : ((j % 2 == 1) ^^ dir)
  · have hb' : (!(j % 2 == 1) ^^ dir) = true := by
      generalize (j % 2 == 1) = b at hb ⊢
      cases b <;> cases dir <;> simp_all
    simp only [Bool.false_eq_true, ↓reduceIte, hb']
    unfold IsBoundaryAdj arcA; dsimp only; omega
  · have hb' : (!(j % 2 == 1) ^^ dir) = false := by
      generalize (j % 2 == 1) = b at hb ⊢
      cases b <;> cases dir <;> simp_all
    simp only [↓reduceIte, hb', Bool.false_eq_true]
    unfold IsBoundaryAdj arcB; dsimp only; omega

private lemma spine_walk {m : ℕ} (hm : 3 ≤ m) (dir : Bool) (rungs : Fin (m - 1) → Bool)
    (a b : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbm : b < m) :
    ∃ p : Fin (b - a + 1) → Fin (2 * m),
      IsWalk (2 * m) (buildAltLadder m (by omega) dir rungs) (b - a)
        (spineVert (by omega) dir a ha1 (by omega))
        (spineVert (by omega) dir b (by omega) hbm) p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + d - a = d by omega]
  induction d with
  | zero =>
    exact ⟨fun _ => spineVert (by omega) dir a ha1 (by omega), walk_refl _ _⟩
  | succ d ih =>
    rcases ih (by omega) (by omega) with ⟨p, hp⟩
    have hadj : DissectionAdj (2 * m) (buildAltLadder m (by omega) dir rungs)
        (spineVert (by omega) dir (a + d) (by omega) (by omega))
        (spineVert (by omega) dir (a + d + 1) (by omega) (by omega)) :=
      Or.inr (spine_slant_mem hm dir rungs (a + d) (by omega) (by omega))
    exact walk_concat hp (walk_single hadj)

/-- Lemma 4 at canonical `(0, m)`: for `m ≥ 4`, an extremal dissection for `(0, m)` has no
    other extremal pair. -/
private lemma extremal_pair_unique_zero_m {m : ℕ} (hm : 4 ≤ m)
    {D : Finset (Sym2 (Fin (2 * m)))}
    (h1 : IsExtremalPair m D (vZero (by omega)) (vAntip (by omega)))
    {u' v' : Fin (2 * m)} (h2 : IsExtremalPair m D u' v') :
    (u' = vZero (by omega) ∧ v' = vAntip (by omega)) ∨
    (u' = vAntip (by omega) ∧ v' = vZero (by omega)) := by
  have hm1 : 1 ≤ m := by omega
  rcases (extremal_zero_m_iff_buildAltLadder (by omega) D).mp h1 with ⟨dir, rungs, rfl⟩
  have ⟨hant, hshort'⟩ := extremal_pair_antipodal m (by omega) _ u' v' h2
  -- If u' = 0 or u' = m, antipodality determines v'!
  by_cases hu0 : u' = vZero hm1
  · left; refine ⟨hu0, ?_⟩
    subst hu0; unfold IsAntipodal vZero at hant; dsimp only at hant
    apply Fin.ext; dsimp [vAntip]; omega
  by_cases hum : u' = vAntip hm1
  · right; refine ⟨hum, ?_⟩
    subst hum; unfold IsAntipodal vAntip at hant; dsimp only at hant
    apply Fin.ext; dsimp [vZero]; omega
  -- Otherwise u' and v' have no incident diagonals in D (by Lemma 2 rotated to u')!
  exfalso
  have hno_diag : ∀ w : Fin (2 * m), s(u', w) ∉ buildAltLadder m (by omega) dir rungs := by
    intro w hw
    have hu_rot : rotPerm u'.val (vZero hm1) = u' := by
      ext; simp [rotPerm, rotFin, vZero, Nat.mod_eq_of_lt u'.isLt]
    have hv_rot : rotPerm u'.val (vAntip hm1) = v' := by
      ext; dsimp [rotPerm, rotFin, vAntip]
      rcases hant with h | h
      · have : m + u'.val = v'.val := by omega
        rw [this, Nat.mod_eq_of_lt v'.isLt]
      · have : m + u'.val = v'.val + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v'.isLt]
    let D' := (rotDissectionEquiv u'.val).symm (buildAltLadder m (by omega) dir rungs)
    have hD'_eq : rotDissection u'.val D' = buildAltLadder m (by omega) dir rungs :=
      (rotDissectionEquiv u'.val).apply_symm_apply _
    have hD'_dis : IsDissection (2 * m) D' := by
      rw [← rotDissection_isDissection_iff u'.val, hD'_eq]; exact h1.1
    have hshort_D' : IsShortestDist (2 * m) D' (vZero hm1) (vAntip hm1) m := by
      rw [← rotDissection_shortestDist_iff u'.val, hD'_eq, hu_rot, hv_rot]; exact hshort'
    have hlad' := (isShortestDist_zero_m_iff_ladder (by omega) hD'_dis).mp hshort_D'
    let w' := (rotPerm u'.val).symm w
    have hw_rot : rotPerm u'.val w' = w := (rotPerm u'.val).apply_symm_apply w
    have hmem' : s(vZero hm1, w') ∈ D' := by
      rw [← mem_rotDissection_iff u'.val, hD'_eq, hu_rot, hw_rot]; exact hw
    rcases hlad' _ hmem' with ⟨i, j, hi1, him, hj1, hjm, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨hb, _⟩
    · have := congrArg Fin.val ha; dsimp [vZero, arcA] at this; omega
    · have := congrArg Fin.val hb; dsimp [vZero, arcB] at this; omega
  have hno_diag_v : ∀ w : Fin (2 * m), s(v', w) ∉ buildAltLadder m (by omega) dir rungs := by
    intro w hw
    have hv_rot : rotPerm v'.val (vZero hm1) = v' := by
      ext; simp [rotPerm, rotFin, vZero, Nat.mod_eq_of_lt v'.isLt]
    have hu_rot : rotPerm v'.val (vAntip hm1) = u' := by
      ext; dsimp [rotPerm, rotFin, vAntip]
      rcases hant with h | h
      · have : m + v'.val = u'.val + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u'.isLt]
      · have : m + v'.val = u'.val := by omega
        rw [this, Nat.mod_eq_of_lt u'.isLt]
    let D' := (rotDissectionEquiv v'.val).symm (buildAltLadder m (by omega) dir rungs)
    have hD'_eq : rotDissection v'.val D' = buildAltLadder m (by omega) dir rungs :=
      (rotDissectionEquiv v'.val).apply_symm_apply _
    have hD'_dis : IsDissection (2 * m) D' := by
      rw [← rotDissection_isDissection_iff v'.val, hD'_eq]; exact h1.1
    have hshort_D' : IsShortestDist (2 * m) D' (vZero hm1) (vAntip hm1) m := by
      rw [← rotDissection_shortestDist_iff v'.val, hD'_eq, hv_rot, hu_rot]
      exact isShortestDist_symm hshort'
    have hlad' := (isShortestDist_zero_m_iff_ladder (by omega) hD'_dis).mp hshort_D'
    let w' := (rotPerm v'.val).symm w
    have hw_rot : rotPerm v'.val w' = w := (rotPerm v'.val).apply_symm_apply w
    have hmem' : s(vZero hm1, w') ∈ D' := by
      rw [← mem_rotDissection_iff v'.val, hD'_eq, hv_rot, hw_rot]; exact hw
    rcases hlad' _ hmem' with ⟨i, j, hi1, him, hj1, hjm, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨hb, _⟩
    · have := congrArg Fin.val ha; dsimp [vZero, arcA] at this; omega
    · have := congrArg Fin.val hb; dsimp [vZero, arcB] at this; omega
  -- Every spine vertex has an incident slant diagonal!
  have hspine_has_diag : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m),
      ∃ w, s(spineVert (by omega) dir j hj1 hjm, w) ∈ buildAltLadder m (by omega) dir rungs := by
    intro j hj1 hjm
    by_cases hj_last : j + 1 < m
    · exact ⟨_, spine_slant_mem (by omega) dir rungs j hj1 hj_last⟩
    · have hmem := spine_slant_mem (by omega) dir rungs (j - 1) (by omega) (by omega)
      rw [Sym2.eq_swap] at hmem
      have heq : spineVert (by omega) dir (j - 1 + 1) (by omega) (by omega) =
          spineVert (by omega) dir j hj1 hjm := by
        congr 1; omega
      rw [heq] at hmem
      exact ⟨_, hmem⟩
  -- Therefore u' = midVert j and v' = midVert (m - j)
  have hlu_pos : 1 ≤ level m u' := by
    by_contra h0; exact hu0 ((level_eq_zero_iff hm1 u').mp (by omega))
  have hlu_lt : level m u' < m := by
    by_contra hm_ge
    have := level_le m u'
    exact hum ((level_eq_m_iff hm1 u').mp (by omega))
  set j := level m u'
  have hu_mid : u' = midVert (by omega) dir j hlu_pos hlu_lt := by
    rcases level_cases hm1 hlu_pos hlu_lt rfl with ha | hb
    · unfold midVert
      cases hc : ((j % 2 == 1) ^^ dir)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
      · exfalso
        have hsp : u' = spineVert (by omega) dir j hlu_pos hlu_lt := by
          unfold spineVert; simp only [hc, ↓reduceIte]; exact ha
        rcases hspine_has_diag j hlu_pos hlu_lt with ⟨w, hw⟩
        rw [← hsp] at hw; exact hno_diag w hw
    · unfold midVert
      cases hc : ((j % 2 == 1) ^^ dir)
      · exfalso
        have hsp : u' = spineVert (by omega) dir j hlu_pos hlu_lt := by
          unfold spineVert; simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hb
        rcases hspine_has_diag j hlu_pos hlu_lt with ⟨w, hw⟩
        rw [← hsp] at hw; exact hno_diag w hw
      · simp only [↓reduceIte]; exact hb
  have hlv : level m v' = m - j := by
    unfold IsAntipodal at hant
    unfold level
    change (if v'.val ≤ m then v'.val else 2 * m - v'.val) =
      m - (if u'.val ≤ m then u'.val else 2 * m - u'.val)
    split_ifs <;> omega
  have hlv_pos : 1 ≤ m - j := by omega
  have hlv_lt : m - j < m := by omega
  have hv_mid : v' = midVert (by omega) dir (m - j) hlv_pos hlv_lt := by
    rcases level_cases hm1 hlv_pos hlv_lt hlv with ha | hb
    · unfold midVert
      cases hc : (((m - j) % 2 == 1) ^^ dir)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
      · exfalso
        have hsp : v' = spineVert (by omega) dir (m - j) hlv_pos hlv_lt := by
          unfold spineVert; simp only [hc, ↓reduceIte]; exact ha
        rcases hspine_has_diag (m - j) hlv_pos hlv_lt with ⟨w, hw⟩
        rw [← hsp] at hw; exact hno_diag_v w hw
    · unfold midVert
      cases hc : (((m - j) % 2 == 1) ^^ dir)
      · exfalso
        have hsp : v' = spineVert (by omega) dir (m - j) hlv_pos hlv_lt := by
          unfold spineVert; simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hb
        rcases hspine_has_diag (m - j) hlv_pos hlv_lt with ⟨w, hw⟩
        rw [← hsp] at hw; exact hno_diag_v w hw
      · simp only [↓reduceIte]; exact hb
  -- u' and v' are antipodal so they lie on opposite arcs, hence j and m - j have opposite parity!
  have hpar_opp : (j % 2 == 1) ≠ ((m - j) % 2 == 1) := by
    intro hsame
    have hsame' : ((j % 2 == 1) ^^ dir) = (((m - j) % 2 == 1) ^^ dir) := by rw [hsame]
    rw [hu_mid, hv_mid] at hant
    unfold midVert IsAntipodal at hant
    rw [← hsame'] at hant
    cases hc : ((j % 2 == 1) ^^ dir) <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hant <;>
      dsimp [arcA, arcB] at hant <;> omega
  have hm_odd : m % 2 = 1 := by
    by_contra h
    have hev : m % 2 = 0 := by omega
    apply hpar_opp
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
    · have : (m - j) % 2 = 0 := by omega
      simp [h0, this]
    · have : (m - j) % 2 = 1 := by omega
      simp [h1, this]
  -- Construct a walk of length < m between midVert a and midVert b where a < b and a + b = m
  have hshort_walk : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (hab : a < b) (hbm : b < m) (hsum : a + b = m),
      ∃ l < m, ∃ p : Fin (l + 1) → Fin (2 * m),
        IsWalk (2 * m) (buildAltLadder m (by omega) dir rungs) l
          (midVert (by omega) dir a ha1 (by omega))
          (midVert (by omega) dir b (by omega) hbm) p := by
    intro a b ha1 hab hbm hsum
    by_cases hgap : a + 2 ≤ b
    · -- Walk: mid a → spine (a+1) → ... → spine (b-1) → mid b of length (b - a) < m!
      have hstep1 : DissectionAdj (2 * m) (buildAltLadder m (by omega) dir rungs)
          (midVert (by omega) dir a ha1 (by omega))
          (spineVert (by omega) dir (a + 1) (by omega) (by omega)) :=
        Or.inl (mid_spine_boundary (by omega) dir a (a + 1) ha1 (by omega) (by omega) (by omega) (Or.inl rfl))
      have hstep2 : DissectionAdj (2 * m) (buildAltLadder m (by omega) dir rungs)
          (spineVert (by omega) dir (b - 1) (by omega) (by omega))
          (midVert (by omega) dir b (by omega) hbm) :=
        Or.inl (isBoundaryAdj_symm (mid_spine_boundary (by omega) dir b (b - 1)
          (by omega) hbm (by omega) (by omega) (Or.inr (by omega))))
      rcases spine_walk (by omega) dir rungs (a + 1) (b - 1) (by omega) (by omega) (by omega) with
        ⟨ps, hps⟩
      rcases walk_concat (walk_single hstep1) hps with ⟨p1, hp1⟩
      rcases walk_concat hp1 (walk_single hstep2) with ⟨p2, hp2⟩
      exact ⟨1 + (b - 1 - (a + 1)) + 1, by omega, p2, hp2⟩
    · -- a + 1 = b, and since a + b = m ≥ 5 (m odd and ≥ 4), a ≥ 2!
      -- Walk: mid a → spine (a - 1) → spine a → mid (a + 1) of length 3 < m!
      have ha2 : 2 ≤ a := by omega
      have hba : b = a + 1 := by omega
      subst hba
      have hstep1 : DissectionAdj (2 * m) (buildAltLadder m (by omega) dir rungs)
          (midVert (by omega) dir a ha1 (by omega))
          (spineVert (by omega) dir (a - 1) (by omega) (by omega)) :=
        Or.inl (mid_spine_boundary (by omega) dir a (a - 1) ha1 (by omega) (by omega) (by omega)
          (Or.inr (by omega)))
      have hstep2 : DissectionAdj (2 * m) (buildAltLadder m (by omega) dir rungs)
          (spineVert (by omega) dir (a - 1) (by omega) (by omega))
          (spineVert (by omega) dir a ha1 (by omega)) := by
        have hmem := spine_slant_mem (by omega) dir rungs (a - 1) (by omega) (by omega)
        have heq : spineVert (m := m) (by omega) dir (a - 1 + 1) (by omega) (by omega) =
            spineVert (m := m) (by omega) dir a ha1 (by omega) := by congr 1; omega
        rw [heq] at hmem
        exact Or.inr hmem
      have hstep3 : DissectionAdj (2 * m) (buildAltLadder m (by omega) dir rungs)
          (spineVert (by omega) dir a ha1 (by omega))
          (midVert (by omega) dir (a + 1) (by omega) hbm) :=
        Or.inl (isBoundaryAdj_symm (mid_spine_boundary (by omega) dir (a + 1) a
          (by omega) hbm ha1 (by omega) (Or.inr rfl)))
      rcases walk_concat (walk_single hstep1) (walk_single hstep2) with ⟨p1, hp1⟩
      rcases walk_concat hp1 (walk_single hstep3) with ⟨p2, hp2⟩
      exact ⟨3, by omega, p2, hp2⟩
  by_cases hjlt : j < m - j
  · rcases hshort_walk j (m - j) hlu_pos hjlt hlv_lt (by omega) with ⟨l, hl, p, hp⟩
    rw [← hu_mid, ← hv_mid] at hp
    exact hshort'.2 l hl ⟨p, hp⟩
  · have hlt2 : m - j < j := by omega
    rcases hshort_walk (m - j) j hlv_pos hlt2 hlu_lt (by omega) with ⟨l, hl, p, hp⟩
    rw [← hv_mid, ← hu_mid] at hp
    exact hshort'.2 l hl ⟨fun i => p i.rev, walk_symm hp⟩

theorem extremal_pair_unique (m : ℕ) (hm : 4 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) (u v u' v' : Fin (2 * m))
    (h1 : IsExtremalPair m D u v) (h2 : IsExtremalPair m D u' v') :
    (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) := by
  have ⟨hant1, _⟩ := extremal_pair_antipodal m (by omega) D u v h1
  have hu : rotPerm u.val (vZero (by omega)) = u := by
    ext; simp [rotPerm, rotFin, vZero, Nat.mod_eq_of_lt u.isLt]
  have hv : rotPerm u.val (vAntip (by omega)) = v := by
    ext; dsimp [rotPerm, rotFin, vAntip]
    rcases hant1 with h | h
    · have : m + u.val = v.val := by omega
      rw [this, Nat.mod_eq_of_lt v.isLt]
    · have : m + u.val = v.val + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  let D' := (rotDissectionEquiv u.val).symm D
  have hD'_eq : rotDissection u.val D' = D := (rotDissectionEquiv u.val).apply_symm_apply D
  let u'' := (rotPerm u.val).symm u'
  let v'' := (rotPerm u.val).symm v'
  have h1' : IsExtremalPair m D' (vZero (by omega)) (vAntip (by omega)) := by
    unfold IsExtremalPair at h1 ⊢
    rw [← rotDissection_isDissection_iff u.val,
        ← rotDissection_hasShortestPathCount_iff u.val, hD'_eq, hu, hv]
    exact h1
  have h2' : IsExtremalPair m D' u'' v'' := by
    unfold IsExtremalPair at h2 ⊢
    rw [← rotDissection_isDissection_iff u.val,
        ← rotDissection_hasShortestPathCount_iff u.val, hD'_eq]
    simpa [u'', v''] using h2
  rcases extremal_pair_unique_zero_m hm h1' h2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    exact ⟨by calc u' = rotPerm u.val u'' := ((rotPerm u.val).apply_symm_apply u').symm
                 _ = u := by rw [h3, hu],
           by calc v' = rotPerm u.val v'' := ((rotPerm u.val).apply_symm_apply v').symm
                 _ = v := by rw [h4, hv]⟩
  · right
    exact ⟨by calc u' = rotPerm u.val u'' := ((rotPerm u.val).apply_symm_apply u').symm
                 _ = v := by rw [h3, hv],
           by calc v' = rotPerm u.val v'' := ((rotPerm u.val).apply_symm_apply v').symm
                 _ = u := by rw [h4, hu]⟩

theorem count_extremal_dissections_ge_four (m : ℕ) (hm : 4 ≤ m) :
    Nat.card {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalDissection m D} = m * 2 ^ m := by
  classical
  let pairA (i : Fin m) : Fin (2 * m) := ⟨i.val, by omega⟩
  let pairB (i : Fin m) : Fin (2 * m) := ⟨i.val + m, by omega⟩
  have hant : ∀ i : Fin m, IsAntipodal m (pairA i) (pairB i) := fun i => Or.inl rfl
  let e : (Σ i : Fin m, {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalPair m D (pairA i) (pairB i)}) ≃
      {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalDissection m D} :=
    Equiv.ofBijective
      (fun ⟨i, ⟨D, hD⟩⟩ => ⟨D, ⟨hD.1, pairA i, pairB i, hD.2⟩⟩)
      ⟨by
        rintro ⟨i1, ⟨D1, hD1⟩⟩ ⟨i2, ⟨D2, hD2⟩⟩ h
        have hDeq : D1 = D2 := congrArg Subtype.val h
        subst hDeq
        have hu := extremal_pair_unique m hm D1 (pairA i1) (pairB i1) (pairA i2) (pairB i2) hD1 hD2
        have hi : i1 = i2 := by
          rcases hu with ⟨ha, _⟩ | ⟨ha, _⟩
          · have := congrArg Fin.val ha; dsimp [pairA] at this; exact Fin.ext this.symm
          · have := congrArg Fin.val ha; dsimp [pairA, pairB] at this; omega
        subst hi
        rfl,
       by
        rintro ⟨D, hD, u, v, hcnt⟩
        have ⟨huv_ant, _⟩ := extremal_pair_antipodal m (by omega) D u v ⟨hD, hcnt⟩
        rcases huv_ant with hlt | hgt
        · refine ⟨⟨⟨u.val, by omega⟩, ⟨D, ⟨hD, ?_⟩⟩⟩, rfl⟩
          have hu : pairA ⟨u.val, by omega⟩ = u := Fin.ext rfl
          have hv : pairB ⟨u.val, by omega⟩ = v := Fin.ext hlt
          rw [hu, hv]; exact hcnt
        · refine ⟨⟨⟨v.val, by omega⟩, ⟨D, ⟨hD, ?_⟩⟩⟩, rfl⟩
          have hv : pairA ⟨v.val, by omega⟩ = v := Fin.ext rfl
          have hu : pairB ⟨v.val, by omega⟩ = u := Fin.ext hgt
          rw [hv, hu]
          rcases hcnt with ⟨k, hk, hwc⟩
          exact ⟨k, isShortestDist_symm hk, by rw [walkCount_symm]; exact hwc⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ i : Fin m,
      Fintype.card {D : Finset (Sym2 (Fin (2 * m))) // IsExtremalPair m D (pairA i) (pairB i)} =
      2 ^ m := by
    intro i
    rw [← Nat.card_eq_fintype_card, count_extremal_for_antipodal_pair m (by omega) (pairA i) (pairB i) (hant i)]
    simp only [show m ≠ 2 by omega, ↓reduceIte]
  simp_rw [hterm]
  simp

end PolygonDissectionShortestPaths
