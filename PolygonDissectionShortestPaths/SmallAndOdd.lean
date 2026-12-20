module

public import PolygonDissectionShortestPaths.Defs
public import PolygonDissectionShortestPaths.SeparationAndFibonacci
public import PolygonDissectionShortestPaths.LaddersAndCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace PolygonDissectionShortestPaths

/-!
# Odd-Polygon Maximum and Exact Small Cases `m = 2, 3`

Establishes:
1. `max_shortest_paths_odd` (Theorem (a), odd `n = 2m + 1`): upper bound from Lemma 1 +
   `2k ≤ 2m + 1`, and lower bound by inserting a degree-2 vertex `1` onto edge `(0, 1)` of
   an extremal alternating ladder of the `2m`-gon (adding diagonal `s(0, 2)`).
2. `count_extremal_dissections_small` (Theorem (c), sharp small cases):
   exact count `3` for `m = 2` (the square) and `21` for `m = 3` (the hexagon).
-/

/-! ## Section 1: Odd `n = 2m + 1` Maximum (`M(2m + 1) = F_{m+1}`) -/

/-- Lift vertex `x : Fin (2 * m)` into `Fin (2 * m + 1)` by inserting a new boundary vertex
    at index `1`: `0 ↦ 0` and `x ≥ 1 ↦ x + 1`. -/
private def liftVert {m : ℕ} (x : Fin (2 * m)) : Fin (2 * m + 1) :=
  if x.val = 0 then ⟨0, by omega⟩ else ⟨x.val + 1, by omega⟩

private lemma liftVert_inj {m : ℕ} : Function.Injective (@liftVert m) := by
  intro x y h
  unfold liftVert at h
  apply Fin.ext
  split_ifs at h with hx hy
  · omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega

private lemma liftVert_ne_one {m : ℕ} (x : Fin (2 * m)) :
    liftVert x ≠ ⟨1, by have := x.isLt; omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  unfold liftVert at hv
  by_cases hx : x.val = 0
  · simp only [hx, ↓reduceIte] at hv; omega
  · simp only [hx, ↓reduceIte] at hv; omega

private lemma liftVert_strictlyBetween_iff {m : ℕ} (a b c : Fin (2 * m)) :
    StrictlyBetween (2 * m + 1) (liftVert a) (liftVert b) (liftVert c) ↔
    StrictlyBetween (2 * m) a b c := by
  unfold StrictlyBetween liftVert
  split_ifs <;> (dsimp only; omega)

/-- Lift a dissection `D` of the `2m`-gon into the `(2m + 1)`-gon by mapping every diagonal
    via `liftVert` and adding the chord `s(0, 2)` bridging the inserted vertex `1`. -/
private noncomputable def liftDissection {m : ℕ} (hm : 2 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) : Finset (Sym2 (Fin (2 * m + 1))) := by
  classical
  exact insert s(⟨0, by omega⟩, ⟨2, by omega⟩) (D.image (Sym2.map liftVert))

private lemma liftDissection_isDissection {m : ℕ} (hm : 2 ≤ m)
    {D : Finset (Sym2 (Fin (2 * m)))} (hD : IsDissection (2 * m) D) :
    IsDissection (2 * m + 1) (liftDissection hm D) := by
  classical
  let e0 : Sym2 (Fin (2 * m + 1)) := s(⟨0, by omega⟩, ⟨2, by omega⟩)
  have he0_diag : IsDiagonal (2 * m + 1) e0 := by
    refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, rfl, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · unfold IsBoundaryAdj; dsimp; omega
  have he0_nocross : ∀ u v : Fin (2 * m),
      ¬ ChordsCross (2 * m + 1) e0 s(liftVert u, liftVert v) := by
    rintro u v ⟨a, b, c, d, h1, h2, hcr⟩
    have hpc : PairsCross (2 * m + 1) ⟨0, by omega⟩ ⟨2, by omega⟩ (liftVert u) (liftVert v) := by
      rw [Sym2.eq_iff] at h1 h2
      have hsym1 : ∀ p q r s : Fin (2 * m + 1),
          PairsCross (2 * m + 1) p q r s → PairsCross (2 * m + 1) q p r s := by
        rintro p q r s (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      have hsym2 : ∀ p q r s : Fin (2 * m + 1),
          PairsCross (2 * m + 1) p q r s → PairsCross (2 * m + 1) p q s r := by
        rintro p q r s (h | h)
        · exact Or.inr h
        · exact Or.inl h
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcr
      · exact hsym2 _ _ _ _ hcr
      · exact hsym1 _ _ _ _ hcr
      · exact hsym1 _ _ _ _ (hsym2 _ _ _ _ hcr)
    -- Only vertex strictly between 0 and 2 in Fin (2m+1) is 1, which is not in range liftVert!
    have hbet : ∀ w : Fin (2 * m), ¬ StrictlyBetween (2 * m + 1) ⟨0, by omega⟩ ⟨2, by omega⟩ (liftVert w) := by
      intro w hw
      unfold StrictlyBetween liftVert at hw
      split_ifs at hw <;> dsimp at hw <;> omega
    rcases hpc with ⟨h, _⟩ | ⟨h, _⟩
    · exact hbet u h
    · exact hbet v h
  refine ⟨?_, ?_⟩
  · intro e he
    unfold liftDissection at he
    rcases Finset.mem_insert.mp he with rfl | himg
    · exact he0_diag
    · rcases Finset.mem_image.mp himg with ⟨e', he', rfl⟩
      rcases hD.1 e' he' with ⟨u, v, rfl, hne, hnb⟩
      refine ⟨liftVert u, liftVert v, rfl, fun h => hne (liftVert_inj h), ?_⟩
      intro hbad
      unfold IsBoundaryAdj at hnb hbad
      simp only [not_or, not_and_or] at hnb
      unfold liftVert at hbad
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0 <;>
        (simp only [hu0, hv0, ↓reduceIte] at hbad; omega)
  · intro e1 he1 e2 he2 hcr
    unfold liftDissection at he1 he2
    have hcr_symm : ∀ a b, ChordsCross (2 * m + 1) a b → ChordsCross (2 * m + 1) b a := by
      rintro a b ⟨x, y, z, w, h1, h2, hpc⟩
      refine ⟨z, w, x, y, h2, h1, ?_⟩
      rcases hpc with ⟨h, h'⟩ | ⟨h, h'⟩
      · rcases strictlyBetween_rot_left h h' with ⟨h3, h4⟩
        exact Or.inr ⟨h3, h4⟩
      · rcases strictlyBetween_rot_left h h' with ⟨h3, h4⟩
        exact Or.inl ⟨h4, h3⟩
    rcases Finset.mem_insert.mp he1 with rfl | h1 <;> rcases Finset.mem_insert.mp he2 with rfl | h2
    · rcases hcr with ⟨a, b, c, d, ha, hb, hpc⟩
      rw [Sym2.eq_iff] at ha hb
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (unfold PairsCross StrictlyBetween at hpc; dsimp at hpc; omega)
    · rcases Finset.mem_image.mp h2 with ⟨e', he', rfl⟩
      rcases hD.1 e' he' with ⟨u, v, rfl, _, _⟩
      exact he0_nocross u v hcr
    · rcases Finset.mem_image.mp h1 with ⟨e', he', rfl⟩
      rcases hD.1 e' he' with ⟨u, v, rfl, _, _⟩
      exact he0_nocross u v (hcr_symm _ _ hcr)
    · rcases Finset.mem_image.mp h1 with ⟨e1', he1', rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e2', he2', rfl⟩
      rcases hD.1 e1' he1' with ⟨a, b, rfl, _, _⟩
      rcases hD.1 e2' he2' with ⟨c, d, rfl, _, _⟩
      rcases hcr with ⟨x, y, z, w, hx, hz, hpc⟩
      have hpc' : PairsCross (2 * m + 1) (liftVert a) (liftVert b) (liftVert c) (liftVert d) := by
        change s(liftVert a, liftVert b) = s(x, y) at hx
        change s(liftVert c, liftVert d) = s(z, w) at hz
        rw [Sym2.eq_iff] at hx hz
        have hsym1 : ∀ p q r s : Fin (2 * m + 1),
            PairsCross (2 * m + 1) p q r s → PairsCross (2 * m + 1) q p r s := by
          rintro p q r s (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        have hsym2 : ∀ p q r s : Fin (2 * m + 1),
            PairsCross (2 * m + 1) p q r s → PairsCross (2 * m + 1) p q s r := by
          rintro p q r s (h | h)
          · exact Or.inr h
          · exact Or.inl h
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpc
        · exact hsym2 _ _ _ _ hpc
        · exact hsym1 _ _ _ _ hpc
        · exact hsym1 _ _ _ _ (hsym2 _ _ _ _ hpc)
      unfold PairsCross at hpc'
      simp only [liftVert_strictlyBetween_iff] at hpc'
      exact hD.2 _ he1' _ he2' ⟨a, b, c, d, rfl, rfl, hpc'⟩

private lemma liftDissection_adj_iff {m : ℕ} (hm : 2 ≤ m)
    (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m)) :
    DissectionAdj (2 * m + 1) (liftDissection hm D) (liftVert u) (liftVert v) ↔
    DissectionAdj (2 * m) D u v := by
  classical
  have hmap : s(liftVert u, liftVert v) ∈ D.image (Sym2.map liftVert) ↔ s(u, v) ∈ D := by
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨e, he, heq⟩
      have hinj := Sym2.map.injective (@liftVert_inj m)
      have hm' : Sym2.map liftVert s(u, v) = s(liftVert u, liftVert v) := rfl
      rw [← hm'] at heq
      rwa [hinj heq] at he
    · intro h; exact Finset.mem_image.mpr ⟨s(u, v), h, rfl⟩
  unfold DissectionAdj liftDissection
  rw [Finset.mem_insert, hmap]
  constructor
  · rintro (hb | he0 | hd)
    · left
      by_contra hnb
      unfold IsBoundaryAdj at hb hnb
      simp only [not_or, not_and_or] at hnb
      unfold liftVert at hb
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0 <;>
        (simp only [hu0, hv0, ↓reduceIte] at hb; omega)
    · left
      rw [Sym2.eq_iff] at he0
      by_contra hnb
      unfold IsBoundaryAdj at hnb
      simp only [not_or, not_and_or] at hnb
      rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        unfold liftVert at hv1 hv2
        by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0 <;>
          (simp only [hu0, hv0, ↓reduceIte] at hv1 hv2; omega)
      · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        unfold liftVert at hv1 hv2
        by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0 <;>
          (simp only [hu0, hv0, ↓reduceIte] at hv1 hv2; omega)
    · exact Or.inr hd
  · rintro (hb | hd)
    · by_cases h01 : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
      · right; left
        rw [Sym2.eq_iff]
        rcases h01 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · left; constructor <;> (apply Fin.ext; unfold liftVert; simp [hu, hv])
        · right; constructor <;> (apply Fin.ext; unfold liftVert; simp [hu, hv])
      · left
        unfold IsBoundaryAdj at hb ⊢
        simp only [not_or, not_and_or] at h01
        rcases hb with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩)
        · left; left
          have hu0 : u.val ≠ 0 := by omega
          have hv0 : v.val ≠ 0 := by omega
          unfold liftVert; simp only [hu0, hv0, ↓reduceIte]; omega
        · left; right
          have hu0 : u.val ≠ 0 := by omega
          unfold liftVert; simp only [hu0, h2, ↓reduceIte]; exact ⟨by omega, trivial⟩
        · right; left
          have hu0 : u.val ≠ 0 := by omega
          have hv0 : v.val ≠ 0 := by omega
          unfold liftVert; simp only [hu0, hv0, ↓reduceIte]; omega
        · right; right
          have hv0 : v.val ≠ 0 := by omega
          unfold liftVert; simp only [h2, hv0, ↓reduceIte]; exact ⟨by omega, trivial⟩
    · exact Or.inr (Or.inr hd)

private def oddLevel (m : ℕ) (x : Fin (2 * m + 1)) : ℕ :=
  if x.val = 0 then 0
  else if x.val = 1 then 1
  else if x.val ≤ m + 1 then x.val - 1
  else 2 * m + 1 - x.val

private lemma oddLevel_liftVert {m : ℕ} (x : Fin (2 * m)) :
    oddLevel m (liftVert x) = level m x := by
  unfold oddLevel liftVert level
  split_ifs <;> dsimp at * <;> omega

theorem max_shortest_paths_odd (m : ℕ) (hm : 2 ≤ m) :
    (∀ (D : Finset (Sym2 (Fin (2 * m + 1)))) (u v : Fin (2 * m + 1)) (s : ℕ),
      IsDissection (2 * m + 1) D → HasShortestPathCount (2 * m + 1) D u v s →
        s ≤ Nat.fib (m + 1)) ∧
    (∃ (D : Finset (Sym2 (Fin (2 * m + 1)))) (u v : Fin (2 * m + 1)),
      IsDissection (2 * m + 1) D ∧ HasShortestPathCount (2 * m + 1) D u v (Nat.fib (m + 1))) := by
  classical
  constructor
  · intro D u v s hD ⟨k, hk, hs⟩
    rcases shortest_dist_exists_unique (2 * m + 1) (by omega) D hD u v with ⟨k', hk', hk2m, huniq⟩
    have hkk' : k = k' := huniq k hk
    subst hkk'
    have hle := shortest_paths_le_fib (2 * m + 1) (by omega) D hD u v k hk
    have hmono : Nat.fib (k + 1) ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
    omega
  · -- Lower bound: lift the rung-free extremal alternating ladder D0 of the 2m-gon!
    let D0 := buildAltLadder m hm false (fun _ => false)
    have hD0_ext : IsExtremalPair m D0 (vZero (by omega)) (vAntip (by omega)) :=
      (extremal_zero_m_iff_buildAltLadder hm D0).mpr ⟨false, fun _ => false, rfl⟩
    have hD0_dis : IsDissection (2 * m) D0 := hD0_ext.1
    have hD0_short : IsShortestDist (2 * m) D0 (vZero (by omega)) (vAntip (by omega)) m :=
      (extremal_pair_antipodal m hm D0 _ _ hD0_ext).2
    have hD0_lad : ∀ e ∈ D0, IsLadderEdge m (by omega) e :=
      (isShortestDist_zero_m_iff_ladder hm hD0_dis).mp hD0_short
    have hD0_cnt : walkCount (2 * m) D0 m (vZero (by omega)) (vAntip (by omega)) = Nat.fib (m + 1) := by
      rcases hD0_ext.2 with ⟨k, hk, hcnt⟩
      have hkm : k = m := isShortestDist_unique hk hD0_short
      rw [hkm] at hcnt
      exact hcnt
    let D1 := liftDissection hm D0
    let u1 : Fin (2 * m + 1) := liftVert (vZero (by omega))
    let v1 : Fin (2 * m + 1) := liftVert (vAntip (by omega))
    have hD1_dis : IsDissection (2 * m + 1) D1 := liftDissection_isDissection hm hD0_dis
    -- Step bound for oddLevel in G(D1), plus vertex 1 only connects to {0, 2} (oddLevel 0 and 1)!
    have hstep_odd : ∀ x y : Fin (2 * m + 1), DissectionAdj (2 * m + 1) D1 x y →
        oddLevel m y ≤ oddLevel m x + 1 := by
      intro x y hxy
      rcases hxy with hb | hd
      · unfold IsBoundaryAdj at hb
        unfold oddLevel
        split_ifs <;> omega
      · unfold D1 liftDissection at hd
        rcases Finset.mem_insert.mp hd with he0 | himg
        · rw [Sym2.eq_iff] at he0
          rcases he0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold oddLevel; split_ifs <;> dsimp at * <;> omega)
        · rcases Finset.mem_image.mp himg with ⟨e, he, heq⟩
          rcases hD0_lad e he with ⟨i, j, hi1, him, hj1, hjm, hdiff, rfl⟩
          change s(liftVert (arcA i (by omega) (by omega)), liftVert (arcB j hj1 hjm)) = s(x, y) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [oddLevel_liftVert, oddLevel_liftVert, level_arcA, level_arcB]; omega
          · rw [oddLevel_liftVert, oddLevel_liftVert, level_arcB, level_arcA]; omega
    have hwalk_odd_le : ∀ (j : ℕ) (x : Fin (2 * m + 1)) (p : Fin (j + 1) → Fin (2 * m + 1)),
        IsWalk (2 * m + 1) D1 j u1 x p → oddLevel m x ≤ j := by
      intro j
      induction j with
      | zero =>
        intro x p hp
        have hx : x = u1 := hp.2.1.symm.trans hp.1
        rw [hx]; dsimp [u1]; rw [oddLevel_liftVert, level_vZero]
      | succ j ih =>
        intro x p hp
        have hpre := walk_prefix hp (Fin.last j).castSucc
        have hlast := hstep_odd _ _ (hp.2.2 (Fin.last j))
        have hind := ih (p (Fin.last j).castSucc) _ hpre
        have hpx : p (Fin.last j).succ = x := hp.2.1
        rw [hpx] at hlast
        omega
    -- Every neighbor of vertex 1 in G(D1) is 0 or 2 (oddLevel ≤ 1)!
    have hone_adj : ∀ w : Fin (2 * m + 1),
        DissectionAdj (2 * m + 1) D1 ⟨1, by omega⟩ w → w.val = 0 ∨ w.val = 2 := by
      intro w hw
      rcases hw with hb | hd
      · unfold IsBoundaryAdj at hb; dsimp at hb; omega
      · exfalso
        unfold D1 liftDissection at hd
        rcases Finset.mem_insert.mp hd with he0 | himg
        · rw [Sym2.eq_iff] at he0
          rcases he0 with ⟨h, _⟩ | ⟨h, _⟩ <;> (have := congrArg Fin.val h; dsimp at this; omega)
        · rcases Finset.mem_image.mp himg with ⟨e, he, heq⟩
          rcases hD0_dis.1 e he with ⟨a, b, rfl, _, _⟩
          change s(liftVert a, liftVert b) = s(⟨1, by omega⟩, w) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact liftVert_ne_one a h
          · exact liftVert_ne_one b h
    -- Hence NO walk of length m from u1 to v1 in G(D1) ever visits vertex 1!
    have hno_one : ∀ (p : Fin (m + 1) → Fin (2 * m + 1)),
        IsWalk (2 * m + 1) D1 m u1 v1 p → ∀ i : Fin (m + 1), p i ≠ ⟨1, by omega⟩ := by
      intro p hp i hpi
      -- oddLevel along p must satisfy oddLevel (p t) = t for all t!
      have hlev_eq : ∀ t : Fin (m + 1), oddLevel m (p t) = t.val := by
        intro t
        have h1 : oddLevel m (p t) ≤ t.val := hwalk_odd_le t.val (p t) _ (walk_prefix hp t)
        have h2 : ∀ s : ℕ, ∀ (a b : Fin (2 * m + 1)) (q : Fin (s + 1) → Fin (2 * m + 1)),
            IsWalk (2 * m + 1) D1 s a b q → oddLevel m b ≤ oddLevel m a + s := by
          intro s
          induction s with
          | zero =>
            intro a b q hq
            have : a = b := hq.1.symm.trans hq.2.1; subst this; omega
          | succ s ihs =>
            intro a b q hq
            have hst := hstep_odd _ _ (hq.2.2 (Fin.last s))
            have hpre := ihs a _ _ (walk_prefix hq (Fin.last s).castSucc)
            have hqb : q (Fin.last s).succ = b := hq.2.1
            rw [hqb] at hst; omega
        have hsuf := h2 (m - t.val) (p t) v1 _ (walk_suffix hp t)
        have hlv1 : oddLevel m v1 = m := by dsimp [v1]; rw [oddLevel_liftVert, level_vAntip]
        rw [hlv1] at hsuf
        omega
      have hi_val : i.val = 1 := by
        have := hlev_eq i; rw [hpi] at this
        have h1 : oddLevel m ⟨1, by omega⟩ = 1 := by simp [oddLevel]
        omega
      -- Next vertex p (i + 1) must have oddLevel = 2, yet is adjacent to vertex 1 so has val ∈ {0, 2} (oddLevel ≤ 1)!
      have hi_lt : i.val < m := by omega
      have hnext_adj : DissectionAdj (2 * m + 1) D1 ⟨1, by omega⟩ (p ⟨i.val + 1, by omega⟩) := by
        have hstep := hp.2.2 ⟨i.val, hi_lt⟩
        have hcast : (⟨i.val, hi_lt⟩ : Fin m).castSucc = i := Fin.ext rfl
        rw [hcast, hpi] at hstep
        exact hstep
      have hnext_val := hone_adj _ hnext_adj
      have hnext_lev : oddLevel m (p ⟨i.val + 1, by omega⟩) = 2 := by
        have := hlev_eq ⟨i.val + 1, by omega⟩; dsimp at this; omega
      unfold oddLevel at hnext_lev
      rcases hnext_val with h0 | h2
      · simp [h0] at hnext_lev
      · simp [h2, show 1 ≤ m by omega] at hnext_lev
    -- Exact shortest distance m and walk bijection with G(D0)!
    have hD1_short : IsShortestDist (2 * m + 1) D1 u1 v1 m := by
      refine ⟨?_, fun j hj ⟨p, hp⟩ => ?_⟩
      · rcases hD0_short.1 with ⟨p, hp⟩
        refine ⟨fun i => liftVert (p i), ?_, ?_, fun i => ?_⟩
        · dsimp [u1]; rw [hp.1]
        · dsimp [v1]; rw [hp.2.1]
        · rw [liftDissection_adj_iff hm D0]; exact hp.2.2 i
      · have hle := hwalk_odd_le j v1 p hp
        have hlv1 : oddLevel m v1 = m := by dsimp [v1]; rw [oddLevel_liftVert, level_vAntip]
        omega
    let ewalk : {p : Fin (m + 1) → Fin (2 * m) // IsWalk (2 * m) D0 m (vZero (by omega)) (vAntip (by omega)) p} ≃
        {p : Fin (m + 1) → Fin (2 * m + 1) // IsWalk (2 * m + 1) D1 m u1 v1 p} :=
      Equiv.ofBijective
        (fun ⟨p, hp⟩ => ⟨fun i => liftVert (p i), by
          refine ⟨by dsimp [u1]; rw [hp.1], by dsimp [v1]; rw [hp.2.1], fun i => ?_⟩
          rw [liftDissection_adj_iff hm D0]; exact hp.2.2 i⟩)
        ⟨by
          rintro ⟨p1, _⟩ ⟨p2, _⟩ h
          apply Subtype.ext; funext i
          exact liftVert_inj (congrFun (congrArg Subtype.val h) i),
         by
          rintro ⟨q, hq⟩
          have hsurj : ∀ i : Fin (m + 1), ∃ x : Fin (2 * m), liftVert x = q i := by
            intro i
            have hne1 := hno_one q hq i
            by_cases h0 : (q i).val = 0
            · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [liftVert, h0])⟩
            · have hge2 : 2 ≤ (q i).val := by
                have hne : (q i).val ≠ 1 := fun h => hne1 (Fin.ext h)
                omega
              exact ⟨⟨(q i).val - 1, by omega⟩, Fin.ext (by
                unfold liftVert
                have hne0 : (q i).val - 1 ≠ 0 := by omega
                simp [hne0]; omega)⟩
          choose p hp_eq using hsurj
          refine ⟨⟨p, ?_, ?_, fun i => ?_⟩, Subtype.ext (funext hp_eq)⟩
          · exact liftVert_inj ((hp_eq 0).trans hq.1)
          · exact liftVert_inj ((hp_eq (Fin.last m)).trans hq.2.1)
          · rw [← liftDissection_adj_iff hm D0, hp_eq, hp_eq]
            exact hq.2.2 i⟩
    refine ⟨D1, u1, v1, hD1_dis, m, hD1_short, ?_⟩
    unfold walkCount
    rw [← Nat.card_congr ewalk]
    exact hD0_cnt

/-! ## Section 2: Sharp Small Cases `m = 2` (`3`) and `m = 3` (`21`) -/

private lemma count_extremal_m2 :
    Nat.card {D : Finset (Sym2 (Fin 4)) // IsExtremalDissection 2 D} = 3 := by
  classical
  let d0 : Finset (Sym2 (Fin 4)) := ∅
  let d1 : Finset (Sym2 (Fin 4)) := {s(⟨0, by decide⟩, ⟨2, by decide⟩)}
  let d2 : Finset (Sym2 (Fin 4)) := {s(⟨1, by decide⟩, ⟨3, by decide⟩)}
  have hmem0 : IsExtremalDissection 2 d0 := by
    have h := (extremal_zero_m_iff_buildAltLadder (m := 2) (by omega) d0).mpr
      ⟨false, fun _ => false, by ext e; unfold buildAltLadder; simp [d0]⟩
    exact ⟨h.1, vZero (by omega), vAntip (by omega), h.2⟩
  have hmem2 : IsExtremalDissection 2 d2 := by
    have h := (extremal_zero_m_iff_buildAltLadder (m := 2) (by omega) d2).mpr
      ⟨false, fun _ => true, by
        ext e; unfold buildAltLadder
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, d2]
        constructor
        · intro he; left; exact ⟨0, by rw [he]; rfl⟩
        · rintro (⟨i, _, rfl⟩ | ⟨j, _⟩)
          · fin_cases i; rfl
          · exact Fin.elim0 j⟩
    exact ⟨h.1, vZero (by omega), vAntip (by omega), h.2⟩
  have hmem1 : IsExtremalDissection 2 d1 := by
    have h2 : IsExtremalPair 2 d2 (vZero (by omega)) (vAntip (by omega)) :=
      (extremal_zero_m_iff_buildAltLadder (m := 2) (by omega) d2).mpr
        ⟨false, fun _ => true, by
          ext e; unfold buildAltLadder
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, d2]
          constructor
          · intro he; left; exact ⟨0, by rw [he]; rfl⟩
          · rintro (⟨i, _, rfl⟩ | ⟨j, _⟩)
            · fin_cases i; rfl
            · exact Fin.elim0 j⟩
    have hrot : rotDissection 1 d2 = d1 := by
      ext e
      unfold rotDissection d1 d2
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, rfl⟩
        have h1 : rotPerm 1 (⟨1, by decide⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
        have h3 : rotPerm 1 (⟨3, by decide⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
        change s(rotPerm 1 ⟨1, by decide⟩, rotPerm 1 ⟨3, by decide⟩) = s(⟨0, by decide⟩, ⟨2, by decide⟩)
        rw [h1, h3, Sym2.eq_swap]
      · rintro rfl
        refine ⟨s(⟨1, by decide⟩, ⟨3, by decide⟩), rfl, ?_⟩
        have h1 : rotPerm 1 (⟨1, by decide⟩ : Fin 4) = ⟨2, by decide⟩ := rfl
        have h3 : rotPerm 1 (⟨3, by decide⟩ : Fin 4) = ⟨0, by decide⟩ := rfl
        change s(rotPerm 1 ⟨1, by decide⟩, rotPerm 1 ⟨3, by decide⟩) = s(⟨0, by decide⟩, ⟨2, by decide⟩)
        rw [h1, h3, Sym2.eq_swap]
    refine ⟨?_, rotPerm 1 (vZero (by omega)), rotPerm 1 (vAntip (by omega)), ?_⟩
    · rw [← hrot, rotDissection_isDissection_iff]; exact h2.1
    · rw [← hrot, rotDissection_hasShortestPathCount_iff]; exact h2.2
  have honly : ∀ D : Finset (Sym2 (Fin 4)), IsExtremalDissection 2 D → D = d0 ∨ D = d1 ∨ D = d2 := by
    intro D ⟨hD, _⟩
    have hsub : D ⊆ {s(⟨0, by decide⟩, ⟨2, by decide⟩), s(⟨1, by decide⟩, ⟨3, by decide⟩)} := by
      intro e he
      rcases hD.1 e he with ⟨u, v, rfl, hne, hnb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases u <;> fin_cases v <;>
        first | exact False.elim (hne rfl)
              | exact False.elim (hnb (by unfold IsBoundaryAdj; dsimp; omega))
              | (left; rfl) | (left; exact Sym2.eq_swap)
              | (right; rfl) | (right; exact Sym2.eq_swap)
    have hnotboth : ¬ (s(⟨0, by decide⟩, ⟨2, by decide⟩) ∈ D ∧ s(⟨1, by decide⟩, ⟨3, by decide⟩) ∈ D) := by
      rintro ⟨ha, hb⟩
      exact hD.2 _ ha _ hb ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩,
        rfl, rfl, Or.inl ⟨by unfold StrictlyBetween; dsimp; omega, by unfold StrictlyBetween; dsimp; omega⟩⟩
    by_cases h1 : s(⟨0, by decide⟩, ⟨2, by decide⟩) ∈ D
    · right; left; ext e; simp only [d1, Finset.mem_singleton]
      constructor
      · intro he
        have := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · exact False.elim (hnotboth ⟨h1, he⟩)
      · rintro rfl; exact h1
    · by_cases h2 : s(⟨1, by decide⟩, ⟨3, by decide⟩) ∈ D
      · right; right; ext e; simp only [d2, Finset.mem_singleton]
        constructor
        · intro he
          have := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact False.elim (h1 he)
          · rfl
        · rintro rfl; exact h2
      · left; ext e; simp only [d0, Finset.notMem_empty, iff_false]
        intro he
        have := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact h1 he
        · exact h2 he
  have hS : (Finset.univ.filter fun D : Finset (Sym2 (Fin 4)) => IsExtremalDissection 2 D) =
      {d0, d1, d2} := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨honly D, by rintro (rfl | rfl | rfl); exacts [hmem0, hmem1, hmem2]⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hS]
  have h01 : d0 ≠ d1 := by intro h; have : s(⟨0, by decide⟩, ⟨2, by decide⟩) ∈ d0 := by rw [h]; simp [d1]
                           simp [d0] at this
  have h02 : d0 ≠ d2 := by intro h; have : s(⟨1, by decide⟩, ⟨3, by decide⟩) ∈ d0 := by rw [h]; simp [d2]
                           simp [d0] at this
  have h12 : d1 ≠ d2 := by
    intro h
    have : s(⟨0, by decide⟩, ⟨2, by decide⟩) ∈ d2 := by rw [← h]; simp [d1]
    simp only [d2, Finset.mem_singleton, Sym2.eq_iff] at this
    rcases this with ⟨h', _⟩ | ⟨h', _⟩ <;> (have := congrArg Fin.val h'; dsimp at this; omega)
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma count_extremal_m3 :
    Nat.card {D : Finset (Sym2 (Fin 6)) // IsExtremalDissection 3 D} = 21 := by
  classical
  -- Explicitly enumerate the three 8-element extremal sets E0 (pair 0,3), E1 (pair 1,4), E2 (pair 2,5)
  let mk0 (p : Bool × (Fin 2 → Bool)) : Finset (Sym2 (Fin 6)) := buildAltLadder 3 (by omega) p.1 p.2
  let E0 : Finset (Finset (Sym2 (Fin 6))) := Finset.univ.image mk0
  let E1 : Finset (Finset (Sym2 (Fin 6))) := E0.image (rotDissection 1)
  let E2 : Finset (Finset (Sym2 (Fin 6))) := E0.image (rotDissection 2)
  have hE0_iff : ∀ D : Finset (Sym2 (Fin 6)),
      D ∈ E0 ↔ IsExtremalPair 3 D ⟨0, by decide⟩ ⟨3, by decide⟩ := by
    intro D
    have h0 : (⟨0, by decide⟩ : Fin 6) = vZero (m := 3) (by omega) := rfl
    have h3 : (⟨3, by decide⟩ : Fin 6) = vAntip (m := 3) (by omega) := rfl
    rw [h0, h3, extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) D]
    simp only [E0, mk0, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨d, r, rfl⟩; exact ⟨d, r, rfl⟩
    · rintro ⟨d, r, rfl⟩; exact ⟨d, r, rfl⟩
  have hE1_iff : ∀ D : Finset (Sym2 (Fin 6)),
      D ∈ E1 ↔ IsExtremalPair 3 D ⟨1, by decide⟩ ⟨4, by decide⟩ := by
    intro D
    simp only [E1, Finset.mem_image, hE0_iff]
    constructor
    · rintro ⟨D0, hD0, rfl⟩
      unfold IsExtremalPair at hD0 ⊢
      have h0 : rotPerm 1 (⟨0, by decide⟩ : Fin 6) = ⟨1, by decide⟩ := rfl
      have h3 : rotPerm 1 (⟨3, by decide⟩ : Fin 6) = ⟨4, by decide⟩ := rfl
      rw [← h0, ← h3, rotDissection_isDissection_iff, rotDissection_hasShortestPathCount_iff]
      exact hD0
    · intro hD
      refine ⟨(rotDissectionEquiv 1).symm D, ?_, (rotDissectionEquiv 1).apply_symm_apply D⟩
      unfold IsExtremalPair at hD ⊢
      have h0 : rotPerm 1 (⟨0, by decide⟩ : Fin 6) = ⟨1, by decide⟩ := rfl
      have h3 : rotPerm 1 (⟨3, by decide⟩ : Fin 6) = ⟨4, by decide⟩ := rfl
      have hrt : rotDissection 1 ((rotDissectionEquiv 1).symm D) = D :=
        (rotDissectionEquiv 1).apply_symm_apply D
      rw [← rotDissection_isDissection_iff 1,
          ← rotDissection_hasShortestPathCount_iff 1 _ ⟨0, by decide⟩ ⟨3, by decide⟩,
          hrt, h0, h3]
      exact hD
  have hE2_iff : ∀ D : Finset (Sym2 (Fin 6)),
      D ∈ E2 ↔ IsExtremalPair 3 D ⟨2, by decide⟩ ⟨5, by decide⟩ := by
    intro D
    simp only [E2, Finset.mem_image, hE0_iff]
    constructor
    · rintro ⟨D0, hD0, rfl⟩
      unfold IsExtremalPair at hD0 ⊢
      have h0 : rotPerm 2 (⟨0, by decide⟩ : Fin 6) = ⟨2, by decide⟩ := rfl
      have h3 : rotPerm 2 (⟨3, by decide⟩ : Fin 6) = ⟨5, by decide⟩ := rfl
      rw [← h0, ← h3, rotDissection_isDissection_iff, rotDissection_hasShortestPathCount_iff]
      exact hD0
    · intro hD
      refine ⟨(rotDissectionEquiv 2).symm D, ?_, (rotDissectionEquiv 2).apply_symm_apply D⟩
      unfold IsExtremalPair at hD ⊢
      have h0 : rotPerm 2 (⟨0, by decide⟩ : Fin 6) = ⟨2, by decide⟩ := rfl
      have h3 : rotPerm 2 (⟨3, by decide⟩ : Fin 6) = ⟨5, by decide⟩ := rfl
      have hrt : rotDissection 2 ((rotDissectionEquiv 2).symm D) = D :=
        (rotDissectionEquiv 2).apply_symm_apply D
      rw [← rotDissection_isDissection_iff 2,
          ← rotDissection_hasShortestPathCount_iff 2 _ ⟨0, by decide⟩ ⟨3, by decide⟩,
          hrt, h0, h3]
      exact hD
  have hall_iff : ∀ D : Finset (Sym2 (Fin 6)),
      IsExtremalDissection 3 D ↔ D ∈ (E0 ∪ E1 ∪ E2) := by
    intro D
    simp only [Finset.mem_union, hE0_iff, hE1_iff, hE2_iff]
    constructor
    · rintro ⟨hD, u, v, hcnt⟩
      have ⟨hant, _⟩ := extremal_pair_antipodal 3 (by omega) D u v ⟨hD, hcnt⟩
      have hsym : ∀ a b, HasShortestPathCount 6 D a b (Nat.fib 4) →
          HasShortestPathCount 6 D b a (Nat.fib 4) := by
        rintro a b ⟨k, hk, hwc⟩
        exact ⟨k, isShortestDist_symm hk, by rw [walkCount_symm]; exact hwc⟩
      unfold IsAntipodal at hant
      fin_cases u <;> fin_cases v <;>
        (try (dsimp at hant; omega))
      · left; left; exact ⟨hD, hcnt⟩
      · left; right; exact ⟨hD, hcnt⟩
      · right; exact ⟨hD, hcnt⟩
      · left; left; exact ⟨hD, hsym _ _ hcnt⟩
      · left; right; exact ⟨hD, hsym _ _ hcnt⟩
      · right; exact ⟨hD, hsym _ _ hcnt⟩
    · rintro ((⟨hD, h⟩ | ⟨hD, h⟩) | ⟨hD, h⟩)
      · exact ⟨hD, ⟨0, by decide⟩, ⟨3, by decide⟩, h⟩
      · exact ⟨hD, ⟨1, by decide⟩, ⟨4, by decide⟩, h⟩
      · exact ⟨hD, ⟨2, by decide⟩, ⟨5, by decide⟩, h⟩
  -- Compute exact cardinalities via inclusion-exclusion on E0, E1, E2!
  -- Each Ei has card 8
  have hE0_card : E0.card = 8 := by
    have hinj : Function.Injective mk0 := by
      rintro ⟨d1, r1⟩ ⟨d2, r2⟩ h
      have ⟨hd, hr⟩ := buildAltLadder_inj_ge_three (m := 3) le_rfl h
      exact Prod.ext hd hr
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hinj1 : Function.Injective (rotDissection (n := 6) 1) := (rotDissectionEquiv 1).injective
  have hinj2 : Function.Injective (rotDissection (n := 6) 2) := (rotDissectionEquiv 2).injective
  have hE1_card : E1.card = 8 := by
    rw [Finset.card_image_of_injective _ hinj1, hE0_card]
  have hE2_card : E2.card = 8 := by
    rw [Finset.card_image_of_injective _ hinj2, hE0_card]
  -- Pairwise intersections: E0 ∩ E1 = {{s(2, 5)}}, E1 ∩ E2 = {{s(0, 3)}}, E0 ∩ E2 = {{s(1, 4)}}!
  have hdiag_mem : ∀ D : Finset (Sym2 (Fin 6)),
      D ∈ E0 →
      (D ∈ E1 ↔ D = {s(⟨2, by decide⟩, ⟨5, by decide⟩)}) ∧
      (D ∈ E2 ↔ D = {s(⟨1, by decide⟩, ⟨4, by decide⟩)}) := by
    intro D hD0
    have hD0_pair := (hE0_iff D).mp hD0
    have hno_edge : ∀ (x y : Fin 6), IsExtremalPair 3 D x y →
        ∀ w, s(x, w) ∉ D ∧ s(y, w) ∉ D := by
      intro x y hxy w
      have ⟨hant, hsh⟩ := extremal_pair_antipodal 3 (by omega) D x y hxy
      have h1 : ∀ z o : Fin 6, IsAntipodal 3 z o → IsShortestDist 6 D z o 3 → s(z, w) ∉ D := by
        intro z o hz_ant hz_sh hw
        have hrot_z : rotPerm z.val (vZero (m := 3) (by omega)) = z := by
          ext; simp [rotPerm, rotFin, vZero, Nat.mod_eq_of_lt z.isLt]
        have hrot_o : rotPerm z.val (vAntip (m := 3) (by omega)) = o := by
          ext; dsimp [rotPerm, rotFin, vAntip]
          rcases hz_ant with h | h
          · have : 3 + z.val = o.val := by omega
            rw [this, Nat.mod_eq_of_lt o.isLt]
          · have : 3 + z.val = o.val + 6 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt o.isLt]
        let D' := (rotDissectionEquiv z.val).symm D
        have hrt : rotDissection z.val D' = D := (rotDissectionEquiv z.val).apply_symm_apply D
        have hD'_dis : IsDissection 6 D' := by
          rw [← rotDissection_isDissection_iff z.val, hrt]; exact hxy.1
        have hD'_sh : IsShortestDist 6 D' (vZero (m := 3) (by omega)) (vAntip (m := 3) (by omega)) 3 := by
          rw [← rotDissection_shortestDist_iff z.val, hrt, hrot_z, hrot_o]; exact hz_sh
        have hlad := (isShortestDist_zero_m_iff_ladder (m := 3) (by omega) hD'_dis).mp hD'_sh
        have hmem' : s(vZero (m := 3) (by omega), (rotPerm z.val).symm w) ∈ D' := by
          rw [← mem_rotDissection_iff z.val, hrt, hrot_z, (rotPerm z.val).apply_symm_apply]; exact hw
        rcases hlad _ hmem' with ⟨i, j, hi1, him, hj1, hjm, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨hb, _⟩
        · have := congrArg Fin.val ha; dsimp [vZero, arcA] at this; omega
        · have := congrArg Fin.val hb; dsimp [vZero, arcB] at this; omega
      have hant_sym : IsAntipodal 3 y x := by
        rcases hant with h | h; exact Or.inr h; exact Or.inl h
      exact ⟨h1 x y hant hsh, h1 y x hant_sym (isShortestDist_symm hsh)⟩
    -- Notice: if D ∈ E0, then D = buildAltLadder 3 _ dir rungs for some dir, rungs!
    rcases (extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) D).mp hD0_pair with ⟨dir, rungs, rfl⟩
    -- Build explicit edge-membership facts for the 4 possible edges of buildAltLadder 3
    have hE_eq : ∀ (d : Bool) (r0 r1 : Bool),
        buildAltLadder 3 (by omega) d (fun i => if i.val = 0 then r0 else r1) =
        (if r0 then {s(⟨1, by decide⟩, ⟨5, by decide⟩)} else ∅) ∪
        (if r1 then {s(⟨2, by decide⟩, ⟨4, by decide⟩)} else ∅) ∪
        (if d then {s(⟨2, by decide⟩, ⟨5, by decide⟩)} else {s(⟨1, by decide⟩, ⟨4, by decide⟩)}) := by
      intro d r0 r1
      ext e
      unfold buildAltLadder
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
        · fin_cases i
          · left; left
            have hr0 : r0 = true := by simpa using hi
            simp only [hr0, ↓reduceIte, Finset.mem_singleton]; rfl
          · left; right
            have hr1 : r1 = true := by simpa using hi
            simp only [hr1, ↓reduceIte, Finset.mem_singleton]; rfl
        · fin_cases j; right
          cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] <;> rfl
      · intro h
        rcases h with (h0 | h1) | h2
        · left; cases r0
          · simp at h0
          · simp only [↓reduceIte, Finset.mem_singleton] at h0
            exact ⟨⟨0, by decide⟩, rfl, h0.symm⟩
        · left; cases r1
          · simp at h1
          · simp only [↓reduceIte, Finset.mem_singleton] at h1
            exact ⟨⟨1, by decide⟩, rfl, h1.symm⟩
        · right; refine ⟨⟨0, by decide⟩, ?_⟩
          cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at h2 ⊢ <;>
            exact h2.symm
    have hrungs : rungs = (fun i : Fin 2 => if i.val = 0 then rungs 0 else rungs 1) := by
      funext i; fin_cases i <;> rfl
    have hD_eq : buildAltLadder 3 (by omega) dir rungs =
        (if rungs 0 then {s(⟨1, by decide⟩, ⟨5, by decide⟩)} else ∅) ∪
        (if rungs 1 then {s(⟨2, by decide⟩, ⟨4, by decide⟩)} else ∅) ∪
        (if dir then {s(⟨2, by decide⟩, ⟨5, by decide⟩)} else {s(⟨1, by decide⟩, ⟨4, by decide⟩)}) := by
      conv_lhs => rw [hrungs]
      exact hE_eq dir (rungs 0) (rungs 1)
    rw [hD_eq] at hno_edge ⊢
    constructor
    · -- D ∈ E1 ↔ D = {s(2, 5)}
      constructor
      · intro hD1
        have h14 := hno_edge ⟨1, by decide⟩ ⟨4, by decide⟩ ((hE1_iff _).mp hD1)
        have hnot15 := (h14 ⟨5, by decide⟩).1
        have hnot42 := (h14 ⟨2, by decide⟩).2
        have hnot14 := (h14 ⟨4, by decide⟩).1
        cases hr0 : rungs 0 <;> cases hr1 : rungs 1 <;> cases hd : dir <;>
          simp only [hr0, hr1, hd, Bool.false_eq_true, ↓reduceIte, Finset.empty_union,
            Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hnot15 hnot42 hnot14 ⊢
        all_goals first
          | (exfalso; apply hnot14; simp; done)
          | (exfalso; apply hnot15; simp; done)
          | (exfalso; apply hnot42; simp [Sym2.eq_swap])
      · intro heq
        rw [heq, hE1_iff]
        -- {s(2, 5)} = rotDissection 1 {s(1, 4)} and {s(1, 4)} ∈ E0!
        have hrot : rotDissection 1 (buildAltLadder 3 (by omega) false (fun _ => false)) =
            {s(⟨2, by decide⟩, ⟨5, by decide⟩)} := by
          have hb := hE_eq false false false
          have hfun : (fun _ : Fin 2 => false) = (fun i : Fin 2 => if i.val = 0 then false else false) := by
            funext i; simp
          rw [hfun, hb]
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union]
          ext e; unfold rotDissection
          simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl, rfl⟩; rfl
          · rintro rfl; exact ⟨s(⟨1, by decide⟩, ⟨4, by decide⟩), rfl, rfl⟩
        rw [← hrot]
        have h0_pair : IsExtremalPair 3 (buildAltLadder 3 (by omega) false (fun _ => false))
            ⟨0, by decide⟩ ⟨3, by decide⟩ :=
          (extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) _).mpr ⟨false, fun _ => false, rfl⟩
        unfold IsExtremalPair at h0_pair ⊢
        have h0 : rotPerm 1 (⟨0, by decide⟩ : Fin 6) = ⟨1, by decide⟩ := rfl
        have h3 : rotPerm 1 (⟨3, by decide⟩ : Fin 6) = ⟨4, by decide⟩ := rfl
        rw [← h0, ← h3, rotDissection_isDissection_iff, rotDissection_hasShortestPathCount_iff]
        exact h0_pair
    · -- D ∈ E2 ↔ D = {s(1, 4)}
      constructor
      · intro hD2
        have h25 := hno_edge ⟨2, by decide⟩ ⟨5, by decide⟩ ((hE2_iff _).mp hD2)
        have hnot24 := (h25 ⟨4, by decide⟩).1
        have hnot51 := (h25 ⟨1, by decide⟩).2
        have hnot25 := (h25 ⟨5, by decide⟩).1
        cases hr0 : rungs 0 <;> cases hr1 : rungs 1 <;> cases hd : dir <;>
          simp only [hr0, hr1, hd, Bool.false_eq_true, ↓reduceIte, Finset.empty_union,
            Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hnot24 hnot51 hnot25 ⊢
        all_goals first
          | (exfalso; apply hnot25; simp; done)
          | (exfalso; apply hnot24; simp; done)
          | (exfalso; apply hnot51; simp [Sym2.eq_swap])
      · intro heq
        rw [heq, hE2_iff]
        have hrot : rotDissection 2 (buildAltLadder 3 (by omega) true (fun _ => false)) =
            {s(⟨1, by decide⟩, ⟨4, by decide⟩)} := by
          have hb := hE_eq true false false
          have hfun : (fun _ : Fin 2 => false) = (fun i : Fin 2 => if i.val = 0 then false else false) := by
            funext i; simp
          rw [hfun, hb]
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union]
          ext e; unfold rotDissection
          simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl, rfl⟩
            change s(rotPerm 2 ⟨2, by decide⟩, rotPerm 2 ⟨5, by decide⟩) = s(⟨1, by decide⟩, ⟨4, by decide⟩)
            have h2 : rotPerm 2 (⟨2, by decide⟩ : Fin 6) = ⟨4, by decide⟩ := rfl
            have h5 : rotPerm 2 (⟨5, by decide⟩ : Fin 6) = ⟨1, by decide⟩ := rfl
            rw [h2, h5, Sym2.eq_swap]
          · rintro rfl
            refine ⟨s(⟨2, by decide⟩, ⟨5, by decide⟩), rfl, ?_⟩
            change s(rotPerm 2 ⟨2, by decide⟩, rotPerm 2 ⟨5, by decide⟩) = s(⟨1, by decide⟩, ⟨4, by decide⟩)
            have h2 : rotPerm 2 (⟨2, by decide⟩ : Fin 6) = ⟨4, by decide⟩ := rfl
            have h5 : rotPerm 2 (⟨5, by decide⟩ : Fin 6) = ⟨1, by decide⟩ := rfl
            rw [h2, h5, Sym2.eq_swap]
        rw [← hrot]
        have h0_pair : IsExtremalPair 3 (buildAltLadder 3 (by omega) true (fun _ => false))
            ⟨0, by decide⟩ ⟨3, by decide⟩ :=
          (extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) _).mpr ⟨true, fun _ => false, rfl⟩
        unfold IsExtremalPair at h0_pair ⊢
        have h0 : rotPerm 2 (⟨0, by decide⟩ : Fin 6) = ⟨2, by decide⟩ := rfl
        have h3 : rotPerm 2 (⟨3, by decide⟩ : Fin 6) = ⟨5, by decide⟩ := rfl
        rw [← h0, ← h3, rotDissection_isDissection_iff, rotDissection_hasShortestPathCount_iff]
        exact h0_pair
  -- Now compute (E0 ∩ E1), (E0 ∩ E2), (E1 ∩ E2), and (E0 ∩ E1 ∩ E2)!
  have h25_in_E0 : ({s(⟨2, by decide⟩, ⟨5, by decide⟩)} : Finset (Sym2 (Fin 6))) ∈ E0 := by
    rw [hE0_iff]
    have h0_pair := (extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) _).mpr
      ⟨true, fun _ => false, rfl⟩
    have heq : buildAltLadder 3 (by omega) true (fun _ => false) =
        {s(⟨2, by decide⟩, ⟨5, by decide⟩)} := by
      ext e; unfold buildAltLadder
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Bool.false_eq_true, false_and, exists_false, false_or]
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    rwa [heq] at h0_pair
  have h14_in_E0 : ({s(⟨1, by decide⟩, ⟨4, by decide⟩)} : Finset (Sym2 (Fin 6))) ∈ E0 := by
    rw [hE0_iff]
    have h0_pair := (extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) _).mpr
      ⟨false, fun _ => false, rfl⟩
    have heq : buildAltLadder 3 (by omega) false (fun _ => false) =
        {s(⟨1, by decide⟩, ⟨4, by decide⟩)} := by
      ext e; unfold buildAltLadder
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Bool.false_eq_true, false_and, exists_false, false_or]
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    rwa [heq] at h0_pair
  have h01 : E0 ∩ E1 = {{s(⟨2, by decide⟩, ⟨5, by decide⟩)}} := by
    ext D; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩; exact (hdiag_mem D h0).1.mp h1
    · rintro rfl; exact ⟨h25_in_E0, (hdiag_mem _ h25_in_E0).1.mpr rfl⟩
  have h02 : E0 ∩ E2 = {{s(⟨1, by decide⟩, ⟨4, by decide⟩)}} := by
    ext D; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h2⟩; exact (hdiag_mem D h0).2.mp h2
    · rintro rfl; exact ⟨h14_in_E0, (hdiag_mem _ h14_in_E0).2.mpr rfl⟩
  have h12 : E1 ∩ E2 = {{s(⟨0, by decide⟩, ⟨3, by decide⟩)}} := by
    -- E1 ∩ E2 is the image of E0 ∩ E1 under rotDissection 1!
    have hE2_eq : E2 = E1.image (rotDissection 1) := by
      have hcomp : ∀ x : Fin 6, rotPerm 1 (rotPerm 1 x) = rotPerm 2 x := by
        intro x; fin_cases x <;> rfl
      have hfn : (rotPerm (n := 6) 1 : Fin 6 → Fin 6) ∘ (rotPerm (n := 6) 1) = rotPerm (n := 6) 2 :=
        funext hcomp
      have hcomp_d : ∀ D0 : Finset (Sym2 (Fin 6)), rotDissection 1 (rotDissection 1 D0) = rotDissection 2 D0 := by
        intro D0; ext e; unfold rotDissection; simp only [Finset.mem_image]
        constructor
        · rintro ⟨e', ⟨e'', he'', rfl⟩, rfl⟩
          exact ⟨e'', he'', by rw [Sym2.map_map, hfn]⟩
        · rintro ⟨e'', he'', rfl⟩
          exact ⟨Sym2.map (rotPerm 1) e'', ⟨e'', he'', rfl⟩, by rw [Sym2.map_map, hfn]⟩
      ext D; simp only [E2, E1, Finset.mem_image]
      constructor
      · rintro ⟨D0, hD0, rfl⟩
        exact ⟨rotDissection 1 D0, ⟨D0, hD0, rfl⟩, hcomp_d D0⟩
      · rintro ⟨D1, ⟨D0, hD0, rfl⟩, rfl⟩
        exact ⟨D0, hD0, (hcomp_d D0).symm⟩
    have hrot25 : rotDissection 1 ({s(⟨2, by decide⟩, ⟨5, by decide⟩)} : Finset (Sym2 (Fin 6))) =
        {s(⟨0, by decide⟩, ⟨3, by decide⟩)} := by
      ext e; unfold rotDissection
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, rfl⟩
        change s(rotPerm 1 ⟨2, by decide⟩, rotPerm 1 ⟨5, by decide⟩) = s(⟨0, by decide⟩, ⟨3, by decide⟩)
        have h2 : rotPerm 1 (⟨2, by decide⟩ : Fin 6) = ⟨3, by decide⟩ := rfl
        have h5 : rotPerm 1 (⟨5, by decide⟩ : Fin 6) = ⟨0, by decide⟩ := rfl
        rw [h2, h5, Sym2.eq_swap]
      · rintro rfl
        refine ⟨s(⟨2, by decide⟩, ⟨5, by decide⟩), rfl, ?_⟩
        change s(rotPerm 1 ⟨2, by decide⟩, rotPerm 1 ⟨5, by decide⟩) = s(⟨0, by decide⟩, ⟨3, by decide⟩)
        have h2 : rotPerm 1 (⟨2, by decide⟩ : Fin 6) = ⟨3, by decide⟩ := rfl
        have h5 : rotPerm 1 (⟨5, by decide⟩ : Fin 6) = ⟨0, by decide⟩ := rfl
        rw [h2, h5, Sym2.eq_swap]
    ext D
    simp only [Finset.mem_inter, Finset.mem_singleton, hE2_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨D0, hD0, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨D1, hD1, heq⟩
      have hD01 : D1 = D0 := hinj1 heq
      subst D1
      have h01_mem : D0 ∈ E0 ∩ E1 := Finset.mem_inter.mpr ⟨hD0, hD1⟩
      rw [h01, Finset.mem_singleton] at h01_mem
      rw [h01_mem, hrot25]
    · rintro rfl
      rw [← hrot25]
      have hmem : ({s(⟨2, by decide⟩, ⟨5, by decide⟩)} : Finset (Sym2 (Fin 6))) ∈ E0 ∩ E1 := by
        rw [h01]; simp
      rcases Finset.mem_inter.mp hmem with ⟨h0, h1⟩
      exact ⟨Finset.mem_image.mpr ⟨_, h0, rfl⟩, Finset.mem_image.mpr ⟨_, h1, rfl⟩⟩
  have h14_ne_25 : ({s(⟨1, by decide⟩, ⟨4, by decide⟩)} : Finset (Sym2 (Fin 6))) ≠
      {s(⟨2, by decide⟩, ⟨5, by decide⟩)} := by
    intro h
    have hmem : s(⟨1, by decide⟩, ⟨4, by decide⟩) ∈ ({s(⟨2, by decide⟩, ⟨5, by decide⟩)} : Finset (Sym2 (Fin 6))) := by
      rw [← h]; simp
    simp only [Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (have := congrArg Fin.val h1; dsimp at this; omega)
  have h012 : (E0 ∪ E1) ∩ E2 = {{s(⟨1, by decide⟩, ⟨4, by decide⟩)}, {s(⟨0, by decide⟩, ⟨3, by decide⟩)}} := by
    rw [Finset.union_inter_distrib_right, h02, h12]
    rfl
  have h14_ne_03 : ({s(⟨1, by decide⟩, ⟨4, by decide⟩)} : Finset (Sym2 (Fin 6))) ≠
      {s(⟨0, by decide⟩, ⟨3, by decide⟩)} := by
    intro h
    have hmem : s(⟨1, by decide⟩, ⟨4, by decide⟩) ∈ ({s(⟨0, by decide⟩, ⟨3, by decide⟩)} : Finset (Sym2 (Fin 6))) := by
      rw [← h]; simp
    simp only [Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (have := congrArg Fin.val h1; dsimp at this; omega)
  have hcard01 : (E0 ∪ E1).card = 15 := by
    have hu := Finset.card_union_add_card_inter E0 E1
    rw [hE0_card, hE1_card, h01, Finset.card_singleton] at hu
    omega
  have hcard012 : (E0 ∪ E1 ∪ E2).card = 21 := by
    have hu := Finset.card_union_add_card_inter (E0 ∪ E1) E2
    rw [hcard01, hE2_card, h012, Finset.card_pair h14_ne_03] at hu
    omega
  have hS : (Finset.univ.filter fun D : Finset (Sym2 (Fin 6)) => IsExtremalDissection 3 D) =
      E0 ∪ E1 ∪ E2 := by
    ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hall_iff D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hS]
  exact hcard012

theorem count_extremal_dissections_small :
    Nat.card {D : Finset (Sym2 (Fin 4)) // IsExtremalDissection 2 D} = 3 ∧
    Nat.card {D : Finset (Sym2 (Fin 6)) // IsExtremalDissection 3 D} = 21 :=
  ⟨count_extremal_m2, count_extremal_m3⟩

end PolygonDissectionShortestPaths
