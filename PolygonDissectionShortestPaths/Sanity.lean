module

public import PolygonDissectionShortestPaths
import Mathlib.Tactic.FinCases

@[expose] public section

namespace PolygonDissectionShortestPaths.Sanity

/-!
# Definition Tests and Hypothesis-Satisfiability Witnesses (`PolygonDissectionShortestPaths`)

- Part 1: 30 affirmative and negative tests covering all 15 public definitions in `Challenge.lean`.
- Part 2: 8 canonical hypothesis-satisfiability witnesses covering all 8 conditional compared
  theorems (`count_extremal_dissections_small` is a ground statement with no binders).
-/

/-! ## Part 1: Affirmative and Negative Tests for All 15 Public Definitions -/

theorem isBoundaryAdj_pos :
    IsBoundaryAdj 4 ⟨3, by decide⟩ ⟨0, by decide⟩ := by
  left; right; exact ⟨rfl, rfl⟩

theorem isBoundaryAdj_neg :
    ¬ IsBoundaryAdj 4 ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  unfold IsBoundaryAdj; dsimp; omega

theorem strictlyBetween_pos :
    StrictlyBetween 4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ := by
  left; decide

theorem strictlyBetween_neg :
    ¬ StrictlyBetween 4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ := by
  unfold StrictlyBetween; dsimp; omega

theorem isDiagonalPair_pos :
    IsDiagonalPair 4 ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  refine ⟨by decide, ?_⟩
  unfold IsBoundaryAdj; dsimp; omega

theorem isDiagonalPair_neg :
    ¬ IsDiagonalPair 4 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  rintro ⟨_, hnb⟩
  exact hnb (Or.inl (Or.inl rfl))

theorem pairsCross_pos :
    PairsCross 4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ := by
  left
  exact ⟨Or.inl (by decide), Or.inr ⟨by decide, Or.inl (by decide)⟩⟩

theorem pairsCross_neg :
    ¬ PairsCross 5 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ := by
  unfold PairsCross StrictlyBetween; dsimp; omega

theorem isDiagonal_pos :
    IsDiagonal 4 s(⟨0, by decide⟩, ⟨2, by decide⟩) :=
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl, isDiagonalPair_pos⟩

theorem isDiagonal_neg :
    ¬ IsDiagonal 4 s(⟨0, by decide⟩, ⟨1, by decide⟩) := by
  rintro ⟨u, v, heq, hne, hnb⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnb (Or.inl (Or.inl rfl))
  · exact hnb (Or.inr (Or.inl rfl))

theorem chordsCross_pos :
    ChordsCross 4 s(⟨0, by decide⟩, ⟨2, by decide⟩) s(⟨1, by decide⟩, ⟨3, by decide⟩) :=
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, rfl, rfl, pairsCross_pos⟩

theorem chordsCross_neg :
    ¬ ChordsCross 5 s(⟨0, by decide⟩, ⟨2, by decide⟩) s(⟨0, by decide⟩, ⟨3, by decide⟩) := by
  rintro ⟨a, b, c, d, h1, h2, hpc⟩
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold PairsCross StrictlyBetween at hpc; dsimp at hpc; omega)

theorem isDissection_pos :
    IsDissection 4 {s(⟨0, by decide⟩, ⟨2, by decide⟩)} := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.mem_singleton] at he
    rw [he]; exact isDiagonal_pos
  · intro e1 he1 e2 he2 hcr
    simp only [Finset.mem_singleton] at he1 he2
    rw [he1, he2] at hcr
    rcases hcr with ⟨a, b, c, d, h1, h2, hpc⟩
    rw [Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (unfold PairsCross StrictlyBetween at hpc; dsimp at hpc; omega)

theorem isDissection_neg :
    ¬ IsDissection 4 {s(⟨0, by decide⟩, ⟨2, by decide⟩), s(⟨1, by decide⟩, ⟨3, by decide⟩)} := by
  rintro ⟨_, hnc⟩
  exact hnc _ (by simp) _ (by simp) chordsCross_pos

theorem dissectionAdj_pos :
    DissectionAdj 4 {s(⟨0, by decide⟩, ⟨2, by decide⟩)} ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  Or.inr (by simp)

theorem dissectionAdj_neg :
    ¬ DissectionAdj 4 ∅ ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  rintro (hb | hd)
  · exact isBoundaryAdj_neg hb
  · simp at hd

theorem isWalk_pos :
    IsWalk 4 ∅ 2 ⟨0, by decide⟩ ⟨2, by decide⟩ (fun i : Fin 3 => ⟨i.val, by omega⟩) := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  left; left; left; rfl

theorem isWalk_neg :
    ¬ IsWalk 4 ∅ 1 ⟨0, by decide⟩ ⟨2, by decide⟩
      (fun i : Fin 2 => if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩) := by
  intro hw
  exact dissectionAdj_neg (hw.2.2 0)

theorem isShortestDist_pos :
    IsShortestDist 4 ∅ ⟨0, by decide⟩ ⟨2, by decide⟩ 2 := by
  refine ⟨⟨fun i : Fin 3 => ⟨i.val, by omega⟩, isWalk_pos⟩, fun j hj ⟨p, hp⟩ => ?_⟩
  match j with
  | 0 =>
    have h02 : (⟨0, by decide⟩ : Fin 4) = ⟨2, by decide⟩ := hp.1.symm.trans hp.2.1
    exact absurd h02 (by decide)
  | 1 =>
    have hadj := hp.2.2 0
    have h0 : p (0 : Fin 1).castSucc = ⟨0, by decide⟩ := hp.1
    have h1 : p (0 : Fin 1).succ = ⟨2, by decide⟩ := hp.2.1
    rw [h0, h1] at hadj
    exact dissectionAdj_neg hadj
  | j + 2 => omega

theorem isShortestDist_neg :
    ¬ IsShortestDist 4 ∅ ⟨0, by decide⟩ ⟨2, by decide⟩ 1 := by
  rintro ⟨⟨p, hp⟩, _⟩
  have hadj := hp.2.2 0
  have h0 : p (0 : Fin 1).castSucc = ⟨0, by decide⟩ := hp.1
  have h1 : p (0 : Fin 1).succ = ⟨2, by decide⟩ := hp.2.1
  rw [h0, h1] at hadj
  exact dissectionAdj_neg hadj

private theorem empty_extremal_m2 :
    IsExtremalPair 2 ∅ (vZero (by omega)) (vAntip (by omega)) := by
  exact (extremal_zero_m_iff_buildAltLadder (m := 2) (by omega) ∅).mpr
    ⟨false, fun _ => false, by ext e; unfold buildAltLadder; simp⟩

theorem walkCount_pos :
    walkCount 4 ∅ 2 ⟨0, by decide⟩ ⟨2, by decide⟩ = 2 := by
  rcases empty_extremal_m2.2 with ⟨k, hk, hwc⟩
  have hk2 : k = 2 := isShortestDist_unique hk isShortestDist_pos
  subst hk2
  exact hwc

theorem walkCount_neg :
    walkCount 4 ∅ 1 ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ 1 := by
  intro h
  have h0 : walkCount 4 ∅ 1 ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    unfold walkCount
    have hemp : IsEmpty {p : Fin 2 → Fin 4 // IsWalk 4 ∅ 1 ⟨0, by decide⟩ ⟨2, by decide⟩ p} := by
      refine ⟨fun ⟨p, hp⟩ => ?_⟩
      have hadj := hp.2.2 0
      have h0 : p (0 : Fin 1).castSucc = ⟨0, by decide⟩ := hp.1
      have h1 : p (0 : Fin 1).succ = ⟨2, by decide⟩ := hp.2.1
      rw [h0, h1] at hadj
      exact dissectionAdj_neg hadj
    rw [Nat.card_congr (@Equiv.equivEmpty _ hemp)]
    simp
  omega

theorem hasShortestPathCount_pos :
    HasShortestPathCount 4 ∅ ⟨0, by decide⟩ ⟨2, by decide⟩ 2 :=
  ⟨2, isShortestDist_pos, walkCount_pos⟩

theorem hasShortestPathCount_neg :
    ¬ HasShortestPathCount 4 ∅ ⟨0, by decide⟩ ⟨2, by decide⟩ 1 := by
  rintro ⟨k, hk, hwc⟩
  have hk2 : k = 2 := isShortestDist_unique hk isShortestDist_pos
  subst hk2
  rw [walkCount_pos] at hwc
  omega

theorem isAntipodal_pos :
    IsAntipodal 2 ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  Or.inl rfl

theorem isAntipodal_neg :
    ¬ IsAntipodal 2 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  unfold IsAntipodal; dsimp; omega

theorem isExtremalPair_pos :
    IsExtremalPair 2 ∅ ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  empty_extremal_m2

theorem isExtremalPair_neg :
    ¬ IsExtremalPair 2 ∅ ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro h
  exact isAntipodal_neg (extremal_pair_antipodal 2 le_rfl ∅ _ _ h).1

theorem isExtremalDissection_pos :
    IsExtremalDissection 2 ∅ :=
  ⟨empty_extremal_m2.1, ⟨0, by decide⟩, ⟨2, by decide⟩, empty_extremal_m2.2⟩

theorem isExtremalDissection_neg :
    ¬ IsExtremalDissection 3 ∅ := by
  rintro ⟨hD, u, v, hcnt⟩
  have ⟨hant, _⟩ := extremal_pair_antipodal 3 (by omega) ∅ u v ⟨hD, hcnt⟩
  have hrot_empty : rotDissection (6 - u.val % 6) (∅ : Finset (Sym2 (Fin 6))) = ∅ := by
    unfold rotDissection; simp
  have hu : rotPerm u.val (vZero (by omega)) = u := by
    ext; simp [rotPerm, rotFin, vZero, Nat.mod_eq_of_lt u.isLt]
  have hv : rotPerm u.val (vAntip (by omega)) = v := by
    ext; dsimp [rotPerm, rotFin, vAntip]
    rcases hant with h | h
    · have : 3 + u.val = v.val := by omega
      rw [this, Nat.mod_eq_of_lt v.isLt]
    · have : 3 + u.val = v.val + 6 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hemp_rot : rotDissection u.val (∅ : Finset (Sym2 (Fin 6))) = ∅ := by
    unfold rotDissection; simp
  have h03 : IsExtremalPair 3 ∅ (vZero (by omega)) (vAntip (by omega)) := by
    unfold IsExtremalPair
    rw [← rotDissection_isDissection_iff u.val, ← rotDissection_hasShortestPathCount_iff u.val,
      hemp_rot, hu, hv]
    exact ⟨hD, hcnt⟩
  rcases (extremal_zero_m_iff_buildAltLadder (m := 3) (by omega) ∅).mp h03 with ⟨dir, rungs, heq⟩
  have hmem : (if (0 % 2 == 0) ^^ dir then
      s(arcA 1 (by omega) (by omega), arcB 2 (by omega) (by omega))
    else s(arcA 2 (by omega) (by omega), arcB 1 (by omega) (by omega))) ∈
      buildAltLadder 3 (by omega) dir rungs := by
    unfold buildAltLadder
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    right; exact ⟨⟨0, by omega⟩, rfl⟩
  rw [← heq] at hmem
  exact Finset.notMem_empty _ hmem

/-! ## Part 2: Hypothesis-Satisfiability Witnesses for All 8 Conditional Compared Theorems -/

theorem nonvac_shortest_dist_exists_unique :
    ∃ (n : ℕ) (_ : 3 ≤ n) (D : Finset (Sym2 (Fin n))) (_ : IsDissection n D) (_u _v : Fin n),
      True :=
  ⟨4, by omega, ∅, empty_extremal_m2.1, ⟨0, by decide⟩, ⟨2, by decide⟩, trivial⟩

theorem nonvac_shortest_paths_le_fib :
    ∃ (n : ℕ) (_ : 3 ≤ n) (D : Finset (Sym2 (Fin n))) (_ : IsDissection n D)
      (u v : Fin n) (k : ℕ) (_ : IsShortestDist n D u v k), True :=
  ⟨4, by omega, ∅, empty_extremal_m2.1, ⟨0, by decide⟩, ⟨2, by decide⟩, 2,
    isShortestDist_pos, trivial⟩

theorem nonvac_max_shortest_paths_even :
    ∃ (m : ℕ) (_ : 2 ≤ m), True :=
  ⟨2, le_rfl, trivial⟩

theorem nonvac_max_shortest_paths_odd :
    ∃ (m : ℕ) (_ : 2 ≤ m), True :=
  ⟨2, le_rfl, trivial⟩

theorem nonvac_extremal_pair_antipodal :
    ∃ (m : ℕ) (_ : 2 ≤ m) (D : Finset (Sym2 (Fin (2 * m)))) (u v : Fin (2 * m))
      (_ : IsExtremalPair m D u v), True :=
  ⟨2, le_rfl, ∅, ⟨0, by decide⟩, ⟨2, by decide⟩, empty_extremal_m2, trivial⟩

theorem nonvac_count_extremal_for_antipodal_pair :
    ∃ (m : ℕ) (_ : 2 ≤ m) (u v : Fin (2 * m)) (_ : IsAntipodal m u v), True :=
  ⟨2, le_rfl, ⟨0, by decide⟩, ⟨2, by decide⟩, Or.inl rfl, trivial⟩

theorem nonvac_extremal_pair_unique :
    ∃ (m : ℕ) (_ : 4 ≤ m) (D : Finset (Sym2 (Fin (2 * m))))
      (u v u' v' : Fin (2 * m)) (_ : IsExtremalPair m D u v) (_ : IsExtremalPair m D u' v'),
      True := by
  have h4 : IsExtremalPair 4 (buildAltLadder 4 (by omega) false (fun _ => false))
      (vZero (by omega)) (vAntip (by omega)) :=
    (extremal_zero_m_iff_buildAltLadder (m := 4) (by omega) _).mpr ⟨false, fun _ => false, rfl⟩
  exact ⟨4, le_rfl, buildAltLadder 4 (by omega) false (fun _ => false),
    vZero (by omega), vAntip (by omega), vZero (by omega), vAntip (by omega), h4, h4, trivial⟩

theorem nonvac_count_extremal_dissections_ge_four :
    ∃ (m : ℕ) (_ : 4 ≤ m), True :=
  ⟨4, le_rfl, trivial⟩

end PolygonDissectionShortestPaths.Sanity
