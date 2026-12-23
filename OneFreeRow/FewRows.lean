module

public import OneFreeRow.Components
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OneFreeRow.ThreeRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Components with two or three rows

The bound for three rows, for two or three rows among many. For two rows we add a third one without
conflicts.
-/

@[expose] public section

namespace OneFreeRow.Rows

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R] {S : Rows R V}
  {K : R → V → R → V → Prop} {A : Finset R} {u : V → ℝ}

/-- The mass of the conflicts between the rows `r` and `s`. -/
noncomputable def link (S : Rows R V) (K : R → V → R → V → Prop) (r s : R) : ℝ :=
  ∑ v, S.m r v * S.nbr K r v s

section

variable (hK : ∀ {r v s w}, K r v s w → K s w r v) (hne : ∀ {r v s w}, K r v s w → r ≠ s)

omit [Fintype R] [DecidableEq R] in
include hK in
private theorem nbr_eq (r : R) (v : V) (s : R) :
    ∑ w, S.m s w * (1 - free K s w r v) = S.nbr K r v s :=
  sum_congr rfl fun w _ ↦ by rw [free_comm hK]

omit [Fintype R] [DecidableEq R] in
include hK in
private theorem link_comm (r s : R) : S.link K r s = S.link K s r := by
  simp only [link, nbr, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ by rw [free_comm hK]; ring

omit [Fintype R] [DecidableEq R] in
include hne in
private theorem link_self (r : R) : S.link K r r = 0 := by
  refine sum_eq_zero fun v _ ↦ mul_eq_zero_of_right _ (sum_eq_zero fun w _ ↦ ?_)
  rw [free, ite_eq_right fun h ↦ hne h rfl, sub_self, mul_zero]

omit [Fintype R] [Fintype V] [DecidableEq R] in
private theorem one_sub_free_mem (r : R) (v : V) (s : R) (w : V) :
    0 ≤ 1 - free K r v s w ∧ 1 - free K r v s w ≤ 1 :=
  ⟨sub_nonneg.mpr (free_le_one _ _ _ _), by linarith [free_nonneg (K := K) r v s w]⟩

include hK hne

/-- The bound for three rows. -/
private theorem Valid.two_rpow_le_total_three (h : S.Valid K A) (hg : ∀ r v, S.g r v = 1)
    (hu : ∑ v, u v = 1) (hA : #A = 3) :
    (2 : ℝ) ^ (#A - ∑ r ∈ A, S.deficit r - (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2)
      ≤ total K A (S.density A u) := by
  classical
  let e : Fin 3 ≃ A := (A.equivFinOfCardEq hA).symm
  have hsum : ∀ f : R → ℝ, ∑ r ∈ A, f r = f (e 0) + f (e 1) + f (e 2) := fun f ↦ by
    rw [← sum_coe_sort A f, ← e.sum_comp, Fin.sum_univ_three]
  let T : Triple V :=
    { m₁ := S.m (e 0)
      m₂ := S.m (e 1)
      m₃ := S.m (e 2)
      c₁ := fun y z ↦ 1 - free K (e 1) y (e 2) z
      c₂ := fun z x ↦ 1 - free K (e 0) x (e 2) z
      c₃ := fun x y ↦ 1 - free K (e 0) x (e 1) y }
  have hbudget : ∀ i v, S.nbr K (e i) v (e 0) + S.nbr K (e i) v (e 1) + S.nbr K (e i) v (e 2)
      ≤ 1 := by
    intro i v
    have h1 := h.budget (e i) (e i).2 v
    rw [hsum fun s ↦ S.nbr K (e i) v s] at h1
    linarith [h.ρ_nonneg (e i) v]
  have hT : T.Valid := by
    refine ⟨⟨h.m_nonneg _, fun y z ↦ (one_sub_free_mem _ _ _ _).1,
      fun y z ↦ (one_sub_free_mem _ _ _ _).2, fun x ↦ ?_, h.mass_le _⟩,
      ⟨h.m_nonneg _, fun z x ↦ (one_sub_free_mem _ _ _ _).1,
      fun z x ↦ (one_sub_free_mem _ _ _ _).2, fun y ↦ ?_, h.mass_le _⟩,
      ⟨h.m_nonneg _, fun x y ↦ (one_sub_free_mem _ _ _ _).1,
      fun x y ↦ (one_sub_free_mem _ _ _ _).2, fun z ↦ ?_, h.mass_le _⟩⟩
    · have h1 : T.next x = S.nbr K (e 0) x (e 1) := rfl
      have h2 : T.prev x = S.nbr K (e 0) x (e 2) := rfl
      rw [h1, h2]
      linarith [hbudget 0 x, h.nbr_nonneg (e 0) x (e 0)]
    · have h1 : T.rot.next y = S.nbr K (e 1) y (e 2) := rfl
      have h2 : T.rot.prev y = S.nbr K (e 1) y (e 0) := nbr_eq hK _ _ _
      rw [h1, h2]
      linarith [hbudget 1 y, h.nbr_nonneg (e 1) y (e 1)]
    · have h1 : T.rot.rot.next z = S.nbr K (e 2) z (e 0) := nbr_eq hK _ _ _
      have h2 : T.rot.rot.prev z = S.nbr K (e 2) z (e 1) := nbr_eq hK _ _ _
      rw [h1, h2]
      linarith [hbudget 2 z, h.nbr_nonneg (e 2) z (e 2)]
  have hcount : T.count = total K A (S.density A u) := by
    have h1 := total_eq_sum (K := K) e hu fun r v ↦ S.m r v * S.g r v
    refine Eq.trans ?_ h1.symm
    let e₃ : (Fin 3 → V) ≃ V × V × V :=
      { toFun := fun f ↦ (f 0, f 1, f 2)
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl }
    rw [← e₃.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    have hind : ∀ (f : Fin 3 → V) {_ : Decidable (∀ i j, ¬ K (e i) (f i) (e j) (f j))},
        (if ∀ i j, ¬ K (e i) (f i) (e j) (f j) then (1 : ℝ) else 0)
        = free K (e 0) (f 0) (e 1) (f 1) * free K (e 1) (f 1) (e 2) (f 2)
          * free K (e 0) (f 0) (e 2) (f 2) := by
      intro f _
      by_cases h01 : K (e 0) (f 0) (e 1) (f 1)
      · rw [ite_eq_right fun h ↦ h 0 1 h01, free, ite_eq_left h01]; ring
      by_cases h12 : K (e 1) (f 1) (e 2) (f 2)
      · rw [ite_eq_right fun h ↦ h 1 2 h12, free, free, ite_eq_left h12]; ring
      by_cases h02 : K (e 0) (f 0) (e 2) (f 2)
      · rw [ite_eq_right fun h ↦ h 0 2 h02, free, free, free, ite_eq_left h02]; ring
      rw [free, free, free, ite_eq_right h01, ite_eq_right h12, ite_eq_right h02, ite_eq_left]
      · norm_num
      · intro i j hij
        fin_cases i <;> fin_cases j
        exacts [hne hij rfl, h01 hij, h02 hij, h01 (hK hij), hne hij rfl, h12 hij, h02 (hK hij),
          h12 (hK hij), hne hij rfl]
    rw [hind, Fin.prod_univ_three]
    simp only [hg]
    change S.m (e 0) x * S.m (e 1) y * S.m (e 2) z * ((1 - (1 - free K (e 0) x (e 1) y))
        * (1 - (1 - free K (e 1) y (e 2) z)) * (1 - (1 - free K (e 0) x (e 2) z)))
      = S.m (e 0) x * 1 * (S.m (e 1) y * 1) * (S.m (e 2) z * 1)
        * (free K (e 0) x (e 1) y * free K (e 1) y (e 2) z * free K (e 0) x (e 2) z)
    ring
  have hsize : T.size = ∑ r ∈ A, ∑ v, S.m r v := by rw [hsum fun r ↦ ∑ v, S.m r v]; rfl
  have hconf : T.conflicts = (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2 := by
    have h1 : T.edge = S.link K (e 0) (e 1) := rfl
    have h2 : T.rot.edge = S.link K (e 1) (e 2) := rfl
    have h3 : T.rot.rot.edge = S.link K (e 2) (e 0) :=
      sum_congr rfl fun z _ ↦ congrArg (S.m (e 2) z * ·) (nbr_eq hK _ _ _)
    rw [Triple.conflicts, h1, h2, h3]
    simp only [hsum, link_self hne]
    rw [link_comm (K := K) hK (e 1) (e 0), link_comm (K := K) hK (e 2) (e 1),
      link_comm (K := K) hK (e 0) (e 2)]
    ring
  have hdef : ∑ r ∈ A, ∑ v, S.m r v = 2 * #A + ∑ r ∈ A, S.a r - ∑ r ∈ A, S.deficit r := by
    simp only [deficit, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have ha : 0 ≤ ∑ r ∈ A, S.a r := sum_nonneg fun r _ ↦ h.a_nonneg r
  have hle := h.sum_deficit_le
  rw [hA] at hdef ⊢
  push_cast at hdef ⊢
  rw [← hcount]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (hT.two_rpow_le_count (by rw [hsize, hdef]; linarith))
  rw [hsize, hconf, hdef]
  linarith

/-- The bound for two rows. -/
private theorem Valid.two_rpow_le_total_two (h : S.Valid K A) (hg : ∀ r v, S.g r v = 1)
    (hu0 : ∀ v, 0 ≤ u v) (hu : ∑ v, u v = 1) (hA : #A = 2) :
    (2 : ℝ) ^ (#A - ∑ r ∈ A, S.deficit r - (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2)
      ≤ total K A (S.density A u) := by
  classical
  let e : Fin 2 ≃ A := (A.equivFinOfCardEq hA).symm
  have hsum : ∀ f : R → ℝ, ∑ r ∈ A, f r = f (e 0) + f (e 1) := fun f ↦ by
    rw [← sum_coe_sort A f, ← e.sum_comp, Fin.sum_univ_two]
  -- The third row has mass `2` and no conflicts.
  let T : Triple V :=
    { m₁ := S.m (e 0)
      m₂ := S.m (e 1)
      m₃ := fun z ↦ 2 * u z
      c₁ := fun _ _ ↦ 0
      c₂ := fun _ _ ↦ 0
      c₃ := fun x y ↦ 1 - free K (e 0) x (e 1) y }
  have hbudget : ∀ i v, S.nbr K (e i) v (e 0) + S.nbr K (e i) v (e 1) ≤ 1 := by
    intro i v
    have h1 := h.budget (e i) (e i).2 v
    rw [hsum fun s ↦ S.nbr K (e i) v s] at h1
    linarith [h.ρ_nonneg (e i) v]
  have hzero : ∀ f : V → ℝ, ∑ v, f v * 0 = 0 := fun f ↦ by simp
  have hmass : ∑ z, 2 * u z = 2 := by rw [← mul_sum, hu, mul_one]
  have hT : T.Valid := by
    refine ⟨⟨h.m_nonneg _, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one, fun x ↦ ?_, h.mass_le _⟩,
      ⟨h.m_nonneg _, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one, fun y ↦ ?_, h.mass_le _⟩,
      ⟨fun z ↦ mul_nonneg two_pos.le (hu0 z), fun x y ↦ (one_sub_free_mem _ _ _ _).1,
      fun x y ↦ (one_sub_free_mem _ _ _ _).2, fun z ↦ ?_, hmass.le⟩⟩
    · have h1 : T.next x = S.nbr K (e 0) x (e 1) := rfl
      have h2 : T.prev x = 0 := hzero _
      rw [h1, h2]
      linarith [hbudget 0 x, h.nbr_nonneg (e 0) x (e 0)]
    · have h1 : T.rot.next y = 0 := hzero _
      have h2 : T.rot.prev y = S.nbr K (e 1) y (e 0) := nbr_eq hK _ _ _
      rw [h1, h2]
      linarith [hbudget 1 y, h.nbr_nonneg (e 1) y (e 1)]
    · have h1 : T.rot.rot.next z = 0 := hzero _
      have h2 : T.rot.rot.prev z = 0 := hzero _
      rw [h1, h2]
      norm_num
  have hcount : T.count = 2 * total K A (S.density A u) := by
    have h1 := total_eq_sum (K := K) e hu fun r v ↦ S.m r v * S.g r v
    refine Eq.trans ?_ (congrArg (2 * ·) h1.symm)
    rw [← (finTwoArrowEquiv V).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have hind : ∀ (f : Fin 2 → V) {_ : Decidable (∀ i j, ¬ K (e i) (f i) (e j) (f j))},
        (if ∀ i j, ¬ K (e i) (f i) (e j) (f j) then (1 : ℝ) else 0)
        = free K (e 0) (f 0) (e 1) (f 1) := by
      intro f _
      by_cases h01 : K (e 0) (f 0) (e 1) (f 1)
      · rw [ite_eq_right fun h ↦ h 0 1 h01, free, ite_eq_left h01]
      rw [free, ite_eq_right h01, ite_eq_left]
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [hne hij rfl, h01 hij, h01 (hK hij), hne hij rfl]
    rw [hind, Fin.prod_univ_two]
    simp only [hg]
    change ∑ z, S.m (e 0) x * S.m (e 1) y * (2 * u z)
        * ((1 - (1 - free K (e 0) x (e 1) y)) * (1 - 0) * (1 - 0))
      = 2 * (S.m (e 0) x * 1 * (S.m (e 1) y * 1) * free K (e 0) x (e 1) y)
    rw [← sum_mul, ← mul_sum, hmass]
    ring
  have hsize : T.size = ∑ r ∈ A, ∑ v, S.m r v + 2 := by
    rw [hsum fun r ↦ ∑ v, S.m r v]
    exact congrArg (_ + ·) hmass
  have hconf : T.conflicts = (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2 := by
    have h1 : T.edge = S.link K (e 0) (e 1) := rfl
    have h2 : T.rot.edge = 0 :=
      sum_eq_zero fun y _ ↦ mul_eq_zero_of_right _ (hzero _)
    have h3 : T.rot.rot.edge = 0 :=
      sum_eq_zero fun z _ ↦ mul_eq_zero_of_right _ (hzero _)
    rw [Triple.conflicts, h1, h2, h3]
    simp only [hsum, link_self hne]
    rw [link_comm (K := K) hK (e 1) (e 0)]
    ring
  have hdef : ∑ r ∈ A, ∑ v, S.m r v = 2 * #A + ∑ r ∈ A, S.a r - ∑ r ∈ A, S.deficit r := by
    simp only [deficit, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have ha : 0 ≤ ∑ r ∈ A, S.a r := sum_nonneg fun r _ ↦ h.a_nonneg r
  have hle := h.sum_deficit_le
  rw [hA] at hdef ⊢
  push_cast at hdef ⊢
  have key := hT.two_rpow_le_count (by rw [hsize, hdef]; linarith)
  rw [hcount, hsize, hconf, hdef] at key
  refine le_of_mul_le_mul_left (le_trans ?_ key) two_pos
  calc 2 * (2 : ℝ) ^ (2 - ∑ r ∈ A, S.deficit r - (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2)
      = 2 ^ (1 + (2 - ∑ r ∈ A, S.deficit r - (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2)) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- **Two or three rows after deletions.** -/
theorem Valid.two_rpow_le_total (h : S.Valid K A) (hg : ∀ r v, S.g r v = 1)
    (hu0 : ∀ v, 0 ≤ u v) (hu : ∑ v, u v = 1) (hA : #A = 2 ∨ #A = 3) :
    (2 : ℝ) ^ (#A - ∑ r ∈ A, S.deficit r - (∑ r ∈ A, ∑ s ∈ A, S.link K r s) / 2)
      ≤ total K A (S.density A u) := by
  rcases hA with hA | hA
  · exact h.two_rpow_le_total_two hK hne hg hu0 hu hA
  · exact h.two_rpow_le_total_three hK hne hg hu hA

end

end OneFreeRow.Rows
