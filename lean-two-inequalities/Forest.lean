module

public import Check
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/- The second inequality on forests with arbitrary links. We use the definitions
and the already checked small cases of Two inequalities, version 2. -/

namespace ForestDeletion

open Finset Function TwoInequalities
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R}

section Extension
open FreeLabel hiding count

/-- Rooting at p, every nonnegative function of its choice contributes at
least its single-row mass. The other rows can be filled from the root out. -/
theorem root_lower (sys : IsSystem G m) (forest : (rowGraph G).IsAcyclic)
    {p : R} (hp : p ∈ A) (f : Option (L p) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    ∑ b, m ⟨p, b⟩ * f (some b) ≤ total G m 0 A (fun x ↦ f (x p)) := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    by_cases hs : ∃ s ∈ A, s ≠ p
    · obtain ⟨s, hs, hsp⟩ := hs
      obtain ⟨l, hlA, hlp, hl⟩ := exists_leaf forest hs hsp
      refine (ih _ (card_erase_lt_of_mem hlA) (mem_erase.mpr ⟨hlp.symm, hp⟩) rfl).trans
        (total_erase_le links_rowGraph sys.nonneg sys.rows sys.load hlA hl (fun x ↦ hf _) ?_)
      intro x o
      rw [update_of_ne hlp.symm]
    · push Not at hs
      obtain rfl : A = {p} := eq_singleton_iff_unique_mem.mpr ⟨hp, hs⟩
      have free : ∀ b, Free G (fun _ ↦ none) (⟨p,b⟩ : Σ r, L r) :=
        fun b s _ a ha ↦ by simp at ha
      rw [total_eq hp, erase_singleton]
      simp only [Pi.zero_apply, zero_mul, zero_add, total_empty, free, ite_true, update_self, le_refl]

/-- Accounting for the excess over one extension, with p the only possible
neighbour of the new row l. -/
theorem extra (sys : IsSystem G m) (forest : (rowGraph G).IsAcyclic)
    {l p : R} (hl : l ∈ A) (hp : p ∈ A.erase l)
    (onlyP : ∀ t ∈ A, (rowGraph G).Adj l t → t = p) :
    count G m 0 (A.erase l) + (2 - link G m p l) ≤ count G m 0 A := by
  let t (b : L p) := ∑ a, conflict G ⟨p,b⟩ ⟨l,a⟩ * m ⟨l,a⟩
  let f (o : Option (L p)) := 1 - o.elim 0 t
  have hf : ∀ o, 0 ≤ f o := by
    rintro (_|b)
    · simp [f]
    · change 0 ≤ 1 - t b
      apply sub_nonneg.mpr
      refine le_trans ?_ (sys.load ⟨p,b⟩)
      rw [Fintype.sum_sigma]
      exact single_le_sum (f := fun i ↦ ∑ a : L i, conflict G ⟨p,b⟩ ⟨i,a⟩ * m ⟨i,a⟩)
        (fun i _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (conflict_nonneg _ _) (sys.nonneg _))
        (mem_univ l)
  have he : ∑ b, m ⟨p,b⟩ * f (some b) = 2 - link G m p l := by
    simp only [f, Option.elim, t, mul_sub, mul_one, sum_sub_distrib, sys.rows, link, mul_sum]
  have h := root_lower sys forest hp f hf
  rw [he] at h
  rw [count_eq_count, count_eq_count, FreeLabel.count_eq hl, Pi.zero_apply, zero_mul, zero_add]
  refine (add_le_add le_rfl h).trans ?_
  simp only [← total_free]
  rw [← total_sum, FreeLabel.count, ← total_add]
  refine total_mono_of_support sys.nonneg fun x hx ↦ ?_
  have hb : ∀ a, ¬ Free G x ⟨l,a⟩ → ∃ b, x p = some b ∧ G.Adj ⟨p,b⟩ ⟨l,a⟩ := by
    intro a ha
    unfold Free at ha
    push Not at ha
    obtain ⟨s, hs, b, hb, hadj⟩ := ha
    have hsA : s ∈ A := by
      by_contra hne
      rw [hx s fun h' ↦ hne (mem_of_mem_erase h')] at hb
      simp at hb
    obtain rfl : s = p := onlyP s hsA (links_rowGraph _ _ hadj hs.symm)
    exact ⟨b, hb, hadj.symm⟩
  cases hxp : x p with
  | none =>
    have hfree : ∀ a, Free G x ⟨l,a⟩ := by
      intro a
      by_contra hne
      obtain ⟨b, hb, -⟩ := hb a hne
      simp [hxp] at hb
    norm_num [f, hfree, sys.rows]
  | some b =>
    change 1 + (1 - t b) ≤ _
    unfold t
    rw [← add_sub_assoc, one_add_one_eq_two, ← sys.rows l,
      ← sum_sub_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    by_cases hf' : Free G x ⟨l,a⟩
    · rw [ite_eq_left hf', mul_one]
      exact sub_le_self _ (mul_nonneg (conflict_nonneg _ _) (sys.nonneg _))
    obtain ⟨c, hc, hadj⟩ := hb a hf'
    obtain rfl : c = b := Option.some_injective _ (hc.symm.trans hxp)
    rw [ite_eq_right hf', mul_zero, conflict, ite_eq_left ⟨(ne_of_mem_erase hp).symm, hadj⟩,
      one_mul, sub_self]
end Extension

/-- Half the double sum counts each conflict link once. -/
noncomputable def E (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (A : Finset R) := (∑ i ∈ A, ∑ j ∈ A, link G m i j) / 2

omit [Fintype R] in
theorem E_erase {l : R} (hl : l ∈ A) :
    E G m A = E G m (A.erase l) + ∑ j ∈ A, link G m l j := by
  have split : ∀ i, ∑ j ∈ A, link G m i j = link G m l i + ∑ j ∈ A.erase l, link G m i j :=
    fun i ↦ by rw [← add_sum_erase _ _ hl, link_symm i l]
  have zero : ∑ i ∈ A.erase l, link G m l i = ∑ j ∈ A, link G m l j := by
    rw [← add_sum_erase _ _ hl, link_self, zero_add]
  unfold E
  rw [← add_sum_erase _ _ hl, sum_congr rfl fun i (_ : i ∈ A.erase l) ↦ split i,
    sum_add_distrib, zero]
  ring

theorem E_le (sys : IsSystem G m) (A : Finset R) : E G m A ≤ (#A : ℝ) := by
  have h : ∑ i ∈ A, ∑ j ∈ A, link G m i j ≤ ∑ _i ∈ A, (2 : ℝ) := by
    refine sum_le_sum fun i _ ↦ le_trans ?_ (sum_link_le sys.nonneg sys.rows sys.load i)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun j _ _ ↦ link_nonneg sys.nonneg i j
  rw [sum_const, nsmul_eq_mul] at h
  unfold E
  linarith

/-- Additive bound for every restriction of a forest. -/
theorem forest_lower (sys : IsSystem G m) (forest : (rowGraph G).IsAcyclic)
    (A : Finset R) : 2 * (#A : ℝ) - E G m A ≤ count G m 0 A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain rfl | ⟨r, hr⟩ := A.eq_empty_or_nonempty
    · simp [E, count_eq_count, FreeLabel.count_empty]
    by_cases hs : ∃ s ∈ A, s ≠ r
    swap
    · push Not at hs
      rw [eq_singleton_iff_unique_mem.mpr ⟨hr,hs⟩, count_eq_count,
        count_eq_of_card_le sys.rows (by simp), matchingSum_singleton]
      norm_num [E, link_self]
    obtain ⟨s, hs, hsr⟩ := hs
    obtain ⟨l, hlA, hlr, hl⟩ := exists_leaf forest hs hsr
    obtain ⟨p,hp,onlyP⟩ : ∃ p ∈ A.erase l, ∀ t ∈ A, (rowGraph G).Adj l t → t = p := by
      by_cases h : ∃ p ∈ A, (rowGraph G).Adj l p
      · obtain ⟨p,hp,hadj⟩ := h
        exact ⟨p, mem_erase.mpr ⟨hadj.ne',hp⟩, fun t ht hlt ↦ hl t ht p hp hlt hadj⟩
      · exact ⟨r, mem_erase.mpr ⟨hlr.symm,hr⟩, fun t ht hlt ↦ (h ⟨t,ht,hlt⟩).elim⟩
    have single : ∑ j ∈ A, link G m l j = link G m p l := by
      rw [link_symm p l, sum_eq_single_of_mem p (mem_of_mem_erase hp)]
      intro j hj hjp
      by_contra hne
      obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
      obtain ⟨h1,h2⟩ := adj_of_conflict_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hb))
      exact hjp (onlyP j hj (links_rowGraph _ _ h2 h1.symm))
    have hc : (#(A.erase l) : ℝ) + 1 = #A := by exact_mod_cast card_erase_add_one hlA
    have h := ih _ (card_erase_lt_of_mem hlA) (A.erase l) rfl
    rw [E_erase hlA, single]
    linarith [extra sys forest hlA hp onlyP]

/-- A sufficient criterion on the deletion counts, without acyclicity. -/
theorem of_linear_bounds (sys : IsSystem G m)
    (lower : ∀ r, 2 * (#(univ.erase r) : ℝ) - E G m (univ.erase r) ≤
      count G m 0 (univ.erase r)) : SecondInequality G m := by
  by_cases small : Fintype.card R ≤ 3
  · exact at_most_four_rows G m sys (by lia)
  let n : ℝ := Fintype.card R
  let u := 2 * n - E G m univ
  let x (r : R) := 2 - ∑ j, link G m r j
  let Z (r : R) := count G m 0 (univ.erase r)
  have hn : 4 ≤ n := by unfold n; exact_mod_cast (show 4 ≤ Fintype.card R by lia)
  have hu : 0 < u := by
    have h := E_le sys univ
    rw [card_univ] at h
    change E G m univ ≤ n at h
    unfold u
    linarith
  have card : ∀ r : R, (#(univ.erase r) : ℝ) + 1 = n := by
    intro r
    unfold n
    rw [← card_univ]
    exact_mod_cast card_erase_add_one (mem_univ r)
  have hZ : ∀ r, 2 ≤ Z r := by
    intro r
    unfold Z
    linarith [lower r, E_le sys (univ.erase r), card r]
  have step : ∀ r, u * (1 / Z r) ≤ 1 + x r / 2 := by
    intro r
    have hx : 0 ≤ x r := sub_nonneg.mpr (sum_link_le sys.nonneg sys.rows sys.load r)
    have h : u ≤ Z r + x r := by
      unfold u Z x
      rw [E_erase (mem_univ r)]
      linarith [lower r, card r]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith [hZ r] : 0 < Z r)]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr (hZ r))]
  refine ⟨fun r ↦ by change 0 < Z r; linarith [hZ r], ?_⟩
  apply le_of_mul_le_mul_left _ hu
  rw [mul_one, mul_sum]
  refine (sum_le_sum fun r _ ↦ step r).trans (le_of_eq ?_)
  simp only [x, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, u, E, n]
  ring

/-- The second inequality for all weighted systems whose row graph is a forest. -/
theorem second_of_forest (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (sys : IsSystem G m) (forest : (rowGraph G).IsAcyclic) : SecondInequality G m :=
  of_linear_bounds sys fun r ↦ forest_lower sys forest (univ.erase r)

#print ForestDeletion.second_of_forest
#print axioms ForestDeletion.forest_lower
#print axioms ForestDeletion.of_linear_bounds
#print axioms ForestDeletion.second_of_forest

end ForestDeletion
