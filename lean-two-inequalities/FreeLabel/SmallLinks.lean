module

public import FreeLabel.BlockVariance
public import FreeLabel.TwoLinks
public import TwoInequalities.OnePartner
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Free labels, small link masses

Let the link masses `e` satisfy the condition (6.10), with the numbers `x`. For every `n` there is a
system in which every label has all its partners in one row and whose link masses tend to `e` as `n`
grows. So the inequality (6.4) holds for the matching sums of `e`, and then for every system with
these link masses.

In the system, row `b` has for every row `c` a part of mass `share b c`, divided into `n + 1` equal
labels. A label of this part is in conflict with `width b c` of the `n + 1` labels of the part of
row `c` that belongs to `b`.
-/

@[expose] public section

namespace FreeLabel

open Finset Filter Topology TwoInequalities
open scoped Classical

/-! ### A system with given parts -/

section Parts

variable {R : Type*} {n : ℕ}

/-- The label `i` of the part of `b` for `c` and the label `j` of the part of `c` for `b` are in
conflict if `i + j` is smaller than the width. -/
def partGraph (width : R → R → ℕ) (symm : ∀ b c, width b c = width c b) :
    SimpleGraph (Σ _ : R, Option (R × Fin (n + 1))) where
  Adj u v := u.1 ≠ v.1 ∧ ∃ i j, u.2 = some (v.1, i) ∧ v.2 = some (u.1, j) ∧
    (i + j).val < width u.1 v.1
  symm := ⟨fun u v ⟨h, i, j, hi, hj, hw⟩ ↦
    ⟨h.symm, j, i, hj, hi, by rwa [show j + i = i + j from add_comm j i, symm v.1 u.1]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable [Fintype R] {width : R → R → ℕ} {share : R → R → ℝ}
  {symm : ∀ b c, width b c = width c b}

/-- The masses of the labels. The label `none` has the rest of the mass. -/
noncomputable def partMass (share : R → R → ℝ) : (Σ _ : R, Option (R × Fin (n + 1))) → ℝ
  | ⟨b, none⟩ => 2 - ∑ c, share b c
  | ⟨b, some (c, _)⟩ => share b c / (n + 1)

theorem partMass_nonneg (h0 : ∀ b c, 0 ≤ share b c) (h2 : ∀ b, ∑ c, share b c ≤ 2)
    (v : Σ _ : R, Option (R × Fin (n + 1))) : 0 ≤ partMass share v := by
  obtain ⟨b, _ | ⟨c, i⟩⟩ := v
  · exact sub_nonneg.mpr (h2 b)
  · exact div_nonneg (h0 b c) (by positivity)

theorem sum_partMass (b : R) :
    ∑ a : Option (R × Fin (n + 1)), partMass share ⟨b, a⟩ = 2 := by
  have h : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_option, Fintype.sum_prod_type, partMass, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ h]
  ring

omit [Fintype R] in
theorem sum_lt_width {k : ℕ} (hk : k ≤ n + 1) (i : Fin (n + 1)) (y : ℝ) :
    ∑ j : Fin (n + 1), (if (i + j).val < k then y else 0) = k * y := by
  refine (Equiv.sum_comp (Equiv.addLeft i) fun j : Fin (n + 1) ↦ if j.val < k then y else 0).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then y else 0), ← sum_filter, sum_const,
    nsmul_eq_mul, show (range (n + 1)).filter (· < k) = range k by ext; simp; lia, card_range]

/-- The partners of a label in the row `c`. -/
theorem sum_partners (hw : ∀ b c, width b c ≤ n + 1) {b c : R} (hbc : b ≠ c)
    (a : Option (R × Fin (n + 1))) :
    ∑ a', conflict (partGraph width symm) ⟨b, a⟩ ⟨c, a'⟩ * partMass share ⟨c, a'⟩ =
      a.elim 0 fun p ↦ if p.1 = c then width b c * (share c b / (n + 1)) else 0 := by
  obtain _ | ⟨d, i⟩ := a
  · refine sum_eq_zero fun a' _ ↦ ?_
    simp [conflict, partGraph]
  rw [Fintype.sum_option, Fintype.sum_prod_type, sum_eq_single b]
  · by_cases hd : d = c
    · subst hd
      rw [← sum_lt_width (hw b d) i, conflict, ite_eq_right (by simp [partGraph]), zero_mul, zero_add]
      simp only [Option.elim_some, ite_true]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [conflict, partGraph, partMass, hbc, hbc.symm]
    · simp [conflict, partGraph, hd]
  · intro f _ hf
    refine sum_eq_zero fun j _ ↦ ?_
    simp [conflict, partGraph, hf]
  · simp

theorem link_partGraph (hw : ∀ b c, width b c ≤ n + 1) {b c : R} (hbc : b ≠ c) :
    link (partGraph width symm) (partMass (n := n) share) b c =
      width b c / (n + 1) * (share b c * share c b) := by
  have h : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [link, ← mul_sum]
  rw [sum_congr rfl fun a _ ↦ by rw [sum_partners hw hbc a], Fintype.sum_option,
    Fintype.sum_prod_type, sum_eq_single c]
  · simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some, ite_true, partMass, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  · intro d _ hd
    simp [hd]
  · simp

theorem load_partGraph (hw : ∀ b c, width b c ≤ n + 1)
    (h1 : ∀ b c, width b c * share c b ≤ n + 1) (v : Σ _ : R, Option (R × Fin (n + 1))) :
    ∑ u, conflict (partGraph width symm) v u * partMass share u ≤ 1 := by
  obtain ⟨b, a⟩ := v
  have h : (0 : ℝ) < n + 1 := by positivity
  rw [Fintype.sum_sigma]
  have h2 : ∀ c, ∑ a', conflict (partGraph width symm) ⟨b, a⟩ ⟨c, a'⟩ * partMass share ⟨c, a'⟩ ≤
      a.elim 0 fun p ↦ if p.1 = c then 1 else 0 := by
    intro c
    by_cases hbc : b = c
    · subst hbc
      refine (sum_eq_zero fun a' _ ↦ ?_).trans_le ?_
      · simp [conflict]
      · obtain _ | p := a
        · exact le_rfl
        · simp only [Option.elim_some]
          split_ifs <;> norm_num
    · rw [sum_partners hw hbc]
      obtain _ | p := a
      · exact le_rfl
      · simp only [Option.elim_some]
        split_ifs
        · rw [← mul_div_assoc, div_le_one h]
          exact h1 b c
        · exact le_rfl
  refine (sum_le_sum fun c _ ↦ h2 c).trans ?_
  obtain _ | p := a <;> simp

omit [Fintype R] in
theorem isBlocks_partGraph :
    IsBlocks (partGraph (n := n) width symm) fun _ ↦ (none : Option Unit) where
  inside _ _ _ h := by simp at h
  closed _ _ _ h := by simp at h
  one u v w _ := by
    rintro ⟨-, i, -, hi, -⟩ ⟨-, j, -, hj, -⟩ - -
    rw [hi] at hj
    exact congrArg Prod.fst (Option.some_injective _ hj)

end Parts

/-! ### The approximation -/

section Approximation

variable {R : Type*} {x e : R → R → ℝ}

/-- The number of partners of a label, if every part has `n + 1` labels. -/
noncomputable def widthOf (e : R → R → ℝ) (n : ℕ) (b c : R) : ℕ :=
  if 1 < e b c then ⌈(e b c)⁻¹ * (n + 1 : ℕ)⌉₊ else n + 1

/-- The mass of the part of `b` for `c`. Links of mass more than `1` are approximated from below. -/
noncomputable def shareOf (x e : R → R → ℝ) (n : ℕ) (b c : R) : ℝ :=
  if 1 < e b c then (n + 1) / widthOf e n b c
  else min (x b c) 1 * √(e b c / (min (x b c) 1 * min (x c b) 1))

theorem widthOf_le (n : ℕ) (b c : R) : widthOf e n b c ≤ n + 1 := by
  unfold widthOf
  split_ifs with h
  · exact Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ h.le))
  · exact le_rfl

theorem widthOf_pos (n : ℕ) (b c : R) : 0 < widthOf e n b c := by
  unfold widthOf
  split_ifs with h
  · exact Nat.ceil_pos.mpr (mul_pos (inv_pos.mpr (one_pos.trans h)) (by positivity))
  · exact n.succ_pos

variable [Fintype R]

theorem widthOf_symm (h : State x e) (n : ℕ) (b c : R) : widthOf e n b c = widthOf e n c b := by
  simp only [widthOf, h.symm b c]

theorem min_nonneg (h : State x e) (b c : R) : 0 ≤ min (x b c) 1 :=
  le_min (h.part_nonneg b c) zero_le_one

theorem le_min_mul_min (h : State x e) {b c : R} (h1 : e b c ≤ 1) :
    e b c ≤ min (x b c) 1 * min (x c b) 1 := by
  have h2 := h.le_part b c
  have h3 := h.le_part c b
  rw [h.symm c b] at h3
  rcases min_choice (x b c) 1 with h4 | h4 <;> rcases min_choice (x c b) 1 with h5 | h5 <;>
    rw [h4, h5]
  · exact h.le_mul b c
  · rwa [mul_one]
  · rwa [one_mul]
  · rwa [mul_one]

theorem shareOf_nonneg (h : State x e) (n : ℕ) (b c : R) : 0 ≤ shareOf x e n b c := by
  unfold shareOf
  split_ifs
  · positivity
  · exact mul_nonneg (min_nonneg h b c) (Real.sqrt_nonneg _)

theorem shareOf_le_min (h : State x e) (n : ℕ) {b c : R} (h1 : ¬ 1 < e b c) :
    shareOf x e n b c ≤ min (x b c) 1 := by
  rw [shareOf, ite_eq_right h1]
  refine mul_le_of_le_one_right (min_nonneg h b c) (Real.sqrt_le_one.mpr ?_)
  exact div_le_one_of_le₀ (le_min_mul_min h (not_lt.mp h1))
    (mul_nonneg (min_nonneg h b c) (min_nonneg h c b))

theorem shareOf_le (h : State x e) (n : ℕ) (b c : R) : shareOf x e n b c ≤ x b c := by
  by_cases h1 : 1 < e b c
  · refine le_trans ?_ (h.le_part b c)
    have h0 : 0 < e b c := one_pos.trans h1
    rw [shareOf, ite_eq_left h1, div_le_iff₀ (by exact_mod_cast widthOf_pos n b c), widthOf,
      ite_eq_left h1]
    have h2 := mul_le_mul_of_nonneg_left (Nat.le_ceil ((e b c)⁻¹ * (n + 1 : ℕ))) h0.le
    rw [mul_inv_cancel_left₀ h0.ne'] at h2
    exact_mod_cast h2
  · exact (shareOf_le_min h n h1).trans (min_le_left _ _)

theorem widthOf_mul_shareOf_le (h : State x e) (n : ℕ) (b c : R) :
    widthOf e n b c * shareOf x e n c b ≤ n + 1 := by
  have h0 : (0 : ℝ) < widthOf e n b c := by exact_mod_cast widthOf_pos n b c
  by_cases h1 : 1 < e c b
  · rw [shareOf, ite_eq_left h1, widthOf_symm h n c b, mul_div_cancel₀ _ h0.ne']
  · refine (mul_le_of_le_one_right h0.le ((shareOf_le_min h n h1).trans (min_le_right _ _))).trans ?_
    exact_mod_cast widthOf_le n b c

/-- The link masses of the systems. -/
noncomputable def linkOf (x e : R → R → ℝ) (n : ℕ) (b c : R) : ℝ :=
  widthOf e n b c / (n + 1) * (shareOf x e n b c * shareOf x e n c b)

omit [Fintype R] in
theorem tendsto_div_ceil {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ⌈y⁻¹ * (n + 1 : ℕ)⌉₊) atTop (𝓝 y) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 := ((tendsto_nat_ceil_mul_div_atTop (inv_pos.mpr hy).le).comp h1).inv₀ (inv_pos.mpr hy).ne'
  rw [inv_inv] at h2
  refine h2.congr fun n ↦ ?_
  simp only [Function.comp_apply, inv_div, Nat.cast_add, Nat.cast_one]

theorem tendsto_linkOf (h : State x e) (b c : R) :
    Tendsto (fun n ↦ linkOf x e n b c) atTop (𝓝 (e b c)) := by
  by_cases h1 : 1 < e b c
  · refine (tendsto_div_ceil (one_pos.trans h1)).congr fun n ↦ ?_
    have h0 : (widthOf e n b c : ℝ) ≠ 0 := by exact_mod_cast (widthOf_pos n b c).ne'
    have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (⌈(e b c)⁻¹ * (n + 1 : ℕ)⌉₊ : ℝ) = widthOf e n b c := by
      rw [widthOf, ite_eq_left h1]
    rw [h3, linkOf, shareOf, shareOf, ite_eq_left h1, ite_eq_left (h.symm b c ▸ h1),
      widthOf_symm h n c b]
    field_simp
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h3 : ¬ 1 < e c b := h.symm b c ▸ h1
    have h4 := le_min_mul_min h (not_lt.mp h1)
    have h5 := mul_nonneg (min_nonneg h b c) (min_nonneg h c b)
    rw [linkOf, widthOf, shareOf, shareOf, ite_eq_right h1, ite_eq_right h1, ite_eq_right h3,
      h.symm c b, mul_comm (min (x c b) 1) (min (x b c) 1), mul_mul_mul_comm,
      Real.mul_self_sqrt (div_nonneg (h.nonneg b c) h5), Nat.cast_add, Nat.cast_one, div_self h2,
      one_mul]
    by_cases h6 : min (x b c) 1 * min (x c b) 1 = 0
    · rw [h6, zero_mul]
      exact le_antisymm (h4.trans_eq h6) (h.nonneg b c)
    · rw [mul_div_cancel₀ _ h6]

end Approximation

/-! ### The inequality for matching sums -/

section Limit

variable {R : Type*} {u : R → ℝ} {e : R → R → ℝ}

theorem tendsto_matchingSum {E : ℕ → R → R → ℝ} (symm : ∀ n b c, E n b c = E n c b)
    (h : ∀ b c, Tendsto (fun n ↦ E n b c) atTop (𝓝 (e b c))) (A : Finset R) :
    Tendsto (fun n ↦ matchingSum u (E n) A) atTop (𝓝 (matchingSum u e A)) := by
  have symm' : ∀ b c, e b c = e c b := fun b c ↦
    tendsto_nhds_unique (h b c) ((h c b).congr fun n ↦ symm n c b)
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    subst hn
    obtain rfl | ⟨b, hb⟩ := A.eq_empty_or_nonempty
    · simp only [matchingSum_empty]
      exact tendsto_const_nhds
    have hlt := card_erase_lt_of_mem hb
    simp only [matchingSum_eq (symm _) hb, matchingSum_eq symm' hb, expansion]
    exact ((ih _ hlt _ rfl).const_mul _).sub (tendsto_finsetSum _ fun c hc ↦
      (h b c).mul (ih _ ((card_erase_lt_of_mem hc).trans hlt) _ rfl))

variable [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)}
  {m : (Σ r, L r) → ℝ} {z : R → ℝ} {x : R → R → ℝ}

/-- The choice of all free labels. -/
theorem prod_le_count (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (A : Finset R) :
    ∏ r ∈ A, z r ≤ count G m z A := by
  induction A using Finset.induction_on with
  | empty => rw [prod_empty, count_empty]
  | insert j A hj ih =>
    rw [prod_insert hj, count_eq (mem_insert_self j A), erase_insert hj]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ih (hz j)) (sum_nonneg fun a _ ↦
      mul_nonneg (hm _) (sub_nonneg.mpr (blocked_le hm hz _)))

/-- The matching sums for the approximation. -/
theorem approximation (h : State x e) (hz : ∀ r, 0 < z r) (n : ℕ) (A : Finset R) :
    ∏ r ∈ A, z r ≤ matchingSum (fun r ↦ z r + 2) (linkOf x e n) A ∧
      0 ≤ ∑ i ∈ A, (matchingSum (fun r ↦ z r + 2) (linkOf x e n) A /
        matchingSum (fun r ↦ z r + 2) (linkOf x e n) (A.erase i) - (z i ^ 2 + 4 * z i) *
          (matchingSum (fun r ↦ z r + 2) (linkOf x e n) (A.erase i) /
            matchingSum (fun r ↦ z r + 2) (linkOf x e n) A)) := by
  let G := partGraph (n := n) (widthOf e n) (widthOf_symm h n)
  let m := partMass (n := n) (shareOf x e n)
  have hm : ∀ v, 0 ≤ m v := partMass_nonneg (shareOf_nonneg h n) fun b ↦
    (sum_le_sum fun c _ ↦ shareOf_le h n b c).trans (h.mass b)
  have hlink : link G m = linkOf x e n := by
    ext b c
    by_cases hbc : b = c
    · subst hbc
      have h1 : shareOf x e n b b = 0 :=
        le_antisymm ((shareOf_le h n b b).trans_eq (h.part_self b)) (shareOf_nonneg h n b b)
      rw [linkOf, h1, zero_mul, mul_zero]
      simp [link, conflict]
    · exact link_partGraph (widthOf_le n) hbc
  have hcount : ∀ B, count G m z B = matchingSum (fun r ↦ z r + 2) (linkOf x e n) B := fun B ↦ by
    rw [← hlink]
    exact count_eq_matchingSum (fun u v w _ _ _ huv huw hv hw ↦
      isBlocks_partGraph.one u v w rfl huv huw hv hw) sum_partMass
  simp only [← hcount]
  exact ⟨prod_le_count hm (fun r ↦ (hz r).le) A, isBlocks_partGraph.sum_sub_nonneg hm hz sum_partMass
    (load_partGraph (widthOf_le n) (widthOf_mul_shareOf_le h n)) A⟩

/-- **Small link masses**, for matching sums. -/
theorem pathBound_of_state (h : State x e) (hz : ∀ r, 0 < z r) (A : Finset R) :
    PathBound (fun r ↦ z r + 2) e A := by
  have lim := tendsto_matchingSum (u := fun r ↦ z r + 2) (E := linkOf x e) (fun n b c ↦ by
    rw [linkOf, linkOf, widthOf_symm h n b c, mul_comm (shareOf x e n b c)]) (tendsto_linkOf h)
  have pos : ∀ B, 0 < matchingSum (fun r ↦ z r + 2) e B := fun B ↦
    (prod_pos fun r _ ↦ hz r).trans_le (ge_of_tendsto' (lim B) fun n ↦ (approximation h hz n B).1)
  refine ⟨pos A, ge_of_tendsto' (x := atTop) (tendsto_finsetSum _ fun i _ ↦ ?_) fun n ↦
    (approximation h hz n A).2⟩
  rw [show (z i + 2) ^ 2 - 4 = z i ^ 2 + 4 * z i by ring]
  exact ((lim A).div (lim _) (pos _).ne').sub (((lim _).div (lim A) (pos A).ne').const_mul _)

/-- **Small link masses**: the inequality (6.4) for the rows in `A`. -/
theorem sum_sub_nonneg_of_state (h : State x (link G m)) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (A : Finset R) :
    0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
      (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)) :=
  sum_sub_nonneg_of_pathBound hm hz mass (fun B _ ↦ pathBound_of_state h hz B) A

end Limit

end FreeLabel
