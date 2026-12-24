module

public import ThreeRows.Three
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

/-!
# From `n` to `n + 1` full rows

Fix a row `p` of least unused degree. For a label `x` of this row take the other rows and give the
weight `0` to the labels in conflict with `x`. The bound for `n` rows applies to them, and the
weighted sum over `x` gives the bound for `n + 1` rows.
-/

namespace ThreeRows

open Finset
open scoped Classical

universe u

variable {n : ℕ} {V : Fin (n + 1) → Type u}
  (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (p : Fin (n + 1))

/-- A label of one of the rows other than `p`, as a label of the whole system. -/
abbrev lift (w : Σ i, V (p.succAbove i)) : Σ i, V i := ⟨p.succAbove w.1, w.2⟩

/-- The conflicts between the rows other than `p`. -/
def restGraph : SimpleGraph (Σ i, V (p.succAbove i)) := G.comap (lift p)

/-- The weights in the rows other than `p`, with `0` for the labels in conflict with `x`. -/
noncomputable def restWeight (x : V p) (w : Σ i, V (p.succAbove i)) : ℝ :=
  if G.Adj ⟨p, x⟩ (lift p w) then 0 else μ (lift p w)

variable {G μ p}

lemma restWeight_nonneg (hμ : ∀ v, 0 ≤ μ v) (x : V p) (w) : 0 ≤ restWeight G μ p x w := by
  unfold restWeight
  split_ifs
  exacts [le_rfl, hμ _]

lemma restWeight_le (hμ : ∀ v, 0 ≤ μ v) (x : V p) (w) :
    restWeight G μ p x w ≤ μ (lift p w) := by
  unfold restWeight
  split_ifs
  exacts [hμ _, le_rfl]

variable (G μ p)

lemma isFree_insertNth (x : V p) (y : ∀ i, V (p.succAbove i)) :
    IsFree G (p.insertNth x y) ↔
      (∀ i, ¬ G.Adj ⟨p, x⟩ (lift p ⟨i, y i⟩)) ∧ IsFree (restGraph G p) y := by
  simp only [IsFree, Fin.forall_iff_succAbove p, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, ne_eq, not_true_eq_false, false_implies, true_and,
    (Fin.succAbove_ne p _).symm, Fin.succAbove_ne p _, not_false_eq_true, true_implies,
    Fin.succAbove_right_inj, forall_and]
  exact ⟨fun h => h.2, fun h => ⟨fun i e => h.1 i e.symm, h⟩⟩

variable [∀ i, Fintype (V i)]

lemma freeWeight_eq_sum : freeWeight G μ =
    ∑ x, μ ⟨p, x⟩ * freeWeight (restGraph G p) (restWeight G μ p x) := by
  rw [freeWeight, sum_filter, ← (Fin.insertNthEquiv V p).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [freeWeight, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.insertNthEquiv_apply, isFree_insertNth, Fin.prod_univ_succAbove _ p,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases h : ∀ i, ¬ G.Adj ⟨p, x⟩ (lift p ⟨i, y i⟩)
  · have same (i) : restWeight G μ p x ⟨i, y i⟩ = μ (lift p ⟨i, y i⟩) := ite_eq_right (h i)
    simp only [same, and_iff_right h, mul_ite, mul_zero]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : ∏ i, restWeight G μ p x ⟨i, y i⟩ = 0 :=
      prod_eq_zero (mem_univ i) (ite_eq_left hi)
    rw [ite_eq_right fun h => h.1 i hi, this]
    simp

lemma totalDeficit_rest (hm : ∀ i, rowWeight μ i = 2) (x : V p) :
    totalDeficit (restWeight G μ p x) = degree G μ ⟨p, x⟩ := by
  rw [degree_eq, Fin.sum_univ_succAbove _ p, ite_eq_left rfl, zero_add, totalDeficit]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (Fin.succAbove_ne p i), deficit, ← hm (p.succAbove i), rowWeight, rowWeight,
    ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  simp only [restWeight, lift]
  split_ifs <;> simp

variable {G μ p}

lemma degree_rest_le (hμ : ∀ v, 0 ≤ μ v) (x : V p) (w : Σ i, V (p.succAbove i)) :
    degree (restGraph G p) (restWeight G μ p x) w ≤ degree G μ (lift p w) := by
  obtain ⟨i, v⟩ := w
  rw [lift, degree_eq, degree_eq, Fin.sum_univ_succAbove _ p,
    ite_eq_right (Fin.succAbove_ne p i).symm]
  refine le_add_of_nonneg_of_le (sum_nonneg fun w _ => ?_) (sum_le_sum fun j _ => ?_)
  · split_ifs
    exacts [hμ _, le_rfl]
  · simp only [Fin.succAbove_right_inj]
    split_ifs
    · rfl
    · refine sum_le_sum fun w _ => ?_
      change (if G.Adj (lift p ⟨i, v⟩) (lift p ⟨j, w⟩) then _ else _) ≤ _
      simp only [lift]
      split_ifs
      exacts [restWeight_le hμ x _, le_rfl]

lemma link_rest_le (hμ : ∀ v, 0 ≤ μ v) (x : V p) (i j : Fin n) :
    link (restGraph G p) (restWeight G μ p x) i j ≤
      link G μ (p.succAbove i) (p.succAbove j) := by
  simp only [link, Fin.succAbove_right_inj]
  split_ifs
  · rfl
  · refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    change (if G.Adj (lift p ⟨i, v⟩) (lift p ⟨j, w⟩) then _ else _) ≤ _
    simp only [lift]
    split_ifs
    · exact mul_le_mul (restWeight_le hμ x _) (restWeight_le hμ x _) (restWeight_nonneg hμ x _)
        (hμ _)
    · rfl

/-- The rest loses all conflicts at row `p`. -/
lemma conflictWeight_rest_le (hμ : ∀ v, 0 ≤ μ v) (x : V p) :
    conflictWeight (restGraph G p) (restWeight G μ p x) ≤
      conflictWeight G μ - rowConflict G μ p := by
  have total := two_mul_conflictWeight G μ
  have rest := two_mul_conflictWeight (restGraph G p) (restWeight G μ p x)
  have row := rowConflict_eq G μ p
  rw [Fin.sum_univ_succAbove _ p, link_self, zero_add] at row
  simp only [Fin.sum_univ_succAbove _ p, link_self, zero_add, sum_add_distrib,
    link_comm G μ (p.succAbove _) p, ← row] at total
  have le := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) =>
    link_rest_le (G := G) hμ x i j
  linarith

lemma Admissible.rest (h : Admissible G μ) (hm : ∀ i, rowWeight μ i = 2) {x : V p}
    (hx : degree G μ ⟨p, x⟩ ≤ 1) : Admissible (restGraph G p) (restWeight G μ p x) where
  nonneg := restWeight_nonneg h.nonneg x
  deficit_nonneg i := by
    rw [deficit, ← hm (p.succAbove i), sub_nonneg]
    exact sum_le_sum fun v _ => restWeight_le h.nonneg x _
  totalDeficit_le := by
    rw [totalDeficit_rest G μ p hm]
    linarith
  degree_le w hw := (degree_rest_le h.nonneg x w).trans
    (h.degree_le _ (hw.trans_le (restWeight_le h.nonneg x w)))

lemma fullRowStep : FullRowStep.{u} := by
  intro n hn uPlus V _ G μ h hm p hp
  have hn' : (1 : ℝ) ≤ n := mod_cast hn
  have A0 : totalDeficit μ = 0 := by simp [totalDeficit, deficit, hm]
  have hs := h.unused_nonneg p
  have hC : ((n + 1 : ℕ) : ℝ) * unused G μ p ≤ ∑ i, unused G μ i := by
    simpa using card_nsmul_le_sum univ (unused G μ) _ fun i _ => hp i
  rw [sum_unused, A0] at hC
  push_cast at hC ⊢
  have hrow : rowConflict G μ p = 2 - unused G μ p := by rw [unused, hm]; ring
  have hsum : ∑ x, μ ⟨p, x⟩ * degree G μ ⟨p, x⟩ = 2 - unused G μ p := hrow
  have hmp : ∑ x, μ ⟨p, x⟩ = 2 := hm p
  set s := unused G μ p
  set e := conflictWeight G μ
  have he : e + s ≤ n + 1 := by nlinarith
  refine ⟨?_, by nlinarith⟩
  have pointwise (x : V p) :
      μ ⟨p, x⟩ * (2 * (n + 3 - e - s) - (2 - s) ^ 2 / 4)
          - μ ⟨p, x⟩ * degree G μ ⟨p, x⟩ * (n + 3 - e)
        ≤ μ ⟨p, x⟩ * freeWeight (restGraph G p) (restWeight G μ p x) := by
    rcases (h.nonneg ⟨p, x⟩).eq_or_lt with h0 | h0
    · simp [← h0]
    have ht := h.degree_le _ h0
    have he' := conflictWeight_rest_le (G := G) h.nonneg x
    have bound := uPlus _ _ _ (h.rest hm ht)
    rw [totalDeficit_rest G μ p hm] at bound
    replace bound := bound ht (by linarith)
    rw [mul_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ bound) h0.le
    set t := degree G μ ⟨p, x⟩
    have : (2 - t) * (n + 3 - e - s - t) ≤ (2 - t) *
        (n + 1 - t - conflictWeight (restGraph G p) (restWeight G μ p x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [sq_nonneg (t - (2 - s) / 2)]
  have total := sum_le_sum fun x (_ : x ∈ univ) => pointwise x
  rw [← freeWeight_eq_sum, sum_sub_distrib, ← sum_mul, ← sum_mul, hmp, hsum] at total
  linarith

lemma fourRowBound : FourRowBound.{u} := by
  intro V _ G μ h hm
  obtain ⟨p, -, hp⟩ := exists_min_image univ (unused G μ) univ_nonempty
  have uPlus : UPlus.{u} 3 1 := fun V _ G μ h hA => uPlus_three V G μ h (by linarith)
  obtain ⟨h₁, h₂⟩ := fullRowStep 3 (by norm_num) uPlus V G μ h hm p fun i => hp i (mem_univ i)
  exact (by simpa using h₂.trans h₁)

/-- The weights are `1 / d`. -/
lemma fourRowCount : FourRowCount.{u} := by
  intro d V _ G size hdeg
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := mod_cast hd
  set μ : (Σ i, V i) → ℝ := fun _ => 1 / d
  have hm (i) : rowWeight μ i = 2 := by
    simp only [rowWeight, μ, sum_const, card_univ, size, nsmul_eq_mul]
    push_cast
    field_simp
  have adm : Admissible G μ := by
    refine ⟨fun _ => by positivity, fun i => by simp [deficit, hm],
      by simp [totalDeficit, deficit, hm], fun v _ => ?_⟩
    simp only [degree, μ, sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hd').2 (mod_cast hdeg v)
  have bound := fourRowBound V G μ adm hm
  simp only [conflictWeight, freeWeight, μ, sum_const, prod_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at bound
  field_simp at bound
  have key : (10 * d ^ 2 - 2 * #{p : (Σ i, V i) × (Σ i, V i) | p.1.1 < p.2.1 ∧ G.Adj p.1 p.2} : ℝ)
      * d ^ 4 ≤ d ^ 2 * #{x : ∀ i, V i | IsFree G x} := by
    nlinarith
  exact_mod_cast key

end ThreeRows
