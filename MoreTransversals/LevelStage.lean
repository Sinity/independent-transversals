module

public import MoreTransversals.Levels

@[expose] public section

/-!
# One stage with nested palettes

Stage `j` installs labels of the palette `j`. Before it, the numbers of rows outside the later
palettes are bounded. If the stage fails, then the search ends at a set `R` of many rows, and the
levels of the old labels there have a bounded sum.
-/

namespace Palette

open Finset Function Transversals Real
open ConstantTen (Closed unmarked mem_unmarked markProb)
open ConstantNine (Run search ends mem_ends ends_le weight cost numbers Numbers)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)} {J : ℕ}

/-- The sum of the levels after `j`, by counting the rows above every level. -/
theorem sum_levels (a : ι → ℕ) (M : ℕ) (ha : ∀ i, a i ≤ M) :
    ∑ i, a i = ∑ m ∈ range M, #{i | m < a i} := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← card_filter]
  have e : ({m ∈ range M | m < a i} : Finset ℕ) = range (a i) := by
    ext m
    simp only [mem_filter, mem_range]
    have := ha i
    omega
  rw [e, card_range]

theorem shares {δ τ : ℕ → ℝ} (hτ : ∀ j, δ (j + 1) + τ (j + 1) ≤ τ j) (h0 : ∀ j, 0 ≤ τ j)
    (M j : ℕ) : ∑ m ∈ range M, δ (j + 1 + m) ≤ τ j := by
  induction M generalizing j with
  | zero => simpa using h0 j
  | succ M ih =>
    rw [sum_range_succ', add_zero]
    have h1 := ih (j + 1)
    have e : ∑ m ∈ range M, δ (j + 1 + (m + 1)) = ∑ m ∈ range M, δ (j + 1 + 1 + m) :=
      sum_congr rfl fun m _ ↦ by rw [show j + 1 + (m + 1) = j + 1 + 1 + m by ring]
    rw [e]
    linarith [hτ j]

/-- Bounds for the later palettes bound the sum of the levels. -/
theorem levels_le {δ τ : ℕ → ℝ} (hτ : ∀ j, δ (j + 1) + τ (j + 1) ≤ τ j) (h0 : ∀ j, 0 ≤ τ j)
    {lv : ι × κ → Fin (J + 1)} (hJ : ∀ v, (lv v).val < J) {X : ι → κ} {j : ℕ}
    (hX : ∀ l, j < l → l < J → (#(unmarked (upTo lv l) X) : ℝ) ≤ δ l * Fintype.card ι) :
    ((∑ i, ((lv (i, X i)).val - (j + 1)) : ℕ) : ℝ) ≤ τ j * Fintype.card ι := by
  rw [sum_levels _ (J - (j + 1)) fun i ↦ by have := hJ (i, X i); omega]
  push_cast
  calc
    _ ≤ ∑ m ∈ range (J - (j + 1)), δ (j + 1 + m) * Fintype.card ι := by
      refine sum_le_sum fun m hm ↦ ?_
      have h1 := hX (j + 1 + m) (by omega) (by have := mem_range.1 hm; omega)
      refine le_trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)) h1
      have h2 := (mem_filter.1 hi).2
      rw [mem_unmarked, mem_upTo]
      omega
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (shares hτ h0 _ _) (Nat.cast_nonneg _)

/-- The labels of a word in the rows of `R`. -/
def labels (R : Finset ι) (y : {i // i ∈ R} → κ) : Finset (ι × κ) :=
  univ.image fun i ↦ (i.1, y i)

theorem labels_card (R : Finset ι) (y : {i // i ∈ R} → κ) : #(labels R y) = #R := by
  rw [labels, card_image_of_injective _ fun a b e ↦ Subtype.ext (Prod.mk.inj e).1, card_univ,
    Fintype.card_coe]

/-- Stage `j` fails. -/
def Fails (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (ord : ι × κ → ℕ) (δ τ : ℕ → ℝ)
    (lv : ι × κ → Fin (J + 1)) (j : ℕ) : Prop :=
  ∃ R : Finset ι, δ j * Fintype.card ι < #R ∧ ∃ y : {i // i ∈ R} → κ,
    Run G ord (upTo lv j) R (labels R y) ∧ (∀ v ∈ labels R y, j < (lv v).val ∧ (lv v).val < J) ∧
      ((∑ v ∈ labels R y, ((lv v).val - (j + 1)) : ℕ) : ℝ) ≤ τ j * Fintype.card ι

/-- Either a stage fails or the last member has few rows outside every palette. -/
theorem descend (h : Closed G d F) (hF : F.Nonempty) (ord : ι × κ → ℕ) {δ τ : ℕ → ℝ}
    (hτ : ∀ j, δ (j + 1) + τ (j + 1) ≤ τ j) (h0 : ∀ j, 0 ≤ τ j)
    {lv : ι × κ → Fin (J + 1)} (hJ : ∀ v, (lv v).val < J) (hn : ∀ j < J, ¬ Fails G ord δ τ lv j) :
    ∃ X ∈ F, ∀ l < J, (#(unmarked (upTo lv l) X) : ℝ) ≤ δ l * Fintype.card ι := by
  have main (m : ℕ) (hm : m ≤ J) : ∃ X ∈ F, ∀ l, J - m ≤ l → l < J →
      (#(unmarked (upTo lv l) X) : ℝ) ≤ δ l * Fintype.card ι := by
    induction m with
    | zero =>
      obtain ⟨X, hX⟩ := hF
      exact ⟨X, hX, fun l h1 h2 ↦ by omega⟩
    | succ m ih =>
      obtain ⟨X, hX, hb⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j = J - (m + 1) := ⟨_, rfl⟩
      have hjJ : j < J := by omega
      obtain ⟨Y, hY, hYX, hr⟩ := search h hX ord (upTo lv j)
      refine ⟨Y, hY, fun l h1 h2 ↦ ?_⟩
      rcases (show j ≤ l by omega).eq_or_lt with rfl | hl
      · by_contra! hcon
        refine hn j hjJ ⟨unmarked (upTo lv j) Y, hcon, fun i ↦ X i.1, ?_, ?_, ?_⟩
        · convert hr using 1
          ext v
          simp only [labels, mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
        · intro v hv
          obtain ⟨i, -, rfl⟩ := mem_image.1 hv
          have h3 := mem_unmarked.1 i.2
          rw [hYX i.1 i.2, mem_upTo, not_le] at h3
          exact ⟨h3, hJ _⟩
        · refine le_trans (Nat.cast_le.2 ?_)
            (levels_le hτ h0 hJ (X := X) (j := j) fun l h3 h4 ↦ hb l (by omega) h4)
          rw [labels, sum_image fun a _ b _ e ↦ Subtype.ext (Prod.mk.inj e).1]
          rw [sum_coe_sort (unmarked (upTo lv j) Y) fun i ↦ (lv (i, X i)).val - (j + 1)]
          exact sum_le_sum_of_subset (subset_univ _)
      · refine le_trans (Nat.cast_le.2 (card_le_card fun i hi ↦ ?_)) (hb l (by omega) h2)
        rw [mem_unmarked, mem_upTo, not_le] at hi ⊢
        have h3 : i ∈ unmarked (upTo lv j) Y := by
          rw [mem_unmarked, mem_upTo, not_le]
          omega
        rwa [← hYX i h3]
  obtain ⟨X, hX, hb⟩ := main J le_rfl
  exact ⟨X, hX, fun l hl ↦ hb l (by omega) hl⟩

/-- The exponent of the failure probability, per row. -/
noncomputable def expo (δ τ K K' ν w : ℝ) : ℝ :=
  cost (2 * K) (2 * K') - δ * (cost (2 * K) (2 * K') + (K - K') - log (2 * ν) + log δ -
    log (1 - δ)) - log (1 - δ) + τ * log w

open scoped Classical in
theorem fails_le (h : Closed G d F) {u D ν : ℕ → ℝ} {w : ℝ} (hw : 1 < w)
    (L : Law u D (fun j ↦ ν j / d) w⁻¹) {j : ℕ} (hj : j < J) {δ τ : ℕ → ℝ} {K K' : ℝ}
    (hu : u (j + 1) = exp (-(K / d))) (hδ : 0 < δ j) (hδ1 : δ j < 1) (hν : 0 < ν j)
    (hK' : 0 < K') (hK : 17 ≤ K - K') (hc : 0 ≤ cost (2 * K) (2 * K'))
    (hθ : 0 ≤ cost (2 * K) (2 * K') + (K - K') - log (2 * ν j) + log (δ j) - log (1 - δ j))
    {ord : ι × κ → ℕ} (ho : Injective ord) :
    ∑ lv : ι × κ → Fin (J + 1), law u lv * (if Fails G ord δ τ lv j then 1 else 0) ≤
      exp (Fintype.card ι * expo (δ j) (τ j) K K' (ν j) w) := by
  have hd := h.d_pos
  have hw0 : 0 < w := by linarith
  set n := Fintype.card ι
  set c := cost (2 * K) (2 * K')
  have eK : (2 * K - 2 * K') / 2 = K - K' := by ring
  have N : Numbers d (markProb d (2 * K)) (markProb d (2 * K')) (K - K') c := by
    have := numbers h.pos (k := 2 * K) (k' := 2 * K') (by linarith) (by linarith) hc
    rwa [eK] at this
  have hp : 1 - u (j + 1) = markProb d (2 * K) := by
    rw [hu, markProb]
    congr 3
    field_simp
  set W : ℝ := w ^ (τ j * n)
  have hW : 0 < W := rpow_pos_of_pos hw0 _
  -- cover the failures
  have one (lv : ι × κ → Fin (J + 1)) : (if Fails G ord δ τ lv j then (1 : ℝ) else 0) ≤
      ∑ R : Finset ι with δ j * n < #R, ∑ y : {i // i ∈ R} → κ,
        W * ((∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
          if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0) := by
    have pos (R : Finset ι) (y : {i // i ∈ R} → κ) :
        0 ≤ W * ((∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
          if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0) :=
      mul_nonneg hW.le (mul_nonneg (prod_nonneg fun _ _ ↦ late_nonneg L _ _)
        (by split_ifs <;> norm_num))
    split_ifs with hf
    swap
    · exact sum_nonneg fun R _ ↦ sum_nonneg fun y _ ↦ pos R y
    obtain ⟨R, hR, y, hr, hl, hs⟩ := hf
    refine le_trans ?_ (single_le_sum (f := fun R ↦ ∑ y : {i // i ∈ R} → κ,
      W * ((∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
        if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0))
      (fun R _ ↦ sum_nonneg fun y _ ↦ pos R y) (mem_filter.2 ⟨mem_univ R, hR⟩))
    refine le_trans ?_ (single_le_sum (fun y _ ↦ pos R y) (mem_univ y))
    have hE : upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ :=
      mem_ends.2 ⟨empty_subset _, disjoint_empty_right _, by rwa [union_empty]⟩
    rw [if_pos hE, mul_one, prod_congr rfl fun v hv ↦ by rw [late, if_pos (hl v hv)],
      prod_pow_eq_pow_sum, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity),
      ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hw.le hs
  -- one set of rows
  have two (R : Finset ι) : ∑ lv : ι × κ → Fin (J + 1), law u lv * ∑ y : {i // i ∈ R} → κ,
      W * ((∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
        if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0) ≤
      W * ((2 * ν j) ^ #R * exp (c * (n - #R) - (K - K') * #R)) := by
    calc
      _ = ∑ y : {i // i ∈ R} → κ, W * ∑ lv : ι × κ → Fin (J + 1),
          law u lv * (∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
            if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ sum_congr rfl fun lv _ ↦ by ring
      _ ≤ ∑ _y : {i // i ∈ R} → κ, W * ((ν j / d) ^ #R *
          exp (c * (n - #R) - (K - K') * #R)) := by
        refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ hW.le
        refine (event_le L hj (labels R y) _).trans ?_
        rw [labels_card, hp]
        have h1 := ends_le h ho N (T₀ := labels R y) (labels_card R y).le R ∅ ∅ (by simp)
        have h2 : weight n #R (markProb d (2 * K)) (markProb d (2 * K')) (K - K') c #R
            #(∅ : Finset (ι × κ)) #(∅ : Finset (ι × κ)) =
            exp (c * (n - #R) - (K - K') * #R) := by
          rw [weight, card_empty, pow_zero, pow_zero, one_mul, one_mul]
          congr 1
          push_cast
          ring
        rw [h2] at h1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, h.size, nsmul_eq_mul]
        have e : (2 * ν j) ^ #R = (2 * d : ℝ) ^ #R * (ν j / d) ^ #R := by
          rw [← mul_pow]
          congr 1
          field_simp
        rw [e]
        push_cast
        ring
  have h1δ : 0 < 1 - δ j := by linarith
  set θ := c + (K - K') - log (2 * ν j) + log (δ j) - log (1 - δ j) with hθe
  have three (R : Finset ι) (hR : δ j * n < #R) :
      (2 * ν j) ^ #R * exp (c * (n - #R) - (K - K') * #R) ≤
        exp (n * (c - δ j * θ)) * (δ j / (1 - δ j)) ^ #R := by
    have e1 : (δ j / (1 - δ j)) ^ #R = exp (#R * (log (δ j) - log (1 - δ j))) := by
      rw [← log_div hδ.ne' h1δ.ne', exp_natCast_mul, exp_log (by positivity)]
    have e2 : (2 * ν j) ^ #R = exp (#R * log (2 * ν j)) := by
      rw [exp_natCast_mul, exp_log (by positivity)]
    rw [e1, e2, ← exp_add, ← exp_add, exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right hR.le hθ
    have h2 : (#R : ℝ) * θ = #R * (c + (K - K') - log (2 * ν j)) +
      #R * (log (δ j) - log (1 - δ j)) := by rw [hθe]; ring
    linarith
  calc
    _ ≤ ∑ lv : ι × κ → Fin (J + 1), law u lv * ∑ R : Finset ι with δ j * n < #R,
        ∑ y : {i // i ∈ R} → κ, W * ((∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
          if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0) :=
      sum_le_sum fun lv _ ↦ mul_le_mul_of_nonneg_left (one lv) (law_nonneg L lv)
    _ = ∑ R : Finset ι with δ j * n < #R, ∑ lv : ι × κ → Fin (J + 1), law u lv *
        ∑ y : {i // i ∈ R} → κ, W * ((∏ v ∈ labels R y, late J w⁻¹ j (lv v).val) *
          if upTo lv j ∈ ends G ord (labels R y) R ∅ ∅ then 1 else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun lv _ ↦ mul_sum _ _ _
    _ ≤ ∑ R : Finset ι with δ j * n < #R,
        W * (exp (n * (c - δ j * θ)) * (δ j / (1 - δ j)) ^ #R) :=
      sum_le_sum fun R hR ↦ (two R).trans
        (mul_le_mul_of_nonneg_left (three R (mem_filter.1 hR).2) hW.le)
    _ ≤ ∑ R : Finset ι, W * (exp (n * (c - δ j * θ)) * (δ j / (1 - δ j)) ^ #R) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = _ := by
      have h3 : ∑ R : Finset ι, (δ j / (1 - δ j)) ^ #R = exp (n * -log (1 - δ j)) := by
        have h4 := sum_pow_mul_eq_add_pow (δ j / (1 - δ j)) 1 (univ : Finset ι)
        simp only [one_pow, mul_one, powerset_univ, card_univ] at h4
        rw [h4, exp_natCast_mul, exp_neg, exp_log h1δ]
        congr 1
        field_simp
        ring
      have h5 : W = exp (n * (τ j * log w)) := by
        simp only [W]
        rw [rpow_def_of_pos hw0]
        congr 1
        ring
      rw [← mul_sum, ← mul_sum, h3, h5, ← exp_add, ← exp_add, expo]
      congr 1
      rw [hθe]
      ring

end Palette
