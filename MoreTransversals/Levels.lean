module

public import ConstantNine.Stage

@[expose] public section

/-!
# Random levels

Every label gets a level in `0, …, J`, independently and with the same law. The labels of level at
most `j` form the palette `j`, so the palettes are nested. `u l` is the probability of a level of
at least `l`.
-/

namespace Palette

open Finset Function Transversals

variable {V : Type} [Fintype V] [DecidableEq V] {J : ℕ}

noncomputable section

/-- The palette `j`. -/
def upTo (lv : V → Fin (J + 1)) (j : ℕ) : Finset V := {v | (lv v).val ≤ j}

omit [DecidableEq V] in
@[simp] theorem mem_upTo {lv : V → Fin (J + 1)} {j : ℕ} {v : V} :
    v ∈ upTo lv j ↔ (lv v).val ≤ j := by simp [upTo]

/-- A sum over the levels, for a function of one palette. -/
theorem sum_upTo (g : V → Fin (J + 1) → ℝ) (j : ℕ) (φ : Finset V → ℝ) :
    ∑ lv : V → Fin (J + 1), (∏ v, g v (lv v)) * φ (upTo lv j) =
      ∑ P : Finset V, (∏ v, if v ∈ P then ∑ l with l.val ≤ j, g v l
        else ∑ l with ¬ l.val ≤ j, g v l) * φ P := by
  have e (P : Finset V) : (∏ v, if v ∈ P then ∑ l with l.val ≤ j, g v l
      else ∑ l with ¬ l.val ≤ j, g v l) =
      ∑ lv : V → Fin (J + 1), if upTo lv j = P then ∏ v, g v (lv v) else 0 := by
    have e1 (v : V) : (if v ∈ P then ∑ l with l.val ≤ j, g v l
        else ∑ l with ¬ l.val ≤ j, g v l) =
        ∑ l : Fin (J + 1), if (l.val ≤ j ↔ v ∈ P) then g v l else 0 := by
      split_ifs with hv <;> simp [sum_filter, hv]
    simp only [e1]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun lv _ ↦ ?_
    split_ifs with h
    · refine prod_congr rfl fun v _ ↦ if_pos ?_
      rw [← h, mem_upTo]
    · obtain ⟨v, hv⟩ : ∃ v, ¬ ((lv v).val ≤ j ↔ v ∈ P) := by
        by_contra! hn
        exact h (by ext v; rw [mem_upTo]; exact hn v)
      exact prod_eq_zero (mem_univ v) (if_neg hv)
  simp only [e, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun lv _ ↦ by simp

/-- The law of a level. -/
def pr (J : ℕ) (u : ℕ → ℝ) (l : ℕ) : ℝ := u l - if l < J then u (l + 1) else 0

theorem fin_sum (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ) :
    ∑ l : Fin (J + 1) with p l.val, f l.val = ∑ l ∈ range (J + 1) with p l, f l := by
  rw [sum_filter, sum_filter, Fin.sum_univ_eq_sum_range (fun l ↦ if p l then f l else 0)]

/-- The assumptions on the law: `D l` bounds the hazard between the levels, and `ν j` bounds the
weighted sum of the later hazards. -/
structure Law (u D ν : ℕ → ℝ) (ω : ℝ) : Prop where
  one : u 0 = 1
  pos : ∀ l, 0 < u l
  anti : ∀ l, u (l + 1) ≤ u l
  hazard : ∀ l, u (l + 1) - u (l + 2) ≤ u (l + 1) * D l
  nonneg : ∀ j, 0 ≤ ν j
  tail : ∀ j, D j + ω * ν (j + 1) ≤ ν j
  ω0 : 0 ≤ ω

variable {u D ν : ℕ → ℝ} {ω : ℝ}

theorem pr_nonneg (L : Law u D ν ω) (l : ℕ) : 0 ≤ pr J u l := by
  unfold pr
  split_ifs
  · linarith [L.anti l]
  · linarith [L.pos l]

theorem sum_pr_le (L : Law u D ν ω) {j : ℕ} (hj : j < J) :
    ∑ l : Fin (J + 1) with l.val ≤ j, pr J u l.val = 1 - u (j + 1) := by
  rw [fin_sum (fun l ↦ l ≤ j) (pr J u)]
  have e : ({l ∈ range (J + 1) | l ≤ j} : Finset ℕ) = range (j + 1) := by
    ext l
    simp only [mem_filter, mem_range]
    omega
  rw [e, sum_congr rfl fun l hl ↦ by
    rw [pr, if_pos (by have := mem_range.1 hl; omega : l < J)], sum_range_sub', L.one]

theorem sum_pr (L : Law u D ν ω) : ∑ l : Fin (J + 1), pr J u l.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (pr J u), sum_range_succ,
    sum_congr rfl fun l hl ↦ by rw [pr, if_pos (mem_range.1 hl)], sum_range_sub', L.one, pr]
  simp

theorem sum_pr_gt (L : Law u D ν ω) {j : ℕ} (hj : j < J) :
    ∑ l : Fin (J + 1) with ¬ l.val ≤ j, pr J u l.val = u (j + 1) := by
  have h1 := sum_filter_add_sum_filter_not univ (fun l : Fin (J + 1) ↦ l.val ≤ j)
    fun l ↦ pr J u l.val
  rw [sum_pr_le L hj, sum_pr L] at h1
  linarith

theorem partial_tail (L : Law u D ν ω) (M j : ℕ) :
    ∑ m ∈ range M, (u (j + 1 + m) - u (j + 1 + m + 1)) * ω ^ m ≤ u (j + 1) * ν j := by
  induction M generalizing j with
  | zero => simpa using mul_nonneg (L.pos _).le (L.nonneg j)
  | succ M ih =>
    rw [sum_range_succ']
    have h1 := mul_le_mul_of_nonneg_left (ih (j + 1)) L.ω0
    have e : ∑ m ∈ range M, (u (j + 1 + (m + 1)) - u (j + 1 + (m + 1) + 1)) * ω ^ (m + 1) =
        ω * ∑ m ∈ range M, (u (j + 1 + 1 + m) - u (j + 1 + 1 + m + 1)) * ω ^ m := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [show j + 1 + (m + 1) = j + 1 + 1 + m by ring]
      ring
    have h2 := L.hazard j
    have h3 := mul_le_mul_of_nonneg_left (L.tail j) (L.pos (j + 1)).le
    have h4 : ω * (u (j + 1 + 1) * ν (j + 1)) ≤ ω * (u (j + 1) * ν (j + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L.anti (j + 1)) (L.nonneg _)) L.ω0
    rw [e]
    simp only [add_zero, pow_zero, mul_one]
    linarith

/-- The weight of a level after stage `j`. The last level does not count. -/
def late (J : ℕ) (ω : ℝ) (j l : ℕ) : ℝ := if j < l ∧ l < J then ω ^ (l - (j + 1)) else 0

theorem late_nonneg (L : Law u D ν ω) (j l : ℕ) : 0 ≤ late J ω j l := by
  unfold late
  split_ifs
  · exact pow_nonneg L.ω0 _
  · exact le_rfl

theorem sum_late (L : Law u D ν ω) (j : ℕ) :
    ∑ l : Fin (J + 1), pr J u l.val * late J ω j l.val ≤ u (j + 1) * ν j := by
  refine le_trans (le_of_eq ?_) (partial_tail L (J - (j + 1)) j)
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ pr J u l * late J ω j l)]
  have e : ∑ m ∈ range (J - (j + 1)), (u (j + 1 + m) - u (j + 1 + m + 1)) * ω ^ m =
      ∑ l ∈ Ico (j + 1) J, pr J u l * late J ω j l := by
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl fun m hm ↦ ?_
    have h1 : j + 1 + m < J := by have := mem_range.1 hm; omega
    rw [pr, if_pos h1, late, if_pos ⟨by omega, h1⟩, Nat.add_sub_cancel_left]
  rw [e]
  refine (sum_subset (fun l hl ↦ ?_) fun l _ hl ↦ ?_).symm
  · have := mem_Ico.1 hl
    exact mem_range.2 (by omega)
  · rw [late, if_neg (by rw [mem_Ico] at hl; omega), mul_zero]

/-- The law of all levels. -/
def law (u : ℕ → ℝ) (lv : V → Fin (J + 1)) : ℝ := ∏ v, pr J u (lv v).val

omit [DecidableEq V] in
theorem law_nonneg (L : Law u D ν ω) (lv : V → Fin (J + 1)) : 0 ≤ law u lv :=
  prod_nonneg fun _ _ ↦ pr_nonneg L _

theorem law_mul (T : Finset V) (f : ℕ → ℝ) (lv : V → Fin (J + 1)) :
    law u lv * ∏ v ∈ T, f (lv v).val =
      ∏ v, pr J u (lv v).val * if v ∈ T then f (lv v).val else 1 := by
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, law]

/-- The mean of a product over the labels of `T`. -/
theorem mean_prod (L : Law u D ν ω) (T : Finset V) (f : ℕ → ℝ) :
    ∑ lv : V → Fin (J + 1), law u lv * ∏ v ∈ T, f (lv v).val =
      (∑ l : Fin (J + 1), pr J u l.val * f l.val) ^ #T := by
  simp only [law_mul]
  rw [← Fintype.prod_sum (fun v (l : Fin (J + 1)) ↦ pr J u l.val * if v ∈ T then f l.val else 1),
    ← prod_const, ← prod_subset (subset_univ T)]
  · exact prod_congr rfl fun v hv ↦ by simp [hv]
  · intro v _ hv
    simp only [hv, if_false, mul_one]
    exact sum_pr L

theorem sum_law (L : Law u D ν ω) : ∑ lv : V → Fin (J + 1), law u lv = 1 := by
  simpa using mean_prod (V := V) (J := J) L ∅ fun _ ↦ 1

theorem bern_eq (p : ℝ) (P : Finset V) : bern p P = ∏ v, if v ∈ P then p else 1 - p := by
  rw [prod_ite, prod_const, prod_const, bern]
  congr 2
  · simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
    simp

/-- An event of the palette `j` together with the weights of the later levels on `T`. -/
theorem event_le (L : Law u D ν ω) {j : ℕ} (hj : j < J) (T : Finset V)
    (E : Finset (Finset V)) :
    ∑ lv : V → Fin (J + 1), law u lv * (∏ v ∈ T, late J ω j (lv v).val) *
        (if upTo lv j ∈ E then 1 else 0) ≤
      ν j ^ #T * ∑ P ∈ E, bern (1 - u (j + 1)) P := by
  simp only [law_mul]
  rw [sum_upTo (fun v l ↦ pr J u l.val * if v ∈ T then late J ω j l.val else 1) j
    fun P ↦ if P ∈ E then 1 else 0]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter, mul_sum]
  refine sum_le_sum fun P _ ↦ ?_
  have hu := (L.pos (j + 1)).le
  have hu1 : u (j + 1) ≤ 1 := by
    have h1 : ∀ l, u l ≤ 1 := fun l ↦ by
      induction l with
      | zero => exact L.one.le
      | succ l ih => exact (L.anti l).trans ih
    exact h1 _
  have e : ν j ^ #T * bern (1 - u (j + 1)) P =
      ∏ v, (if v ∈ T then ν j else 1) * if v ∈ P then 1 - u (j + 1) else u (j + 1) := by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, bern_eq]
    simp
  rw [e]
  refine prod_le_prod₀ (fun v _ ↦ ?_) fun v _ ↦ ?_
  · split_ifs <;> exact sum_nonneg fun l _ ↦ by
      have := pr_nonneg (J := J) L l.val
      have := late_nonneg (J := J) L j l.val
      positivity
  · by_cases hT : v ∈ T
    · simp only [hT, if_true]
      split_ifs with hP
      · have : ∑ l : Fin (J + 1) with l.val ≤ j, pr J u l.val * late J ω j l.val = 0 :=
          sum_eq_zero fun l hl ↦ by
            rw [late, if_neg (by have := (mem_filter.1 hl).2; omega), mul_zero]
        rw [this]
        exact mul_nonneg (L.nonneg j) (by linarith)
      · rw [mul_comm (ν j)]
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ ↦ ?_).trans
          (sum_late L j)
        exact mul_nonneg (pr_nonneg L _) (late_nonneg L _ _)
    · simp only [hT, if_false, mul_one, one_mul]
      split_ifs with hP
      · exact (sum_pr_le L hj).le
      · exact (sum_pr_gt L hj).le

/-- The last level is rare. -/
theorem never_le (L : Law u D ν ω) :
    ∑ lv : V → Fin (J + 1), law u lv * (if ∃ v, (lv v).val = J then 1 else 0) ≤
      Fintype.card V * u J := by
  have h1 (lv : V → Fin (J + 1)) : law u lv * (if ∃ v, (lv v).val = J then (1 : ℝ) else 0) ≤
      ∑ v, law u lv * ∏ x ∈ {v}, if (lv x).val = J then (1 : ℝ) else 0 := by
    have h0 (v) : 0 ≤ law u lv * ∏ x ∈ {v}, if (lv x).val = J then (1 : ℝ) else 0 :=
      mul_nonneg (law_nonneg L _) (prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      refine le_trans ?_ (single_le_sum (fun v _ ↦ h0 v) (mem_univ v))
      simp [hv]
    · rw [mul_zero]
      exact sum_nonneg fun v _ ↦ h0 v
  refine (sum_le_sum fun lv _ ↦ h1 lv).trans ?_
  rw [sum_comm]
  have h2 (v : V) : ∑ lv : V → Fin (J + 1), law u lv *
      ∏ x ∈ {v}, (if (lv x).val = J then (1 : ℝ) else 0) = u J := by
    rw [mean_prod L {v} fun l ↦ if l = J then 1 else 0, card_singleton, pow_one,
      Fin.sum_univ_eq_sum_range (fun l ↦ pr J u l * if l = J then 1 else 0)]
    simp [pr]
  simp only [h2, sum_const, card_univ, nsmul_eq_mul, le_refl]

end

end Palette
