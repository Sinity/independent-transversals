module

public import ShortRows.Search
public import ShortRows.Palettes
public import ShortRows.Constants

/-!
# Descending stages and the count

An independent transversal is improved in stages. Stage `j` succeeds if few labels are outside its
marks, where the labels in a given set `H` of rows are not counted. `descend` puts the stages
together. The labels of the last transversal then have small cost on average, while a fixed
transversal has small cost with small probability only. So there are many transversals:
`count_of_success`.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype R] {row : V → R} {adj : V → V → Prop}

/-- The marks `P` turn `Y₀` into an independent transversal with at most `b + n / 2 ^ (j + 1)`
labels outside the rows `H` that are not marked. -/
def Improves (row : V → R) (adj : V → V → Prop) (H : Finset R) (b : ℝ) (j : ℕ)
    (Y₀ P : Finset V) : Prop :=
  ∃ Y, Full row adj Y ∧ (∀ v ∈ Y, v ∈ P ∨ v ∈ Y₀) ∧
    (#(Y.filter fun v ↦ row v ∉ H ∧ v ∉ P) : ℝ) ≤ b + (Fintype.card R : ℝ) / 2 ^ (j + 1)

/-- Some independent transversal has labels from `Y₀` and the marks `ω` only, and for each
`j < m` at most `b + n / 2 ^ (j + 1)` of its labels outside the rows `H` are not in
`ω 0, …, ω j`. -/
def Descended (row : V → R) (adj : V → V → Prop) (H : Finset R) (b : ℝ)
    (Y₀ : Finset V) (m : ℕ) {M : ℕ} (ω : Fin M → Finset V) : Prop :=
  ∃ Y, Full row adj Y ∧ (∀ v ∈ Y, v ∈ Y₀ ∨ ∃ i, v ∈ ω i) ∧ ∀ j < m,
    (#(Y.filter fun v ↦ row v ∉ H ∧ ∀ i : Fin M, (i : ℕ) ≤ j → v ∉ ω i) : ℝ)
      ≤ b + (Fintype.card R : ℝ) / 2 ^ (j + 1)

variable {H : Finset R}

omit [Fintype R] in
theorem card_filter_snoc_le (Y P : Finset V) (j : ℕ) {M : ℕ} (ω : Fin M → Finset V) :
    #(Y.filter fun v ↦ row v ∉ H ∧ ∀ i : Fin (M + 1), (i : ℕ) ≤ j →
      v ∉ (Fin.snoc ω P : Fin (M + 1) → Finset V) i)
      ≤ #(Y.filter fun v ↦ row v ∉ H ∧ ∀ i : Fin M, (i : ℕ) ≤ j → v ∉ ω i) := by
  refine card_le_card fun v hv ↦ ?_
  obtain ⟨hvY, hvH, hv⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvY, hvH, fun i hi ↦ by simpa using hv i.castSucc (by simpa using hi)⟩

theorem mem_or_mem_snoc {Y₀ Y₁ P : Finset V} {M : ℕ} {ω : Fin M → Finset V}
    (hsub : ∀ v ∈ Y₁, v ∈ P ∨ v ∈ Y₀) {v : V} (h : v ∈ Y₁ ∨ ∃ i, v ∈ ω i) :
    v ∈ Y₀ ∨ ∃ i, v ∈ (Fin.snoc ω P : Fin (M + 1) → Finset V) i := by
  rcases h with hv | ⟨i, hi⟩
  · rcases hsub v hv with hv | hv
    · exact .inr ⟨Fin.last M, by simpa using hv⟩
    · exact .inl hv
  · exact .inr ⟨i.castSucc, by simpa using hi⟩

/-- One more set of marks, which contains some of the first labels. -/
theorem Descended.snoc {b : ℝ} {Y₀ Y₁ P : Finset V} {m M : ℕ} {ω : Fin M → Finset V}
    (h : Descended row adj H b Y₁ m ω) (hsub : ∀ v ∈ Y₁, v ∈ P ∨ v ∈ Y₀) :
    Descended row adj H b Y₀ m (Fin.snoc ω P : Fin (M + 1) → Finset V) := by
  obtain ⟨Y, hY, hYsub, hfew⟩ := h
  exact ⟨Y, hY, fun v hv ↦ mem_or_mem_snoc hsub (hYsub v hv), fun j hj ↦
    (Nat.cast_le.mpr (card_filter_snoc_le Y P j ω)).trans (hfew j hj)⟩

/-- The coefficients of the weight of the label `v`: `a ^ (i + 1)` for the marks number `i`, with
exponent at most `m + 1`, but `1` in the rows `H`. -/
noncomputable def coef (row : V → R) (H : Finset R) (a : ℝ) (m : ℕ) (v : V) (i : ℕ) : ℝ :=
  if row v ∈ H then 1 else a ^ (min i m + 1)

omit [Fintype R] in
theorem coef_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (v : V) (i : ℕ) : 0 ≤ coef row H a m v i := by
  unfold coef; split_ifs <;> positivity

/-- On success some transversal has a large product of weights. -/
theorem Descended.exists_weight {n b m : ℕ} (hn : Fintype.card R = n) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) {M : ℕ} {ω : Fin M → Finset V} (h : Descended row adj H b ∅ m ω) :
    ∃ Y, Full row adj Y ∧ a ^ (b * m + 2 * n) ≤
      ∏ v ∈ Y, ∑ i : Fin M, coef row H a m v i * (if v ∈ ω i then 1 else 0) := by
  obtain ⟨Y, hY, hsub, hfew⟩ := h
  rw [hn] at hfew
  refine ⟨Y, hY, ?_⟩
  let cost : V → ℕ := fun v ↦ #((range m).filter fun j ↦ ∀ i : Fin M, (i : ℕ) ≤ j → v ∉ ω i)
  let e : V → ℕ := fun v ↦ if row v ∉ H then cost v + 1 else 0
  have hw : ∀ v ∈ Y, a ^ e v ≤ ∑ i : Fin M, coef row H a m v i * (if v ∈ ω i then 1 else 0) := by
    intro v hv
    have hex : ∃ i : Fin M, v ∈ ω i := (hsub v hv).resolve_left (notMem_empty _)
    obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun i : Fin M ↦ v ∈ ω i)
      (fun i ↦ (i : ℕ)) (by simpa [Finset.Nonempty] using hex)
    have hi' : v ∈ ω i := by simpa using hi
    have hc : min (i : ℕ) m ≤ cost v := by
      have : range (min (i : ℕ) m) ⊆
          (range m).filter fun j ↦ ∀ i : Fin M, (i : ℕ) ≤ j → v ∉ ω i := by
        intro j hj
        have hj' := mem_range.mp hj
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun k hk hvk ↦ ?_⟩
        have := hmin k (by simpa using hvk)
        omega
      simpa using card_le_card this
    calc a ^ e v ≤ coef row H a m v i := by
          by_cases hH : row v ∈ H
          · simp [e, coef, hH]
          · simp only [e, coef, hH, not_false_eq_true, ite_true, ite_false]
            exact pow_le_pow_of_le_one ha.le ha1 (by omega)
      _ = coef row H a m v i * (if v ∈ ω i then 1 else 0) := by simp [hi']
      _ ≤ _ := single_le_sum (f := fun i : Fin M ↦
          coef row H a m v i * (if v ∈ ω i then 1 else 0))
          (fun i _ ↦ mul_nonneg (coef_nonneg ha.le m v i) (indicator_nonneg _)) (mem_univ i)
  have hcost : ∑ v ∈ Y, e v ≤ b * m + 2 * n := by
    have hswap : ∑ v ∈ Y.filter (row · ∉ H), cost v = ∑ j ∈ range m,
        #(Y.filter fun v ↦ row v ∉ H ∧ ∀ i : Fin M, (i : ℕ) ≤ j → v ∉ ω i) := by
      simp only [cost, ← filter_filter]
      simp only [card_filter]; exact sum_comm
    have hgeo : ∀ m : ℕ, ∑ j ∈ range m, (n : ℝ) / 2 ^ (j + 1) = n - n / 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; field_simp; ring
    have hr : ((∑ v ∈ Y.filter (row · ∉ H), cost v : ℕ) : ℝ) ≤ b * m + n := by
      rw [hswap]
      push_cast
      calc _ ≤ ∑ j ∈ range m, ((b : ℝ) + (n : ℝ) / 2 ^ (j + 1)) :=
            sum_le_sum fun j hj ↦ hfew j (mem_range.mp hj)
        _ = b * m + (n - n / 2 ^ m) := by
            rw [sum_add_distrib, hgeo]; simp [mul_comm]
        _ ≤ _ := by
            have : (0 : ℝ) ≤ n / 2 ^ m := by positivity
            linarith
    have hr' : ∑ v ∈ Y.filter (row · ∉ H), cost v ≤ b * m + n := by exact_mod_cast hr
    have hY' : #(Y.filter (row · ∉ H)) ≤ n := (card_filter_le _ _).trans (hY.card.trans hn).le
    rw [← sum_filter, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  calc a ^ (b * m + 2 * n) ≤ a ^ ∑ v ∈ Y, e v := pow_le_pow_of_le_one ha.le ha1 hcost
    _ = ∏ v ∈ Y, a ^ e v := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ _ := by gcongr with v hv; exact hw v hv

variable [Fintype V]

/-- The probability of the complement. -/
theorem sum_prob_not {p f : ℝ} {C : Finset V → Prop} [DecidablePred C]
    (h : ∑ P : Finset V, prob p P * (if C P then 1 else 0) ≤ f) :
    1 - f ≤ ∑ P : Finset V, prob p P * (if ¬ C P then 1 else 0) := by
  have : ∑ P : Finset V, prob p P * (if ¬ C P then 1 else 0)
      = 1 - ∑ P : Finset V, prob p P * (if C P then 1 else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    refine (sum_congr rfl fun P _ ↦ ?_).trans (sum_prob p)
    by_cases hC : C P <;> simp [hC]
  linarith

variable {p : ℕ → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1)

include h0 h1

theorem mean_indicator_nonneg {m : ℕ} (E : (Fin m → Finset V) → Prop) :
    0 ≤ mean p fun ω ↦ if E ω then 1 else 0 :=
  sum_nonneg fun _ _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ prob_nonneg (h0 _) (h1 _) _)
    (indicator_nonneg _)

/-- If a condition on the last marks holds with probability `a`, and then the other marks succeed
with probability `s`, then all together succeed with probability `a s`. -/
theorem mul_le_mean_succ {m : ℕ} {a s : ℝ} (hs : 0 ≤ s) {C : Finset V → Prop}
    [DecidablePred C] {E : (Fin (m + 1) → Finset V) → Prop}
    (ha : a ≤ ∑ P : Finset V, prob (p m) P * (if C P then 1 else 0))
    (h : ∀ P, C P → s ≤ mean p fun ω : Fin m → Finset V ↦ if E (Fin.snoc ω P) then 1 else 0) :
    a * s ≤ mean p fun ω ↦ if E ω then 1 else 0 := by
  rw [mean_succ]
  refine (mul_le_mul_of_nonneg_right ha hs).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun P _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg (h0 m) (h1 m) P)
  split_ifs with hP
  · rw [one_mul]; exact h P hP
  · rw [zero_mul]; exact mean_indicator_nonneg h0 h1 _

/-- **All stages succeed with the product of their probabilities.** -/
theorem descend {b : ℝ} {N : ℕ} (hstep : ∀ j < N, ∀ Y₀, Full row adj Y₀ →
      1 - (3 / 8 : ℝ) ^ (j + 2) ≤
        ∑ P : Finset V, prob (p j) P * (if Improves row adj H b j Y₀ P then 1 else 0)) :
    ∀ m ≤ N, ∀ Y₀, Full row adj Y₀ → 1 - ∑ j ∈ range m, (3 / 8 : ℝ) ^ (j + 2) ≤
      mean p fun ω : Fin m → Finset V ↦ if Descended row adj H b Y₀ m ω then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ Y₀ hY
    have : ∀ ω : Fin 0 → Finset V, Descended row adj H b Y₀ 0 ω :=
      fun ω ↦ ⟨Y₀, hY, fun v hv ↦ .inl hv, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    simp [mean, this]
  | succ m ih =>
    intro hm Y₀ hY
    set S := ∑ j ∈ range m, (3 / 8 : ℝ) ^ (j + 2) with hS
    have hS1 : S ≤ 9 / 40 := sum_stage_fail m
    have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ by positivity
    have hf0 : (0 : ℝ) ≤ (3 / 8) ^ (m + 2) := by positivity
    rw [sum_range_succ]
    refine le_trans (by nlinarith) (mul_le_mean_succ h0 h1 (s := 1 - S) (by linarith)
      (hstep m (by omega) Y₀ hY) fun P ⟨Y₁, hY₁, hsub, hfew⟩ ↦ ?_)
    refine (ih (by omega) Y₁ hY₁).trans (mean_mono h0 h1 fun ω ↦ indicator_mono fun hω ↦ ?_)
    obtain ⟨Y, hYf, hYsub, hYfew⟩ := hω
    refine ⟨Y, hYf, fun v hv ↦ mem_or_mem_snoc hsub (hYsub v hv), fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (Nat.cast_le.mpr (card_filter_snoc_le Y P j ω)).trans (hYfew j hj)
    · refine (Nat.cast_le.mpr (card_le_card fun v hv ↦ ?_)).trans hfew
      obtain ⟨hvY, hvH, hv⟩ := mem_filter.mp hv
      have hvP : v ∉ P := by simpa using hv (Fin.last j) (by simp)
      rcases hYsub v hvY with hv1 | ⟨i, hi⟩
      · exact mem_filter.mpr ⟨hv1, hvH, hvP⟩
      · exact absurd hi (by simpa using hv i.castSucc (by simp))

/-- **The count.** If the stages succeed with probability at least `σ`, the mean weight of a label
is at most `q`, and the labels in the rows `H` are marked somewhere with probability at most `K`,
then there are at least `a ^ (b m + 2 n) σ / (K ^ #H q ^ (n - #H))` independent transversals. -/
theorem count_of_success {n b m M : ℕ} (hn : Fintype.card R = n) {a σ q K : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1)
    (hσ : σ ≤ mean p fun ω : Fin M → Finset V ↦ if Descended row adj H b ∅ m ω then 1 else 0)
    (hq : ∑ i : Fin M, a ^ (min (i : ℕ) m + 1) * p i ≤ q) (hK : ∑ i : Fin M, p i ≤ K) :
    a ^ (b * m + 2 * n) * σ ≤ K ^ #H * q ^ (n - #H) * #(univ.filter (Full row adj)) := by
  have hw : ∀ Y : Finset V, Full row adj Y →
      ∏ v ∈ Y, ∑ i : Fin M, coef row H a m v i * p i ≤ K ^ #H * q ^ (n - #H) := by
    intro Y hY
    calc _ ≤ ∏ v ∈ Y, (if row v ∈ H then K else q) := by
          refine prod_le_prod₀ (fun v _ ↦ sum_nonneg fun i _ ↦
            mul_nonneg (coef_nonneg ha.le m v i) (h0 i)) fun v _ ↦ ?_
          unfold coef
          split_ifs
          · simpa using hK
          · exact hq
      _ = ∏ r ∈ Y.image row, (if r ∈ H then K else q) :=
          (prod_image (f := fun r ↦ if r ∈ H then K else q) fun u hu v hv e ↦
            (hY.1 u hu v hv).2 e).symm
      _ = ∏ r, (if r ∈ H then K else q) := by
          congr 1; exact eq_univ_of_forall fun r ↦ mem_image.mpr (hY.2 r)
      _ = _ := by
          rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
            filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, hn]
  have hs : ∀ (ω : Fin M → Finset V) (Y : Finset V),
      0 ≤ ∏ v ∈ Y, ∑ i : Fin M, coef row H a m v i * (if v ∈ ω i then 1 else 0) := fun ω Y ↦
    prod_nonneg fun v _ ↦ sum_nonneg fun i _ ↦
      mul_nonneg (coef_nonneg ha.le m v i) (indicator_nonneg _)
  calc _ ≤ a ^ (b * m + 2 * n) * mean p fun ω : Fin M → Finset V ↦
          if Descended row adj H b ∅ m ω then 1 else 0 :=
        mul_le_mul_of_nonneg_left hσ (by positivity)
    _ = mean p fun ω : Fin M → Finset V ↦
          a ^ (b * m + 2 * n) * if Descended row adj H b ∅ m ω then 1 else 0 :=
        (mean_mul_left _ _).symm
    _ ≤ mean p fun ω : Fin M → Finset V ↦ ∑ Y ∈ univ.filter (Full row adj),
          ∏ v ∈ Y, ∑ i : Fin M, coef row H a m v i * (if v ∈ ω i then 1 else 0) := by
        refine mean_mono h0 h1 fun ω ↦ ?_
        split_ifs with hω
        · obtain ⟨Y, hY, hle⟩ := hω.exists_weight hn ha ha1
          rw [mul_one]
          exact hle.trans (single_le_sum (fun Y _ ↦ hs ω Y) (mem_filter.mpr ⟨mem_univ Y, hY⟩))
        · rw [mul_zero]; exact sum_nonneg fun Y _ ↦ hs ω Y
    _ = ∑ Y ∈ univ.filter (Full row adj), ∏ v ∈ Y, ∑ i : Fin M, coef row H a m v i * p i := by
        rw [mean_sum]
        exact sum_congr rfl fun Y _ ↦ mean_prod_sum p (fun v i ↦ coef row H a m v i) Y
    _ ≤ ∑ Y ∈ univ.filter (Full row adj), K ^ #H * q ^ (n - #H) :=
        sum_le_sum fun Y hY ↦ hw Y (mem_filter.mp hY).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end ShortRows
