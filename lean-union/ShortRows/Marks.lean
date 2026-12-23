module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Independent random marks

Every label is marked independently with probability `p`. The probability of a set `P` of marked
labels is `prob p P`, and probabilities of events are finite sums. The main result is the union
bound `sum_prob_certificate_le`.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The probability that exactly the labels in `P` are marked. -/
noncomputable def prob (p : ℝ) (P : Finset V) : ℝ := ∏ v, if v ∈ P then p else 1 - p

theorem prob_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : Finset V) : 0 ≤ prob p P :=
  prod_nonneg fun v _ ↦ by split_ifs <;> linarith

/-- Independence: the mean of a product over the labels is the product of the means. -/
theorem sum_prob_mul_prod (p : ℝ) (f g : V → ℝ) :
    ∑ P : Finset V, prob p P * ∏ v, (if v ∈ P then f v else g v)
      = ∏ v, (p * f v + (1 - p) * g v) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [prob, ← prod_mul_distrib, ← prod_mul_prod_compl P, ← compl_eq_univ_sdiff]
  congr 1
  · exact prod_congr rfl fun v hv ↦ by simp [hv]
  · exact prod_congr rfl fun v hv ↦ by simp [mem_compl.mp hv]

theorem sum_prob (p : ℝ) : ∑ P : Finset V, prob p P = 1 := by
  have := sum_prob_mul_prod (V := V) p (fun _ ↦ 1) fun _ ↦ 1
  simpa using this

/-- The probability that all labels of `U` and no label of `W` are marked. -/
theorem sum_prob_subset_disjoint (p : ℝ) {U W : Finset V} (h : Disjoint U W) :
    ∑ P : Finset V, prob p P * (if U ⊆ P ∧ Disjoint P W then 1 else 0)
      = p ^ #U * (1 - p) ^ #W := by
  have key : ∀ P : Finset V, (if U ⊆ P ∧ Disjoint P W then (1 : ℝ) else 0)
      = ∏ v, if v ∈ P then (if v ∈ W then 0 else 1) else (if v ∈ U then 0 else 1) := by
    intro P
    split_ifs with hP
    · refine (prod_eq_one fun v _ ↦ ?_).symm
      split_ifs with h1 h2 h3
      exacts [absurd h2 (disjoint_left.mp hP.2 h1), rfl, absurd (hP.1 h3) h1, rfl]
    · rw [not_and_or, not_subset, not_disjoint_iff] at hP
      rcases hP with ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩
      · exact (prod_eq_zero (mem_univ v) (by simp [h1, h2])).symm
      · exact (prod_eq_zero (mem_univ v) (by simp [h1, h2])).symm
  simp_rw [key]
  rw [sum_prob_mul_prod]
  have : ∀ v, (p * (if v ∈ W then 0 else 1) + (1 - p) * (if v ∈ U then 0 else 1) : ℝ)
      = (if v ∈ U then p else 1) * (if v ∈ W then 1 - p else 1) := by
    intro v
    by_cases hU : v ∈ U
    · simp [hU, disjoint_left.mp h hU]
    · by_cases hW : v ∈ W <;> simp [hU, hW]
  simp_rw [this]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem]
  simp

/-- The mean of a sum over the sets of labels. -/
theorem sum_pow_card (q : ℝ) : ∑ A : Finset V, q ^ #A = (1 + q) ^ Fintype.card V := by
  have := sum_pow_mul_eq_add_pow q 1 (univ : Finset V)
  simpa [powerset_univ, add_comm] using this

/-- The marking probability `1 - exp (-k / s)`. In a row of `s` labels about `k` are marked. -/
noncomputable def rate (s k : ℝ) : ℝ := 1 - Real.exp (-k / s)

theorem rate_nonneg {s k : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k) : 0 ≤ rate s k := by
  have : Real.exp (-k / s) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hs)
  unfold rate; linarith

theorem rate_le_one (s k : ℝ) : rate s k ≤ 1 := by
  have := Real.exp_pos (-k / s); unfold rate; linarith

theorem rate_le (s k : ℝ) : rate s k ≤ k / s := by
  have := Real.add_one_le_exp (-k / s)
  rw [neg_div] at this
  unfold rate; rw [neg_div]; linarith

theorem one_sub_rate_pow (s k : ℝ) (w : ℕ) : (1 - rate s k) ^ w = Real.exp (-(k * w / s)) := by
  rw [rate, sub_sub_cancel, ← Real.exp_natCast_mul]; congr 1; ring

theorem indicator_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

theorem indicator_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  split_ifs with h1 h2 h2
  exacts [le_rfl, absurd (h h1) h2, zero_le_one, le_rfl]

/-- The union bound over all certificates `(O, B, A)`: disjoint sets `A`, `B` of marked labels and a
large set `W O B A` without marked labels. There are at most `s N` labels. -/
theorem sum_prob_certificate_le {Ω : Type*} [Fintype Ω] {s : ℝ} (hs : 0 < s) {N : ℕ}
    (hV : (Fintype.card V : ℝ) ≤ s * N) {k : ℝ} (hk : 1 ≤ k) (m : ℕ) {w : ℝ}
    (W : Ω → Finset V → Finset V → Finset V) :
    ∑ P : Finset V, prob (rate s k) P * (if ∃ O B A, Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
        A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then 1 else 0)
      ≤ Fintype.card Ω * Real.exp (2 * N) * k ^ m * Real.exp (-(k * w / s)) := by
  set p := rate s k with hp
  have hp0 : 0 ≤ p := rate_nonneg hs.le (by linarith)
  have hp1 : p ≤ 1 := rate_le_one s k
  set E := Real.exp (-(k * w / s)) with hE
  have hq0 : 0 ≤ p / k := by positivity
  -- one certificate
  have one : ∀ (O : Ω) (B A : Finset V),
      ∑ P : Finset V, prob p P * (if Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
        A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then 1 else 0)
      ≤ k ^ m * E * ((p / k) ^ #A * (p / k) ^ #B) := by
    intro O B A
    by_cases h : Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A)
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have : ∀ P : Finset V, (if Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
          A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then (1 : ℝ) else 0)
          = if A ∪ B ⊆ P ∧ Disjoint P (W O B A) then 1 else 0 := fun P ↦ by
        congr 1; simp only [h1, h2, h3, h4, true_and, and_true]
      simp_rw [this]
      rw [sum_prob_subset_disjoint p h2, card_union_of_disjoint h1, one_sub_rate_pow, ← pow_add]
      have e1 : Real.exp (-(k * #(W O B A) / s)) ≤ E := by
        rw [hE]; gcongr
      have e2 : p ^ (#A + #B) ≤ k ^ m * (p / k) ^ (#A + #B) := by
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk h3) (by positivity)
      calc _ ≤ (k ^ m * (p / k) ^ (#A + #B)) * E := by gcongr
        _ = _ := by ring
    · have : ∀ P : Finset V, (if Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
          A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then (1 : ℝ) else 0)
          = 0 := fun P ↦ ite_eq_right fun ⟨a, b, _, _, c, e⟩ ↦ h ⟨a, b, c, e⟩
      simp_rw [this]
      simp only [mul_zero, sum_const_zero]
      positivity
  -- the sum over the sets of labels
  have hsets : ∑ A : Finset V, (p / k) ^ #A ≤ Real.exp N := by
    rw [sum_pow_card]
    have h1 : p / k ≤ 1 / s := by
      rw [div_le_iff₀ (by linarith)]
      calc p ≤ k / s := rate_le s k
        _ = _ := by ring
    calc (1 + p / k) ^ Fintype.card V ≤ Real.exp (p / k) ^ Fintype.card V := by
          gcongr; linarith [Real.add_one_le_exp (p / k)]
      _ = Real.exp (Fintype.card V * (p / k)) := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := by
          gcongr
          calc (Fintype.card V : ℝ) * (p / k)
              ≤ (s * N) * (1 / s) := by gcongr
            _ = _ := by field_simp
  calc _ ≤ ∑ P : Finset V, prob p P * ∑ O : Ω, ∑ B : Finset V, ∑ A : Finset V,
        (if Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
        A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then (1 : ℝ) else 0) := by
        refine sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left ?_ (prob_nonneg hp0 hp1 P)
        have h0 : ∀ O B A, (0 : ℝ) ≤ (if Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
          A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then (1 : ℝ) else 0) :=
          fun O B A ↦ by split_ifs <;> norm_num
        split_ifs with h
        · obtain ⟨O, B, A, h⟩ := h
          refine le_trans ?_ (single_le_sum (fun O _ ↦ sum_nonneg fun B _ ↦ sum_nonneg fun A _ ↦
            h0 O B A) (mem_univ O))
          refine le_trans ?_ (single_le_sum (fun B _ ↦ sum_nonneg fun A _ ↦ h0 O B A) (mem_univ B))
          refine le_trans ?_ (single_le_sum (fun A _ ↦ h0 O B A) (mem_univ A))
          rw [ite_eq_left h]
        · exact sum_nonneg fun O _ ↦ sum_nonneg fun B _ ↦ sum_nonneg fun A _ ↦ h0 O B A
    _ = ∑ O : Ω, ∑ B : Finset V, ∑ A : Finset V, ∑ P : Finset V, prob p P *
        (if Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
        A ∪ B ⊆ P ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun O _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun B _ ↦ sum_comm
    _ ≤ ∑ O : Ω, ∑ B : Finset V, ∑ A : Finset V,
          k ^ m * E * ((p / k) ^ #A * (p / k) ^ #B) :=
        sum_le_sum fun O _ ↦ sum_le_sum fun B _ ↦ sum_le_sum fun A _ ↦ one O B A
    _ = Fintype.card Ω * (k ^ m * E * ((∑ A : Finset V, (p / k) ^ #A) *
          ∑ B : Finset V, (p / k) ^ #B)) := by
        simp only [← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ Fintype.card Ω * (k ^ m * E * (Real.exp N * Real.exp N)) := by
        have : 0 ≤ ∑ A : Finset V, (p / k) ^ #A := sum_nonneg fun A _ ↦ by positivity
        gcongr
    _ = _ := by
        rw [two_mul, Real.exp_add]; ring

/-- The union bound when some labels `K` count as marked in any case. -/
theorem sum_prob_certificate_known_le {Ω : Type*} [Fintype Ω] {s : ℝ} (hs : 0 < s) {N : ℕ}
    (hV : (Fintype.card V : ℝ) ≤ s * N) {k : ℝ} (hk : 1 ≤ k) (m : ℕ) {w : ℝ} (K : Finset V)
    (W : Ω → Finset V → Finset V → Finset V) :
    ∑ P : Finset V, prob (rate s k) P * (if ∃ O B A, Disjoint A B ∧ Disjoint (A ∪ B) (W O B A) ∧
        A ∪ B ⊆ P ∪ K ∧ Disjoint P (W O B A) ∧ #A + #B ≤ m ∧ w ≤ #(W O B A) then 1 else 0)
      ≤ Fintype.card Ω * 4 ^ #K * Real.exp (2 * N) * k ^ m * Real.exp (-(k * w / s)) := by
  have key := sum_prob_certificate_le (Ω := Ω × K.powerset × K.powerset) hs hV hk m (w := w)
    fun o B A ↦ W o.1 (B ∪ o.2.1) (A ∪ o.2.2)
  have hc : (Fintype.card (Ω × K.powerset × K.powerset) : ℝ) = Fintype.card Ω * 4 ^ #K := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, card_powerset, ← mul_pow]
    push_cast; norm_num
  rw [hc] at key
  refine le_trans (sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left (indicator_mono ?_)
    (prob_nonneg (rate_nonneg hs.le (by linarith)) (rate_le_one s k) P)) key
  rintro ⟨O, B, A, h1, h2, h3, h4, h5, h6⟩
  refine ⟨(O, ⟨B ∩ K, mem_powerset.mpr inter_subset_right⟩,
    ⟨A ∩ K, mem_powerset.mpr inter_subset_right⟩), B \ K, A \ K, ?_⟩
  simp only [sdiff_union_inter]
  have hsub : A \ K ∪ B \ K ⊆ A ∪ B := union_subset_union sdiff_subset sdiff_subset
  refine ⟨h1.mono sdiff_subset sdiff_subset, h2.mono_left hsub, fun v hv ↦ ?_, h4, ?_, h6⟩
  · refine (mem_union.mp (h3 (hsub hv))).resolve_right fun hK ↦ ?_
    rcases mem_union.mp hv with h | h <;> exact (mem_sdiff.mp h).2 hK
  · have := card_le_card (sdiff_subset (s := A) (t := K))
    have := card_le_card (sdiff_subset (s := B) (t := K))
    omega

end ShortRows
