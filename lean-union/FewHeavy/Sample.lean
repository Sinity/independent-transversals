module

public import ShortRows.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sample of the labels is nearly regular

Every label is marked independently with probability `k / r`. If `k` is of order `n ^ 2 (1 + log
n)`, then with probability at least `0.98` the marked labels are a small copy of the whole system
(`Regular`): no row has many more than `k` marked labels, no two marked labels in conflict have many
more than `k` marked neighbours together, and the numbers of all marked labels and of the marked
labels in a given set `H` are close to their means.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype V]

/-- The mean of `exp (t |P ∩ W|)` on the event that all labels of `U` are marked. -/
theorem sum_prob_exp (p t : ℝ) {U W : Finset V} (h : Disjoint U W) :
    ∑ P : Finset V, prob p P * ((if U ⊆ P then 1 else 0) * Real.exp (t * #(P ∩ W)))
      = p ^ #U * (1 + p * (Real.exp t - 1)) ^ #W := by
  have key : ∀ P : Finset V, (if U ⊆ P then (1 : ℝ) else 0) * Real.exp (t * #(P ∩ W)) =
      ∏ v, if v ∈ P then (if v ∈ W then Real.exp t else 1) else (if v ∈ U then 0 else 1) := by
    intro P
    rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_ite_mem, prod_const, mul_comm t,
      Real.exp_natCast_mul, mul_comm]
    congr 1
    split_ifs with hP
    · refine (prod_eq_one fun v hv ↦ ?_).symm
      rw [ite_eq_right fun hU ↦ (mem_filter.mp hv).2 (hP hU)]
    · obtain ⟨v, h1, h2⟩ := not_subset.mp hP
      exact (prod_eq_zero (mem_filter.mpr ⟨mem_univ v, h2⟩) (by simp [h1])).symm
  simp_rw [key]
  rw [sum_prob_mul_prod]
  have : ∀ v, (p * (if v ∈ W then Real.exp t else 1) + (1 - p) * (if v ∈ U then 0 else 1) : ℝ)
      = (if v ∈ U then p else 1) * (if v ∈ W then 1 + p * (Real.exp t - 1) else 1) := by
    intro v
    by_cases hU : v ∈ U
    · simp [hU, disjoint_left.mp h hU]
    · by_cases hW : v ∈ W
      · simp only [hU, hW, ite_true, ite_false]; ring
      · simp [hU, hW]
  simp_rw [this]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem]
  simp

/-- **Deviations.** Let the mean of `|P ∩ W|` be at most `k a`. A deviation by `k s` from `k a`, up
for `t = δ / 2` and down for `t = -δ / 2`, together with `U ⊆ P`, is unlikely. -/
theorem sum_prob_deviation {p k a s δ t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {U W : Finset V}
    (h : Disjoint U W) (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : δ ≤ s) (has : a * δ ≤ s)
    (ht : |t| = δ / 2) (hm : p * #W ≤ k * a) (hmt : p * #W * t ≤ k * a * t) :
    ∑ P : Finset V, prob p P *
      (if U ⊆ P ∧ k * (a * t + δ / 2 * s) ≤ t * #(P ∩ W) then 1 else 0)
      ≤ p ^ #U * Real.exp (-(k * δ ^ 2 / 4)) := by
  have ht2 : t ^ 2 = δ ^ 2 / 4 := by rw [← sq_abs, ht]; ring
  set z := k * (a * t + δ / 2 * s) with hz
  have h1 : ∀ P : Finset V, (if U ⊆ P ∧ z ≤ t * #(P ∩ W) then (1 : ℝ) else 0) ≤
      Real.exp (-z) * ((if U ⊆ P then 1 else 0) * Real.exp (t * #(P ∩ W))) := by
    intro P
    by_cases hU : U ⊆ P
    · simp only [hU, true_and, ite_true, one_mul, ← Real.exp_add]
      split_ifs with hc
      · exact Real.one_le_exp (by linarith)
      · positivity
    · simp [hU]
  have h2 : Real.exp t - 1 ≤ t + t ^ 2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t) (by linarith))).2
    linarith
  have hb0 : 0 ≤ 1 + p * (Real.exp t - 1) := by nlinarith [Real.exp_pos t]
  have h3 : (1 + p * (Real.exp t - 1)) ^ #W ≤ Real.exp (k * a * t + k * a * t ^ 2) := by
    calc _ ≤ Real.exp (p * (Real.exp t - 1)) ^ #W := by
          gcongr; linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]
      _ = Real.exp (p * #W * (Real.exp t - 1)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := by
          gcongr
          have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p * #W)
          have h5 := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
          linarith
  calc _ ≤ ∑ P : Finset V, prob p P * (Real.exp (-z) * ((if U ⊆ P then 1 else 0) *
          Real.exp (t * #(P ∩ W)))) :=
        sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left (h1 P) (prob_nonneg hp0 hp1 P)
    _ = Real.exp (-z) * (p ^ #U * (1 + p * (Real.exp t - 1)) ^ #W) := by
        rw [← sum_prob_exp p t h, mul_sum]; exact sum_congr rfl fun P _ ↦ by ring
    _ ≤ Real.exp (-z) * (p ^ #U * Real.exp (k * a * t + k * a * t ^ 2)) := by gcongr
    _ = p ^ #U * Real.exp (-z + (k * a * t + k * a * t ^ 2)) := by
        rw [Real.exp_add (-z)]; ring
    _ ≤ _ := by
        gcongr
        rw [hz, ht2]
        have h6 := mul_le_mul_of_nonneg_left has (by positivity : 0 ≤ k * δ)
        have h7 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ k * δ)
        nlinarith

variable [Fintype R]

/-- The set `P` is nearly a system with rows of `k` labels: the union condition holds up to the
factor `1 + 1 / (6 n)`. It has about `k n` labels and not many more than `k h` in `H`. -/
structure Regular (row : V → R) (adj : V → V → Prop) (H : Finset V) (k h : ℝ) (P : Finset V) :
    Prop where
  rows : ∀ s, (#{v ∈ P | row v = s} : ℝ) ≤ k * (1 + 1 / (6 * Fintype.card R))
  union : ∀ x ∈ P, ∀ y ∈ P, adj x y →
    (#{v ∈ P | adj x v ∨ adj y v} : ℝ) ≤ k * (1 + 1 / (6 * Fintype.card R))
  few : (#(P ∩ H) : ℝ) ≤ k * (h + 1 / 12)
  total : k * (Fintype.card R - 1 / 12) ≤ #P

variable {row : V → R} {adj : V → V → Prop} {r : ℕ}

theorem Joint.card_eq (h : Joint row adj r) : (Fintype.card V : ℝ) = r * Fintype.card R := by
  have := h.card_rows univ
  simp only [mem_univ, filter_true, card_univ] at this
  exact_mod_cast this

/-- The set of all labels is regular. -/
theorem Joint.regular_univ (hJ : Joint row adj r) {H : Finset V} {h : ℝ} (hH : #H ≤ h * r) :
    Regular row adj H r h univ := by
  have hr := hJ.r_pos
  have h0 : (r : ℝ) ≤ r * (1 + 1 / (6 * Fintype.card R)) :=
    le_mul_of_one_le_right hr.le (le_add_of_nonneg_right (by positivity))
  refine ⟨fun s ↦ ?_, fun x _ y _ hxy ↦ ?_, ?_, ?_⟩
  · rw [hJ.size s]; exact h0
  · exact (Nat.cast_le.mpr (hJ.union x y hxy)).trans h0
  · rw [univ_inter]; linarith
  · rw [card_univ, hJ.card_eq]; linarith

variable [Nonempty R]

/-- **Most samples are regular**, with a bound for the probability of the others. -/
theorem Joint.sum_prob_not_regular (hJ : Joint row adj r) {H : Finset V} {h k : ℝ}
    (hH : #H ≤ h * r) (hn : h ≤ Fintype.card R) (hk : 24 * Fintype.card R ≤ k) (hkr : k ≤ r) :
    ∑ P : Finset V, prob (k / r) P * (if ¬ Regular row adj H k h P then 1 else 0)
      ≤ 4 * (Fintype.card R * k) ^ 2 * Real.exp (-(k / (576 * Fintype.card R ^ 2))) := by
  set n := Fintype.card R with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := R)
  have hr := hJ.r_pos
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  set p := k / r with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hr).mpr hkr
  have hpr : p * r = k := div_mul_cancel₀ _ hr.ne'
  set δ : ℝ := 1 / (12 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hnδ : n * δ = 1 / 12 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 / 12 := by nlinarith
  have hkδ : 2 ≤ k * δ := by
    calc (2 : ℝ) = 24 * n * δ := by linarith
      _ ≤ _ := by gcongr
  have h6 : 1 / (6 * (n : ℝ)) = 2 * δ := by rw [hδ]; field_simp; norm_num
  have habs : |δ / 2| = δ / 2 := abs_of_pos (by positivity)
  set ε := Real.exp (-(k * δ ^ 2 / 4)) with hε
  have hε' : Real.exp (-(k / (576 * (n : ℝ) ^ 2))) = ε := by
    rw [hε, hδ]; congr 2; field_simp; norm_num
  have hε0 : 0 < ε := Real.exp_pos _
  -- the four ways to fail
  let bad (U W : Finset V) (a s t : ℝ) (P : Finset V) : Prop :=
    U ⊆ P ∧ k * (a * t + δ / 2 * s) ≤ t * #(P ∩ W)
  let Rw (s : R) : Finset V := {v | row v = s}
  let N (x y : V) : Finset V := {v | adj x v ∨ adj y v}
  have b1 : ∀ s, ∑ P, prob p P * (if bad ∅ (Rw s) 1 δ (δ / 2) P then 1 else 0) ≤ ε := by
    intro s
    have hm : p * #(Rw s) ≤ k * 1 := by rw [hJ.size s, hpr, mul_one]
    exact (sum_prob_deviation hp0 hp1 (disjoint_empty_left (Rw s)) hk0.le hδ0 (by linarith)
      le_rfl (one_mul δ).le habs hm (mul_le_mul_of_nonneg_right hm (by positivity))).trans_eq (by
      rw [card_empty, pow_zero, one_mul])
  have b2 : ∀ z : V × V, ∑ P, prob p P * (if adj z.1 z.2 ∧
      bad {z.1, z.2} (N z.1 z.2 \ {z.1, z.2}) 1 δ (δ / 2) P then 1 else 0) ≤ p ^ 2 * ε := by
    rintro ⟨x, y⟩
    by_cases hxy : adj x y
    · have hne : x ≠ y := fun e ↦ hJ.ne x y hxy (congrArg row e)
      have hm : p * #(N x y \ {x, y}) ≤ k * 1 := by
        rw [mul_one, ← hpr]
        gcongr
        exact (card_le_card sdiff_subset).trans (hJ.union x y hxy)
      simp only [hxy, true_and]
      exact (sum_prob_deviation hp0 hp1 (disjoint_sdiff (s := {x, y}) (t := N x y)) hk0.le hδ0
        (by linarith) le_rfl (one_mul δ).le habs hm
        (mul_le_mul_of_nonneg_right hm (by positivity))).trans_eq (by rw [card_pair hne])
    · simp only [hxy, false_and, ite_false, mul_zero, sum_const_zero]; positivity
  have b3 : ∑ P, prob p P * (if bad ∅ H h (1 / 12) (δ / 2) P then 1 else 0) ≤ ε := by
    have hm : p * #H ≤ k * h := by
      calc p * #H ≤ p * (h * r) := by gcongr
        _ = _ := by rw [← hpr]; ring
    exact (sum_prob_deviation hp0 hp1 (disjoint_empty_left H) hk0.le hδ0 (by linarith)
      hδ1 (hnδ ▸ mul_le_mul_of_nonneg_right hn hδ0.le) habs hm
      (mul_le_mul_of_nonneg_right hm (by positivity))).trans_eq (by
      rw [card_empty, pow_zero, one_mul])
  have b4 : ∑ P, prob p P * (if bad ∅ univ n (1 / 12) (-(δ / 2)) P then 1 else 0) ≤ ε := by
    have hm : p * #(univ : Finset V) = k * n := by
      rw [card_univ, hJ.card_eq, ← mul_assoc, hpr]
    exact (sum_prob_deviation hp0 hp1 (disjoint_empty_left univ) hk0.le hδ0 (by linarith)
      hδ1 hnδ.le (by rw [abs_neg, habs]) hm.le (by rw [hm])).trans_eq (by
      rw [card_empty, pow_zero, one_mul])
  have cover : ∀ P : Finset V, (if ¬ Regular row adj H k h P then (1 : ℝ) else 0) ≤
      (∑ s, if bad ∅ (Rw s) 1 δ (δ / 2) P then 1 else 0) +
      (∑ z : V × V, if adj z.1 z.2 ∧ bad {z.1, z.2} (N z.1 z.2 \ {z.1, z.2}) 1 δ (δ / 2) P
        then 1 else 0) +
      (if bad ∅ H h (1 / 12) (δ / 2) P then 1 else 0) +
      (if bad ∅ univ n (1 / 12) (-(δ / 2)) P then 1 else 0) := by
    intro P
    have i1 : ∀ s ∈ univ, (0 : ℝ) ≤ if bad ∅ (Rw s) 1 δ (δ / 2) P then 1 else 0 :=
      fun s _ ↦ indicator_nonneg _
    have i2 : ∀ z ∈ (univ : Finset (V × V)), (0 : ℝ) ≤ if adj z.1 z.2 ∧
        bad {z.1, z.2} (N z.1 z.2 \ {z.1, z.2}) 1 δ (δ / 2) P then 1 else 0 :=
      fun z _ ↦ indicator_nonneg _
    have i3 := indicator_nonneg (bad ∅ H h (1 / 12) (δ / 2) P)
    have i4 := indicator_nonneg (bad ∅ univ n (1 / 12) (-(δ / 2)) P)
    have s1 := sum_nonneg i1
    have s2 := sum_nonneg i2
    by_cases hP : Regular row adj H k h P
    · rw [ite_eq_right (not_not.mpr hP)]; linarith
    rw [ite_eq_left hP]
    by_contra! hcon
    refine hP ⟨fun s ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hb : bad ∅ (Rw s) 1 δ (δ / 2) P := by
        refine ⟨empty_subset _, ?_⟩
        have e : P ∩ Rw s = {v ∈ P | row v = s} := by ext v; simp [Rw]
        rw [e]
        rw [h6] at hlt
        nlinarith
      have := single_le_sum i1 (mem_univ s)
      rw [ite_eq_left hb] at this
      linarith
    · by_contra hlt
      push Not at hlt
      have hb : bad {x, y} (N x y \ {x, y}) 1 δ (δ / 2) P := by
        refine ⟨by simp [insert_subset_iff, hx, hy], ?_⟩
        have e : ({v ∈ P | adj x v ∨ adj y v} : Finset V) ⊆ (P ∩ (N x y \ {x, y})) ∪ {x, y} := by
          intro v hv
          have hv' := mem_filter.mp hv
          by_cases hxyv : v ∈ ({x, y} : Finset V)
          · exact mem_union_right _ hxyv
          · exact mem_union_left _ (mem_inter.mpr ⟨hv'.1, mem_sdiff.mpr
              ⟨mem_filter.mpr ⟨mem_univ v, hv'.2⟩, hxyv⟩⟩)
        have e1 : (#{v ∈ P | adj x v ∨ adj y v} : ℝ) ≤ #(P ∩ (N x y \ {x, y})) + 2 := by
          exact_mod_cast (card_le_card e).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_le_two _))
        rw [h6] at hlt
        nlinarith
      have := single_le_sum i2 (mem_univ (x, y))
      rw [ite_eq_left ⟨hxy, hb⟩] at this
      linarith
    · by_contra hlt
      push Not at hlt
      rw [ite_eq_left (show bad ∅ H h (1 / 12) (δ / 2) P from ⟨empty_subset _, by nlinarith⟩)]
        at hcon
      linarith
    · by_contra hlt
      push Not at hlt
      rw [ite_eq_left (show bad ∅ univ n (1 / 12) (-(δ / 2)) P from
        ⟨empty_subset _, by rw [inter_univ]; nlinarith⟩)] at hcon
      linarith
  have hnk : 1 ≤ (n * k) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hn1 hk1)
  have hnk' : (n : ℝ) ≤ (n * k) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hk1 (by linarith : (0 : ℝ) ≤ n)]
  calc _ ≤ ∑ P : Finset V, prob p P * (_ + _ + _ + _) :=
        sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left (cover P) (prob_nonneg hp0 hp1 P)
    _ = (∑ s, ∑ P, prob p P * (if bad ∅ (Rw s) 1 δ (δ / 2) P then 1 else 0)) +
        (∑ z : V × V, ∑ P, prob p P * (if adj z.1 z.2 ∧
          bad {z.1, z.2} (N z.1 z.2 \ {z.1, z.2}) 1 δ (δ / 2) P then 1 else 0)) +
        (∑ P, prob p P * (if bad ∅ H h (1 / 12) (δ / 2) P then 1 else 0)) +
        ∑ P, prob p P * (if bad ∅ univ n (1 / 12) (-(δ / 2)) P then 1 else 0) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        rw [sum_comm, sum_comm (s := (univ : Finset (V × V)))]
    _ ≤ (∑ _s : R, ε) + (∑ _z : V × V, p ^ 2 * ε) + ε + ε :=
        add_le_add (add_le_add (add_le_add (sum_le_sum fun s _ ↦ b1 s)
          (sum_le_sum fun z _ ↦ b2 z)) b3) b4
    _ = (n + (n * k) ^ 2 + 2) * ε := by
        simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        rw [hJ.card_eq, ← hndef, ← hpr]; ring
    _ ≤ _ := by rw [hε']; gcongr; linarith

end ShortRows
