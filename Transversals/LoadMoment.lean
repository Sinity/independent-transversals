module

public import Transversals.Condition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conditional exponential moments of a load

Expand a product of nonnegative increments. Only the coordinates in
each monomial pay the conditioning penalty; other coordinates integrate
to one. Expectations are kept unnormalized on the avoidance event.
-/

namespace Transversals.Batch
open Finset Real
open scoped Classical
noncomputable section

variable {ι α κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem avg_product_all (f : ι → α → ℝ) :
    avg (fun u : ι → α => ∏ i, f i (u i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [← Fintype.prod_sum f, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
    prod_const, card_univ]

variable [Nonempty α]

/-- Under the product law, a monomial supported on a subset factors exactly. -/
theorem avg_product (J : Finset ι) (f : ι → α → ℝ) :
    avg (fun u : ι → α => ∏ i ∈ J, f i (u i)) = ∏ i ∈ J, avg (f i) := by
  let g := fun (i : ι) (x : α) => if i ∈ J then f i x else (1 : ℝ)
  have he (i) : avg (g i) = if i ∈ J then avg (f i) else (1 : ℝ) := by
    by_cases hi : i ∈ J <;> simp [g,hi,avg_const]
  have h := avg_product_all g
  simp_rw [he] at h
  simp only [g,Fintype.prod_ite_mem] at h
  exact h

def load (w : ι → α → ℝ) (u : ι → α) : ℝ := ∑ i, w i (u i)

theorem avg_load (w : ι → α → ℝ) : avg (load w) = ∑ i, avg (w i) := by
  have hs (i : ι) : avg (fun u : ι → α => w i (u i)) = avg (w i) := by
    simpa only [prod_singleton] using avg_product {i} w
  simp_rw [← hs]
  unfold avg load
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

variable {Bad : κ → (ι → α) → Prop} {S : Finset κ} {h : ℝ}

private theorem safe_sum {δ : Type} (s : Finset δ) (f : δ → (ι → α) → ℝ) :
    safeAvg Bad S (fun u => ∑ j ∈ s, f j u) = ∑ j ∈ s, safeAvg Bad S (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [safeAvg]
  | @insert i s hi ih => simp only [sum_insert hi, safeAvg_add, ih]

/-- A single monomial uses no coordinates beyond its own support. -/
theorem Control.monomial (hc : Control Bad S h) (J : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    safeAvg Bad S (fun u => ∏ i ∈ J, f i (u i)) ≤
      (∏ i ∈ J, exp h * avg (f i)) * safeAvg Bad S (fun _ => 1) := by
  have hJ := hc J (fun u => ∏ i ∈ J, f i (u i))
    (fun u => prod_nonneg (fun i _ => hf i (u i)))
    (fun u v he => prod_congr rfl fun i hi => congrArg (f i) (he i hi))
  rw [avg_product, mul_comm h, exp_natCast_mul] at hJ
  rw [prod_mul_distrib, prod_const]
  exact hJ

theorem Control.product (hc : Control Bad S h) (f : ι → α → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) :
    safeAvg Bad S (fun u => ∏ i, (1 + f i (u i))) ≤
      (∏ i, (1 + exp h * avg (f i))) * safeAvg Bad S (fun _ => 1) := by
  simp only [prod_one_add, safe_sum, sum_mul]
  exact sum_le_sum fun J _ => hc.monomial J f hf


/-- First inequality of the conditional moment estimate. -/
theorem Control.exp_load_product (hc : Control Bad S h)
    (w : ι → α → ℝ) (hw : ∀ i x, 0 ≤ w i x) {t : ℝ} (ht : 0 ≤ t) :
    safeAvg Bad S (fun u => exp (t * load w u)) ≤
      (∏ i, (1 + exp h * avg (fun x => exp (t * w i x) - 1))) *
        safeAvg Bad S (fun _ => 1) := by
  have hp := hc.product (fun i x => exp (t * w i x) - 1)
    (fun i x => sub_nonneg.mpr (one_le_exp (mul_nonneg ht (hw i x))))
  simpa only [load, mul_sum, exp_sum, add_sub_cancel] using hp

/-- The chord estimate follows by taking both supporting-line inequalities
at the intermediate value, weighted by the opposite interval lengths. -/
theorem exp_chord {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hxL : x ≤ L) (t : ℝ) :
    exp (t*x) - 1 ≤ ((exp (t*L)-1)/L) * x := by
  have tangent (z : ℝ) : (z - t*x + 1) * exp (t*x) ≤ exp z := by
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    exact add_one_le_exp _
  have h0 := tangent 0
  rw [exp_zero] at h0
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hxL),
    mul_le_mul_of_nonneg_left (tangent (t*L)) hx]

omit [Nonempty α] in
private theorem coordinate_exp {w : α → ℝ} {L t : ℝ} (hL : 0 < L)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ L) (h : ℝ) :
    1 + exp h * avg (fun x => exp (t * w x) - 1) ≤
      exp ((exp h * ((exp (t*L)-1)/L)) * avg w) := by
  have hu := avg_mono fun x => exp_chord hL (hw x).1 (hw x).2 t
  rw [avg_mul_left] at hu
  rw [add_comm, mul_assoc]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hu (exp_pos h).le) _).trans
    (add_one_le_exp _)

/-- Second inequality of (4). The mean is taken before conditioning. -/
theorem Control.exp_load_le (hc : Control Bad S h)
    (w : ι → α → ℝ) {L t : ℝ} (hL : 0 < L)
    (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ L) (ht : 0 ≤ t) :
    safeAvg Bad S (fun u => exp (t * load w u)) ≤
      exp (exp h * (exp (t*L)-1) * avg (load w) / L) *
        safeAvg Bad S (fun _ => 1) := by
  apply (hc.exp_load_product w (fun i x => (hw i x).1) ht).trans
  apply mul_le_mul_of_nonneg_right _ (safeAvg_nonneg _ _ (fun _ => zero_le_one))
  calc
    _ ≤ ∏ i, exp ((exp h * ((exp (t*L)-1)/L)) * avg (w i)) := by
      apply prod_le_prod₀
      · intro i _
        exact add_nonneg zero_le_one (mul_nonneg (exp_pos _).le
          (avg_nonneg fun x => sub_nonneg.mpr (one_le_exp (mul_nonneg ht (hw i x).1))))
      · exact fun i _ => coordinate_exp hL (hw i) h
    _ = _ := by
      rw [← exp_sum, ← mul_sum, avg_load]
      congr 1
      ring


/-- Markov's inequality, in the cross-multiplied form that remains valid
even before positivity of the conditioning probability is known. -/
theorem Control.load_tail (hc : Control Bad S h)
    (w : ι → α → ℝ) {L t : ℝ} (hL : 0 < L)
    (hw : ∀ i x, 0 ≤ w i x ∧ w i x ≤ L) (ht : 0 ≤ t) (T : ℝ) :
    safeAvg Bad S (fun u => if T < load w u then 1 else 0) ≤
      exp (exp h * (exp (t*L)-1) * avg (load w) / L - t*T) *
        safeAvg Bad S (fun _ => 1) := by
  have hp : ∀ u, (if T < load w u then (1 : ℝ) else 0) ≤
      exp (-(t*T)) * exp (t * load w u) := by
    intro u
    rw [← exp_add]
    split
    · rename_i hu
      rw [add_comm, ← sub_eq_add_neg]
      exact one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hu.le ht))
    · exact (exp_pos _).le
  apply (safeAvg_mono Bad S hp).trans
  rw [safeAvg_mul_left, sub_eq_add_neg, add_comm _ (-(t*T)), exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.exp_load_le w hL hw ht) (exp_pos _).le

/-- Local-lemma risk test for any bad event implying a load violation. -/
theorem Control.load_risk (hc : Control Bad S h) (e : κ)
    (w : ι → α → ℝ) {L t T x : ℝ} (hL : 0 < L)
    (hw : ∀ i y, 0 ≤ w i y ∧ w i y ≤ L) (ht : 0 ≤ t)
    (he : ∀ u, Bad e u → T < load w u)
    (hx : exp (exp h * (exp (t*L)-1) * avg (load w) / L - t*T) ≤ x) :
    safeAvg Bad S (fun u => if Bad e u then 1 else 0) ≤
      x * safeAvg Bad S (fun _ => 1) := by
  refine le_trans ?_ ((hc.load_tail w hL hw ht T).trans
    (mul_le_mul_of_nonneg_right hx (safeAvg_nonneg _ _ (fun _ => zero_le_one))))
  apply safeAvg_mono
  intro u
  by_cases hbad : Bad e u
  · simp [hbad, he u hbad]
  · simp only [ite_eq_right hbad]
    split <;> simp

/-- A threshold separated from the inflated mean by b*d has exponential
risk in d/L. The tuning condition is independent of the load and the scale. -/
theorem Control.load_margin (hc : Control Bad S h) (e : κ)
    (w : ι → α → ℝ) {L d C b z T : ℝ} (hL : 0 < L)
    (hw : ∀ i y, 0 ≤ w i y ∧ w i y ≤ L) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (he : ∀ u, Bad e u → T < load w u)
    (hmean : exp h * avg (load w) ≤ C*d)
    (hgap : exp h * avg (load w) + b*d ≤ T)
    (htune : C * (exp z - 1 - z) ≤ b*z/2) :
    safeAvg Bad S (fun u => if Bad e u then 1 else 0) ≤
      exp (-(b*z/2)*d/L) * safeAvg Bad S (fun _ => 1) := by
  apply hc.load_risk e w hL hw (div_nonneg hz hL.le) he
  rw [div_mul_cancel₀ _ hL.ne', exp_le_exp, div_mul_eq_mul_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ hL.le
  have hlo : 0 ≤ exp z - 1 - z := by linarith only [add_one_le_exp z]
  linarith only [mul_le_mul_of_nonneg_right hmean hlo,
    mul_le_mul_of_nonneg_left hgap hz, mul_le_mul_of_nonneg_right htune hd]


/-- The same positive tilt works for every scale and family of variables. -/
theorem exists_load_tilt {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ z : ℝ, 0 < z ∧ C * (exp z - 1 - z) ≤ b*z/2 := by
  let z := min 1 (b / (2*(C+1)))
  have hz : 0 < z := by unfold z; positivity
  have hz1 : |z| ≤ 1 := by rw [abs_of_pos hz]; exact min_le_left _ _
  have hu := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp
    (show z ≤ b / (2*(C+1)) from min_le_right _ _)
  have hv := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hz1)
  refine ⟨z,hz,(mul_le_mul_of_nonneg_left hv hC).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hu hz.le, sq_nonneg z]


/-- The positive rate depends only on the upper bound and the gap,
before any choice of threshold, scale, or conditioning set. -/
theorem exists_load_rate {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι α κ : Type} [Fintype ι] [Fintype α] [Nonempty α]
      (Bad : κ → (ι → α) → Prop) (S : Finset κ)
      (h : ℝ) (e : κ) (w : ι → α → ℝ) (L d T : ℝ),
      Control Bad S h → 0 < L → (∀ i x, 0 ≤ w i x ∧ w i x ≤ L) → 0 ≤ d →
      (∀ u, Bad e u → T < load w u) →
      exp h * avg (load w) ≤ C*d → exp h * avg (load w) + b*d ≤ T →
      safeAvg Bad S (fun u => if Bad e u then 1 else 0) ≤
        exp (-c*d/L) * safeAvg Bad S (fun _ => 1) := by
  obtain ⟨z,hz,htune⟩ := exists_load_tilt hC hb
  refine ⟨b*z/2,by positivity,?_⟩
  intro ι α κ _ _ _ Bad S h e w L d T hc hL hw hd he hmean hgap
  exact hc.load_margin e w hL hw hd hz.le he hmean hgap htune

end
end Transversals.Batch
