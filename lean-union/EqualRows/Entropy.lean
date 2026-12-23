module

public import EqualRows.Capacity
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The entropy form of the greedy bound

Under the assumptions of the capacity form there is a random independent set of `n` vertices that
contains every vertex `x` with probability `q x` and has entropy at least `∑ q x log (1 / q x)`.

For `h : V → ℝ` let `Φ h = log i_n(exp h) - ∑ q x h x`. The capacity form says that
`Φ h ≥ ∑ q x log (1 / q x)`. For `ε > 0` take `h` that minimises `Φ h + ε ∑ h x ^ 2`. The law in
which an independent set `S` has probability proportional to `exp (∑_{x ∈ S} h x)` contains `x` with
probability `q x - 2 ε h x`, and its entropy is `Φ h + 2 ε ∑ h x ^ 2`. A compactness argument
removes `ε`.
-/

@[expose] public section

namespace EqualRows
open Finset Real

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} {q : V → ℝ}

/-- The laws on the independent sets of size `n` with entropy at least `H`. -/
def Laws (G : SimpleGraph V) (n : ℕ) (H : ℝ) : Set (Finset V → ℝ) :=
  {μ | (∀ S, 0 ≤ μ S) ∧ (∀ S, ¬G.IsNIndepSet n S → μ S = 0) ∧ ∑ S, μ S = 1 ∧
    H ≤ ∑ S, negMulLog (μ S)}

theorem isCompact_laws (G : SimpleGraph V) (n : ℕ) (H : ℝ) : IsCompact (Laws G n H) := by
  have closed : IsClosed (Laws G n H) := by
    simp only [Laws, Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ (.inter ?_ ?_))
    · exact isClosed_iInter fun S => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have box : IsCompact (Set.Icc (0 : Finset V → ℝ) 1) := isCompact_Icc
  refine box.of_isClosed_subset closed fun μ hμ => ⟨fun S => hμ.1 S, fun S => ?_⟩
  exact (single_le_sum (fun S _ => hμ.1 S) (mem_univ S)).trans hμ.2.2.1.le

/-- `log i_n(exp h) - ∑ q x h x`. -/
noncomputable def freeEnergy (G : SimpleGraph V) (n : ℕ) (q h : V → ℝ) : ℝ :=
  log (indepSum G n fun x => exp (h x)) - ∑ x, q x * h x

theorem indepSum_exp_pos (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : LightNeighbourhoods G q) (h : V → ℝ) : 0 < indepSum G n fun x => exp (h x) := by
  calc (0 : ℝ) < ∏ x, exp (h x) ^ q x := prod_pos fun x _ => rpow_pos_of_pos (exp_pos (h x)) _
    _ ≤ indepSum G n fun x => q x * exp (h x) :=
        prod_rpow_le_indepSum n hq total light fun x => exp_pos (h x)
    _ ≤ indepSum G n fun x => exp (h x) :=
        indepSum_mono (fun x => mul_nonneg (hq x) (exp_pos _).le) fun x =>
          mul_le_of_le_one_left (exp_pos _).le <|
            (le_add_of_nonneg_right (sum_nonneg fun y _ => hq y)).trans (light x)

/-- The capacity form in terms of `h = log w`. -/
theorem entropy_le_freeEnergy (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : LightNeighbourhoods G q) (h : V → ℝ) :
    ∑ x, negMulLog (q x) ≤ freeEnergy G n q h := by
  have key := prod_div_rpow_le_indepSum hq total light (w := fun x => exp (h x))
    fun x => (exp_pos _).le
  have factor : ∀ x, (exp (h x) / q x) ^ q x = exp (q x * h x + negMulLog (q x)) := by
    intro x
    obtain h0 | h0 := (hq x).eq_or_lt
    · simp [← h0]
    · rw [rpow_def_of_pos (div_pos (exp_pos _) h0), log_div (exp_pos _).ne' h0.ne', log_exp,
        negMulLog]
      congr 1
      ring
  simp only [factor, ← exp_sum, sum_add_distrib] at key
  have := (le_log_iff_exp_le (indepSum_exp_pos hq total light h)).2 key
  rw [freeEnergy]
  linarith

theorem continuous_freeEnergy (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : LightNeighbourhoods G q) : Continuous (freeEnergy G n q) := by
  have : Continuous fun h : V → ℝ => indepSum G n fun x => exp (h x) := by
    unfold indepSum
    fun_prop
  exact (this.log fun h => (indepSum_exp_pos hq total light h).ne').sub (by fun_prop)

/-- For `ε > 0`, the function `Φ h + ε ∑ h x ^ 2` has a minimum. -/
theorem exists_minimiser (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : LightNeighbourhoods G q) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : V → ℝ, ∀ g : V → ℝ,
      freeEnergy G n q h + ε * ∑ x, h x ^ 2 ≤ freeEnergy G n q g + ε * ∑ x, g x ^ 2 := by
  have lower := entropy_le_freeEnergy hq total light
  set H := ∑ x, negMulLog (q x)
  let R := (freeEnergy G n q 0 - H) / ε + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (div_nonneg (sub_nonneg.2 (lower 0)) hε.le)
  refine Continuous.exists_forall_le' (f := fun h => freeEnergy G n q h + ε * ∑ x, h x ^ 2)
    ((continuous_freeEnergy hq total light).add (by fun_prop)) 0 ?_
  filter_upwards [(isCompact_Icc (a := fun _ : V => -R) (b := fun _ => R)).compl_mem_cocompact]
    with g hg
  obtain ⟨x, hx⟩ : ∃ x, R ≤ |g x| := by
    by_contra! h
    exact hg ⟨fun x => (abs_lt.1 (h x)).1.le, fun x => (abs_lt.1 (h x)).2.le⟩
  have h1 : R ≤ g x ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have h2 : g x ^ 2 ≤ ∑ x, g x ^ 2 :=
    single_le_sum (f := fun x => g x ^ 2) (fun x _ => sq_nonneg _) (mem_univ x)
  have h3 : ε * R = freeEnergy G n q 0 - H + ε := by
    simp only [R]
    field_simp
  have := mul_le_mul_of_nonneg_left (h1.trans h2) hε.le
  have := lower g
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    mul_zero, add_zero]
  linarith

open scoped Classical in
/-- At the minimum, the law with weights `exp h` contains `x` with probability `q x - 2 ε h x`. -/
theorem indepSumAt_of_min (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : LightNeighbourhoods G q) {ε : ℝ} {h : V → ℝ} (least : ∀ g : V → ℝ,
      freeEnergy G n q h + ε * ∑ x, h x ^ 2 ≤ freeEnergy G n q g + ε * ∑ x, g x ^ 2) (x : V) :
    indepSumAt G n (fun y => exp (h y)) x / indepSum G n (fun y => exp (h y)) =
      q x - 2 * ε * h x := by
  set w : V → ℝ := fun y => exp (h y) with hw
  have I0 : 0 < indepSum G n w := indepSum_exp_pos hq total light h
  have sums : ∀ (F : V → ℝ → ℝ) (t : ℝ), ∑ y, F y (Function.update h x (h x + t) y) =
      ∑ y, F y (h y) + (F x (h x + t) - F x (h x)) := by
    intro F t
    rw [← add_sum_erase univ _ (mem_univ x), ← add_sum_erase univ (fun y => F y (h y)) (mem_univ x),
      Function.update_self, sum_congr rfl fun y hy => by
        rw [Function.update_of_ne (ne_of_mem_erase hy)]]
    ring
  have hw' : ∀ t, (fun y => exp (Function.update h x (h x + t) y)) =
      Function.update w x (exp t * w x) := by
    intro t
    funext y
    by_cases hy : y = x
    · subst hy
      simp only [Function.update_self, hw, exp_add]
      ring
    · simp [hy, hw]
  let ψ : ℝ → ℝ := fun t => log (indepSum G n w - (1 - exp t) * indepSumAt G n w x) -
    (∑ y, q y * h y + (q x * (h x + t) - q x * h x)) +
    ε * (∑ y, h y ^ 2 + ((h x + t) ^ 2 - h x ^ 2))
  have value : ∀ t, ψ t = freeEnergy G n q (Function.update h x (h x + t)) +
      ε * ∑ y, Function.update h x (h x + t) y ^ 2 := by
    intro t
    rw [freeEnergy, hw', indepSum_update, sums (fun y s => q y * s), sums (fun _ s => s ^ 2)]
  have isMin : IsLocalMin ψ 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [value, value, add_zero, Function.update_eq_self]
    exact least _
  have deriv : HasDerivAt ψ (indepSumAt G n w x / indepSum G n w - q x + ε * (2 * h x)) 0 := by
    have d1 : HasDerivAt (fun t => indepSum G n w - (1 - exp t) * indepSumAt G n w x)
        (indepSumAt G n w x) 0 := by
      have := (((hasDerivAt_exp 0).const_sub 1).mul_const (indepSumAt G n w x)).const_sub
        (indepSum G n w)
      simpa using this
    have d2 := d1.log (by simpa using I0.ne')
    have d3 : HasDerivAt (fun t => ∑ y, q y * h y + (q x * (h x + t) - q x * h x)) (q x) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_add (h x)).const_mul (q x)).sub_const
        (q x * h x)).const_add (∑ y, q y * h y)
      simpa using this
    have d4 : HasDerivAt (fun t => ε * (∑ y, h y ^ 2 + ((h x + t) ^ 2 - h x ^ 2)))
        (ε * (2 * h x)) 0 := by
      have := (((((hasDerivAt_id (0 : ℝ)).const_add (h x)).pow 2).sub_const
        (h x ^ 2)).const_add (∑ y, h y ^ 2)).const_mul ε
      simpa using this
    exact ((d2.sub d3).add d4).congr_deriv (by simp)
  have := isMin.hasDerivAt_eq_zero deriv
  linarith

open scoped Classical in
/-- For every `ε > 0` there is a law with entropy at least `∑ q x log (1 / q x)` whose
probabilities are close to `q`. -/
theorem exists_law_near (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n)
    (light : LightNeighbourhoods G q) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Laws G n (∑ x, negMulLog (q x)), ∑ x, (∑ S with x ∈ S, μ S - q x) ^ 2 ≤
      4 * ε * (freeEnergy G n q 0 - ∑ x, negMulLog (q x)) := by
  obtain ⟨h, least⟩ := exists_minimiser hq total light hε
  have marginal := indepSumAt_of_min hq total light least
  have lower := entropy_le_freeEnergy hq total light h
  set w : V → ℝ := fun y => exp (h y) with hw
  set I := indepSum G n w with hI
  have I0 : 0 < I := indepSum_exp_pos hq total light h
  let μ : Finset V → ℝ := fun S => if G.IsNIndepSet n S then (∏ x ∈ S, w x) / I else 0
  have sum_one : ∑ S, μ S = 1 := by
    simp only [μ, ← sum_filter, ← sum_div]
    exact div_self I0.ne'
  have prob : ∀ x, ∑ S with x ∈ S, μ S = q x - 2 * ε * h x := fun x => by
    rw [← marginal x]
    simp only [μ, ← sum_filter, ← sum_div, filter_filter, indepSumAt, and_comm]
  have entropy : ∑ S, negMulLog (μ S) = freeEnergy G n q h + 2 * ε * ∑ x, h x ^ 2 := by
    have term : ∀ S, negMulLog (μ S) = μ S * log I - ∑ x ∈ S, μ S * h x := by
      intro S
      by_cases hS : G.IsNIndepSet n S
      · have P0 : 0 < ∏ x ∈ S, w x := prod_pos fun x _ => exp_pos _
        have : log (μ S) = ∑ x ∈ S, h x - log I := by
          simp only [μ, ite_eq_left hS]
          rw [log_div P0.ne' I0.ne', log_prod fun x _ => (exp_pos _).ne']
          simp
        rw [negMulLog, this, ← mul_sum]
        ring
      · simp [μ, hS]
    simp only [term, sum_sub_distrib, ← sum_mul, sum_one, one_mul, freeEnergy]
    rw [sum_comm' (t' := univ) (s' := fun x => {S | x ∈ S}) (by simp)]
    simp only [← sum_mul, prob, sub_mul, sum_sub_distrib, mul_sum]
    rw [sub_sub_eq_add_sub, sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc]
    congr 2
    exact sum_congr rfl fun x _ => by ring
  have sq0 : 0 ≤ ∑ x, h x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  refine ⟨μ, ⟨fun S => ?_, fun S hS => ite_eq_right hS, sum_one, ?_⟩, ?_⟩
  · simp only [μ]
    split_ifs
    exacts [div_nonneg (prod_nonneg fun x _ => (exp_pos _).le) I0.le, le_rfl]
  · rw [entropy]
    nlinarith
  · have h0 := least 0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, mul_zero, add_zero] at h0
    calc ∑ x, (∑ S with x ∈ S, μ S - q x) ^ 2 = 4 * ε * (ε * ∑ x, h x ^ 2) := by
          simp only [prob, mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open scoped Classical in
/-- **Entropy form of the greedy bound.** There is a random independent set of `n` vertices that
contains every `x` with probability `q x` and has entropy at least `∑ q x log (1 / q x)`. -/
theorem exists_law (hq : ∀ x, 0 ≤ q x) (total : ∑ x, q x = n) (light : LightNeighbourhoods G q) :
    ∃ μ ∈ Laws G n (∑ x, negMulLog (q x)), ∀ x, ∑ S with x ∈ S, μ S = q x := by
  let F : (Finset V → ℝ) → ℝ := fun μ => ∑ x, (∑ S with x ∈ S, μ S - q x) ^ 2
  obtain ⟨μ₁, h₁, -⟩ := exists_law_near hq total light one_pos
  obtain ⟨μ, hμ, least⟩ := (isCompact_laws G n _).exists_isMinOn ⟨μ₁, h₁⟩
    (show Continuous F by fun_prop).continuousOn
  refine ⟨μ, hμ, ?_⟩
  set C := freeEnergy G n q 0 - ∑ x, negMulLog (q x)
  have C0 : 0 ≤ C := sub_nonneg.2 (entropy_le_freeEnergy hq total light 0)
  have small : F μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨μ', h', hF⟩ := exists_law_near hq total light (ε := δ / (4 * (C + 1))) (by positivity)
    calc F μ ≤ F μ' := least h'
      _ ≤ 4 * (δ / (4 * (C + 1))) * C := hF
      _ = δ * (C / (C + 1)) := by field_simp
      _ ≤ 0 + δ := by
        rw [zero_add]
        exact mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ (by linarith) (by linarith))
  intro x
  have h0 : ∀ x ∈ univ, 0 ≤ (∑ S with x ∈ S, μ S - q x) ^ 2 := fun x _ => sq_nonneg _
  have := (sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm small (sum_nonneg h0)) x (mem_univ x)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end EqualRows
