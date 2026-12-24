module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

/-!
# Second derivatives at a maximum

`Tw f c` says that `f` has a derivative near `0`, and that this derivative has the derivative `c`
at `0`. At a local maximum `c ≤ 0` (`Tw.nonpos`).
-/

@[expose] public noncomputable section
open Finset Filter Topology Real
namespace PerfectRows

/-- `f` is differentiable near `0` and has the second derivative `c` at `0`. -/
def Tw (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ HasDerivAt g c 0

theorem Tw.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Tw f a) (hg : Tw g b) :
    Tw (fun t => f t + g t) (a + b) := by
  obtain ⟨f', h1, h2⟩ := hf
  obtain ⟨g', h3, h4⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, h2.fun_add h4⟩
  filter_upwards [h1, h3] with t h1 h3 using h1.fun_add h3

theorem Tw.const_mul {f : ℝ → ℝ} {a : ℝ} (hf : Tw f a) (r : ℝ) : Tw (fun t => r * f t) (r * a) := by
  obtain ⟨f', h1, h2⟩ := hf
  refine ⟨fun t => r * f' t, ?_, h2.const_mul r⟩
  filter_upwards [h1] with t h1 using h1.const_mul r

theorem tw_line (a b : ℝ) : Tw (fun t => a + t * b) 0 :=
  ⟨fun _ => b, Eventually.of_forall fun t => by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a, hasDerivAt_const _ _⟩

theorem tw_sq (r : ℝ) : Tw (fun t => r * t ^ 2) (2 * r) := by
  refine ⟨fun t => 2 * r * t, Eventually.of_forall fun t => ?_, ?_⟩
  · refine ((hasDerivAt_pow 2 t).const_mul r).congr_deriv ?_
    simp; ring
  · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * r)

theorem Tw.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tw (f i) (a i)) :
    Tw (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tw_line 0 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tw.nonpos {f : ℝ → ℝ} {c : ℝ} (h : Tw f c) (hm : IsLocalMax f 0) : c ≤ 0 := by
  obtain ⟨g, h1, h2⟩ := h
  by_contra hc
  push Not at hc
  have e : deriv f =ᶠ[𝓝 0] g := h1.mono fun t ht => ht.deriv
  have e2 : deriv (deriv f) 0 = c := e.deriv_eq.trans h2.deriv
  have h3 : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos (e2 ▸ hc) hm.deriv_eq_zero
    h1.self_of_nhds.continuousAt
  have h4 : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm, h3] with t h5 h6 using le_antisymm h5 h6
  have h5 : deriv (deriv f) 0 = 0 := by
    rw [h4.deriv.deriv_eq]
    simp
  linarith

theorem tw_negMulLog {a b : ℝ} (ha : 0 ≤ a) (hb : a = 0 → b = 0) :
    Tw (fun t => negMulLog (a + t * b)) (-(b ^ 2 / a)) := by
  rcases ha.eq_or_lt with h | h
  · rw [hb h.symm, ← h]
    simpa using tw_line 0 0
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  refine ⟨fun t => (-log (a + t * b) - 1) * b, ?_, ?_⟩
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), a + t * b ≠ 0 :=
      (hl 0).continuousAt.eventually_ne (by simpa using h.ne')
    filter_upwards [h1] with t ht using (hasDerivAt_negMulLog ht).comp t (hl t)
  · have h1 := (((hl 0).log (by simpa using h.ne')).fun_neg.sub_const 1).mul_const b
    refine h1.congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring

theorem tw_log {E E' : ℝ → ℝ} {c : ℝ} (h0 : ∀ t, 0 < E t) (h1 : ∀ t, HasDerivAt E (E' t) t)
    (h2 : HasDerivAt E' c 0) (e0 : E 0 = 1) (e1 : E' 0 = 0) : Tw (fun t => log (E t)) c := by
  refine ⟨fun t => E' t / E t, Eventually.of_forall fun t => (h1 t).log (h0 t).ne', ?_⟩
  refine (h2.fun_div (h1 0) (h0 0).ne').congr_deriv ?_
  rw [e0, e1]; ring

theorem tw_log_sum {ι : Type*} [Fintype ι] {μ ζ : ι → ℝ} (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (h2 : ∑ i, μ i * ζ i = 0) :
    Tw (fun t => log (∑ i, μ i * exp (t * ζ i))) (∑ i, μ i * ζ i ^ 2) := by
  have he : ∀ t x : ℝ, HasDerivAt (fun t : ℝ => exp (t * x)) (exp (t * x) * x) t := fun t x => by
    simpa using ((hasDerivAt_id t).mul_const x).exp
  refine tw_log (E' := fun t => ∑ i, μ i * (exp (t * ζ i) * ζ i)) (fun t => ?_)
    (fun t => HasDerivAt.fun_sum fun i _ => (he t (ζ i)).const_mul (μ i)) ?_ (by simpa using h1)
    (by simpa using h2)
  · have h3 : ∀ i, 0 ≤ μ i * exp (t * ζ i) := fun i => mul_nonneg (h0 i) (exp_pos _).le
    refine lt_of_le_of_ne (sum_nonneg fun i _ => h3 i) fun h4 => ?_
    have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => h3 i).mp h4.symm
    have h6 : ∑ i, μ i = 0 := sum_eq_zero fun i hi =>
      (mul_eq_zero.mp (h5 i hi)).resolve_right (exp_pos _).ne'
    linarith
  · have h3 : HasDerivAt (fun t : ℝ => ∑ i, μ i * (exp (t * ζ i) * ζ i))
        (∑ i, μ i * (exp (0 * ζ i) * ζ i * ζ i)) 0 :=
      HasDerivAt.fun_sum fun i _ => ((he 0 (ζ i)).mul_const (ζ i)).const_mul (μ i)
    refine h3.congr_deriv (sum_congr rfl fun i _ => ?_)
    rw [zero_mul, exp_zero]; ring

end PerfectRows
