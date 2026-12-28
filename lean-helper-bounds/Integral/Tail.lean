import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The tail integral of a piecewise rational profile, against dt/t. Every
piece is a sum of terms k/(u+vt), with an explicit primitive. -/
noncomputable section
namespace Integral
open Filter Set
open scoped Topology

/-- The term k/(u+vt). -/
structure Atom where
  k : ℚ
  u : ℚ
  v : ℚ

/-- Usable on [a,∞). The number u may be negative. -/
def Atom.ok (a : ℚ) (x : Atom) : Bool :=
  decide (x.u ≠ 0) && decide (0 < x.v) && decide (0 < x.u + x.v * a)

def rate (P : List Atom) (t : ℝ) : ℝ := (P.map fun x => (x.k:ℝ) / (x.u + x.v * t)).sum

def prim (P : List Atom) (t : ℝ) : ℝ :=
  (P.map fun x => (x.k / x.u : ℝ) * Real.log (t / (x.u + x.v * t))).sum

def final (P : List Atom) : ℝ := (P.map fun x => (x.k / x.u : ℝ) * Real.log (1 / x.v)).sum

/-- Finitely many pieces, each with its right endpoint, then the terms on the rest.
A knot belongs to the piece on its right. -/
def profile (T : List Atom) : List (ℚ × List Atom) → ℝ → ℝ
  | [], t => rate T t
  | (q, P) :: r, t => if t < q then rate P t else profile T r t

/-- The integral of profile(s)/s from t to infinity. -/
def tail (T : List Atom) : List (ℚ × List Atom) → ℝ → ℝ
  | [], t => final T - prim T t
  | (q, P) :: r, t => if t < q then tail T r q + prim P q - prim P t else tail T r t

def valid (T : List Atom) : ℚ → List (ℚ × List Atom) → Bool
  | a, [] => decide (0 < a) && T.all (Atom.ok a)
  | a, (q, P) :: r => decide (0 < a) && decide (a < q) && P.all (Atom.ok a) && valid T q r

theorem atom_pos {a : ℚ} {x : Atom} (h : x.ok a) {t : ℝ} (ht : a ≤ t) :
    (x.u:ℝ) ≠ 0 ∧ (0:ℝ) < x.v ∧ (0:ℝ) < x.u + x.v * t := by
  simp only [Atom.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2' : (0:ℝ) < x.v := by exact_mod_cast h2
  have h3' : (0:ℝ) < x.u + x.v * a := by exact_mod_cast h3
  exact ⟨by exact_mod_cast h1, h2', by nlinarith⟩

theorem prim_deriv {a : ℚ} (ha : 0 < a) {P : List Atom} (h : P.all (Atom.ok a))
    {t : ℝ} (ht : a ≤ t) : HasDerivAt (prim P) (rate P t / t) t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by exact_mod_cast ha) ht
  induction P with
  | nil =>
    have e : prim [] = fun _ => (0:ℝ) := by funext s; simp [prim]
    rw [e]
    simpa [rate] using hasDerivAt_const t (0:ℝ)
  | cons x P ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hu, hv, hp⟩ := atom_pos h.1 ht
    have d : HasDerivAt (fun s : ℝ => (x.u:ℝ) + x.v * s) x.v t := by
      simpa using ((hasDerivAt_id' t).const_mul (x.v:ℝ)).const_add (x.u:ℝ)
    have q := (((hasDerivAt_id' t).fun_div d hp.ne').log (div_pos ht0 hp).ne').const_mul
      (x.k / x.u : ℝ)
    have s := q.add (ih h.2)
    refine HasDerivAt.congr_deriv (f := prim (x :: P)) s ?_
    change _ + rate P t / t = ((x.k:ℝ) / (x.u + x.v * t) + rate P t) / t
    rw [add_div]
    congr 1
    field_simp
    ring

theorem prim_limit {a : ℚ} {P : List Atom} (h : P.all (Atom.ok a)) :
    Tendsto (prim P) atTop (𝓝 (final P)) := by
  induction P with
  | nil =>
    have e : prim [] = fun _ => (0:ℝ) := by funext s; simp [prim]
    rw [e]
    simp [final]
  | cons x P ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨_, hv, _⟩ := atom_pos h.1 (le_refl (a:ℝ))
    refine Tendsto.add (Tendsto.const_mul _ (Tendsto.log ?_ (one_div_pos.mpr hv).ne')) (ih h.2)
    have e : Tendsto (fun t : ℝ => 1 / ((x.u:ℝ) * t⁻¹ + x.v)) atTop (𝓝 (1 / x.v)) := by
      have := (tendsto_inv_atTop_zero.const_mul (x.u:ℝ)).add_const (x.v:ℝ)
      rw [mul_zero, zero_add] at this
      exact Tendsto.div tendsto_const_nhds this hv.ne'
    apply e.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [show (x.u:ℝ) + x.v * t = (x.u * t⁻¹ + x.v) * t by field_simp]
    rw [mul_comm _ t, ← div_div, div_self ht.ne']

theorem valid_pos {T : List Atom} {a : ℚ} {r} (h : valid T a r) : 0 < a := by
  cases r <;> simp_all [valid]

theorem tail_deriv {T : List Atom} {r} : ∀ {a : ℚ}, valid T a r → ∀ {t : ℝ}, a ≤ t →
    HasDerivWithinAt (tail T r) (-profile T r t / t) (Ici t) t := by
  induction r with
  | nil =>
    intro a h t ht
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have := (prim_deriv h.1 h.2 ht).const_sub (final T)
    simpa only [tail, profile, neg_div] using this.hasDerivWithinAt
  | cons x r ih =>
    obtain ⟨q, P⟩ := x
    intro a h t ht
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, _⟩, hP⟩, hr⟩ := h
    by_cases c : t < q
    · have := (prim_deriv ha hP ht).const_sub (tail T r q + prim P q)
      simp only [profile, c, ite_true]
      rw [neg_div]
      refine (this.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds c] with s hs
      simp only [tail, mem_Iio.mp hs, ite_true]
    · simp only [profile, c, ite_false]
      refine (ih hr (not_lt.mp c)).congr ?_ ?_
      · intro s hs
        simp only [tail, not_lt.mpr ((not_lt.mp c).trans hs), ite_false]
      · simp only [tail, c, ite_false]

theorem tail_cont {T : List Atom} {r} : ∀ {a : ℚ}, valid T a r →
    ContinuousOn (tail T r) (Ici (a:ℝ)) := by
  induction r with
  | nil =>
    intro a h t ht
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ((prim_deriv h.1 h.2 ht).const_sub (final T)).continuousAt.continuousWithinAt
  | cons x r ih =>
    obtain ⟨q, P⟩ := x
    intro a h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, haq⟩, hP⟩, hr⟩ := h
    have haq' : (a:ℝ) ≤ q := by exact_mod_cast haq.le
    rw [← Icc_union_Ici_eq_Ici haq']
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · have c : ContinuousOn (fun t => tail T r q + prim P q - prim P t) (Icc (a:ℝ) q) :=
        fun t ht => ((prim_deriv ha hP ht.1).const_sub _).continuousAt.continuousWithinAt
      refine c.congr fun t ht => ?_
      by_cases e : t < q
      · simp only [tail, e, ite_true]
      · have : t = q := le_antisymm ht.2 (not_lt.mp e)
        subst this
        simp [tail]
    · exact (ih hr).congr fun t ht => by simp only [tail, not_lt.mpr (mem_Ici.mp ht), ite_false]

theorem tail_limit {T : List Atom} {r} : ∀ {a : ℚ}, valid T a r →
    Tendsto (tail T r) atTop (𝓝 0) := by
  induction r with
  | nil =>
    intro a h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [tail] using (prim_limit h.2).const_sub (final T)
  | cons x r ih =>
    obtain ⟨q, P⟩ := x
    intro a h
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    refine (ih h.2).congr' ?_
    filter_upwards [eventually_ge_atTop (q:ℝ)] with t ht
    simp only [tail, not_lt.mpr ht, ite_false]

end Integral
