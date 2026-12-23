module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent coordinates with finitely many values

Coordinates `c : I` with values in finite types `α c` are independent with laws `w c`. `expect w f`
is the expectation of a function of all coordinates, and `prob w P` the probability of an event.

* `expect_piecewise`: coordinates taken from two independent families.
* `expect_prod`: functions of disjoint sets of coordinates are independent.
* `prob_sum_ge_le`: Hoeffding's inequality for functions of disjoint sets of coordinates.
* `exp_neg_le_prob`: a lower bound for the probability that a family of constraints holds. The
  constraints are imposed one coordinate at a time.
* `budget_avoid`: the case where the constraints exclude finitely many bad events.
-/

@[expose] public noncomputable section

namespace ProductLaw

open Finset Real

variable {I : Type*} [Fintype I] [DecidableEq I] {α : I → Type*} [∀ c, Fintype (α c)]

/-- The laws of the coordinates. -/
structure IsLaws (w : ∀ c, α c → ℝ) : Prop where
  nonneg : ∀ c a, 0 ≤ w c a
  sum_eq : ∀ c, ∑ a, w c a = 1

/-- The expectation for independent coordinates with laws `w`. -/
def expect (w : ∀ c, α c → ℝ) (f : (∀ c, α c) → ℝ) : ℝ := ∑ x, (∏ c, w c (x c)) * f x

/-- `f` depends only on the coordinates in `J`. -/
def DependsOn' (f : (∀ c, α c) → ℝ) (J : Finset I) : Prop :=
  ∀ x y, (∀ c ∈ J, x c = y c) → f x = f y

variable {w : ∀ c, α c → ℝ}

/-! ## Expectations -/

theorem expect_add (f g : (∀ c, α c) → ℝ) :
    expect w (fun x ↦ f x + g x) = expect w f + expect w g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_const_mul (r : ℝ) (f : (∀ c, α c) → ℝ) :
    expect w (fun x ↦ r * f x) = r * expect w f := by
  simp only [expect, mul_sum, mul_left_comm]

theorem expect_sum {κ : Type*} (s : Finset κ) (f : κ → (∀ c, α c) → ℝ) :
    expect w (fun x ↦ ∑ e ∈ s, f e x) = ∑ e ∈ s, expect w (f e) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_mono (hw : IsLaws w) {f g : (∀ c, α c) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect w f ≤ expect w g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ ↦ hw.nonneg _ _)

theorem expect_nonneg (hw : IsLaws w) {f : (∀ c, α c) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ expect w f :=
  sum_nonneg fun x _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ hw.nonneg _ _) (h x)

theorem sum_prod_laws (hw : IsLaws w) : ∑ x : ∀ c, α c, ∏ c, w c (x c) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ ↦ univ) w]
  exact prod_eq_one fun c _ ↦ hw.sum_eq c

theorem expect_const (hw : IsLaws w) (r : ℝ) : expect w (fun _ ↦ r) = r := by
  rw [expect, ← sum_mul, sum_prod_laws hw, one_mul]

/-- One coordinate. -/
theorem expect_apply (hw : IsLaws w) (c : I) (g : α c → ℝ) :
    expect w (fun x ↦ g (x c)) = ∑ a, w c a * g a := by
  let v := Function.update w c fun a ↦ w c a * g a
  have h : ∀ x : ∀ c, α c, (∏ i, w i (x i)) * g (x c) = ∏ i, v i (x i) := fun x ↦ by
    rw [← mul_prod_erase univ (fun i ↦ w i (x i)) (mem_univ c),
      ← mul_prod_erase univ (fun i ↦ v i (x i)) (mem_univ c), mul_right_comm]
    simp only [v, Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)])
  rw [expect, sum_congr rfl fun x _ ↦ h x, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ ↦ univ) v, ← mul_prod_erase univ _ (mem_univ c), prod_eq_one, mul_one]
  · simp only [v, Function.update_self]
  · intro i hi
    simp only [v, Function.update_of_ne (ne_of_mem_erase hi)]
    exact hw.sum_eq i

omit [Fintype I] in
theorem IsLaws.piecewise {v : ∀ c, α c → ℝ} (hw : IsLaws w) (hv : IsLaws v) (K : Finset I) :
    IsLaws (K.piecewise w v) :=
  ⟨fun c a ↦ by by_cases hc : c ∈ K <;> simp [hc, hw.nonneg, hv.nonneg],
    fun c ↦ by by_cases hc : c ∈ K <;> simp [hc, hw.sum_eq, hv.sum_eq]⟩

/-- If `x` and `y` are independent with laws `w` and `v`, then the family with the coordinates in
`K` from `x` and the others from `y` has the laws `w` on `K` and `v` outside `K`. -/
theorem expect_piecewise {v : ∀ c, α c → ℝ} (hw : IsLaws w) (hv : IsLaws v) (K : Finset I)
    (f : (∀ c, α c) → ℝ) :
    expect w (fun x ↦ expect v fun y ↦ f (K.piecewise x y)) = expect (K.piecewise w v) f := by
  let e : (∀ c, α c) × (∀ c, α c) → (∀ c, α c) × (∀ c, α c) :=
    fun z ↦ (K.piecewise z.1 z.2, K.piecewise z.2 z.1)
  have he : Function.Involutive e := fun z ↦ by
    refine Prod.ext (funext fun c ↦ ?_) (funext fun c ↦ ?_) <;>
      by_cases hc : c ∈ K <;> simp [e, hc]
  let F : (∀ c, α c) × (∀ c, α c) → ℝ := fun z ↦
    (∏ c, K.piecewise w v c (z.1 c)) * (∏ c, K.piecewise v w c (z.2 c)) * f z.1
  calc expect w (fun x ↦ expect v fun y ↦ f (K.piecewise x y))
      = ∑ z : (∀ c, α c) × (∀ c, α c),
          (∏ c, w c (z.1 c)) * (∏ c, v c (z.2 c)) * f (e z).1 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [expect, mul_sum]
        exact sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ z, F (e z) := sum_congr rfl fun z _ ↦ by
        simp only [F, ← prod_mul_distrib]
        refine congrArg (· * f (e z).1) (prod_congr rfl fun c _ ↦ ?_)
        by_cases hc : c ∈ K <;> simp [e, hc, mul_comm]
    _ = ∑ z, F z := Equiv.sum_comp he.toPerm F
    _ = expect (K.piecewise w v) f := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [F]
        rw [← sum_mul, ← mul_sum, sum_prod_laws (hv.piecewise hw K), mul_one]

/-- Functions of two disjoint sets of coordinates are independent. -/
theorem expect_mul (hw : IsLaws w) {f g : (∀ c, α c) → ℝ} {U V : Finset I}
    (hf : DependsOn' f U) (hg : DependsOn' g V) (h : Disjoint U V) :
    expect w (fun x ↦ f x * g x) = expect w f * expect w g := by
  have h1 : ∀ x y, f (U.piecewise x y) = f x := fun x y ↦ hf _ _ fun c hc ↦ by simp [hc]
  have h2 : ∀ x y, g (U.piecewise x y) = g y := fun x y ↦
    hg _ _ fun c hc ↦ by simp [disjoint_right.mp h hc]
  have h3 := expect_piecewise hw hw U fun x ↦ f x * g x
  simp only [h1, h2, piecewise_same, expect_const_mul] at h3
  exact h3.symm.trans ((congrArg (expect w) (funext fun x ↦ mul_comm _ _)).trans
    ((expect_const_mul _ _).trans (mul_comm _ _)))

/-- Functions of disjoint sets of coordinates are independent. -/
theorem expect_prod (hw : IsLaws w) {κ : Type*} (s : Finset κ) (U : κ → Finset I)
    (disjoint : (s : Set κ).PairwiseDisjoint U) (f : κ → (∀ c, α c) → ℝ)
    (dep : ∀ e ∈ s, DependsOn' (f e) (U e)) :
    expect w (fun x ↦ ∏ e ∈ s, f e x) = ∏ e ∈ s, expect w (f e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact expect_const hw 1
  | insert e s he ih =>
    simp only [prod_insert he]
    rw [expect_mul hw (V := s.biUnion U) (dep e (mem_insert_self e s)) ?_ ?_,
      ih (disjoint.subset (coe_subset.mpr (subset_insert e s)))
        fun j hj ↦ dep j (mem_insert_of_mem hj)]
    · exact fun x y h ↦ prod_congr rfl fun j hj ↦ dep j (mem_insert_of_mem hj) x y fun c hc ↦
        h c (mem_biUnion.mpr ⟨j, hj, hc⟩)
    · exact (disjoint_biUnion_right _ _ _).mpr fun j hj ↦
        disjoint (mem_coe.mpr (mem_insert_self e s)) (mem_coe.mpr (mem_insert_of_mem hj))
          fun h ↦ he (h ▸ hj)

/-! ## Probabilities -/

open scoped Classical

/-- The probability of an event. -/
def prob (w : ∀ c, α c → ℝ) (P : (∀ c, α c) → Prop) : ℝ := expect w fun x ↦ if P x then 1 else 0

theorem prob_nonneg (hw : IsLaws w) (P : (∀ c, α c) → Prop) : 0 ≤ prob w P :=
  expect_nonneg hw fun x ↦ by split_ifs <;> norm_num

theorem prob_mono (hw : IsLaws w) {P Q : (∀ c, α c) → Prop} (h : ∀ x, P x → Q x) :
    prob w P ≤ prob w Q :=
  expect_mono hw fun x ↦ by
    by_cases hx : P x
    · rw [ite_eq_left hx, ite_eq_left (h x hx)]
    · rw [ite_eq_right hx]
      split_ifs <;> norm_num

theorem prob_true (hw : IsLaws w) : prob w (fun _ ↦ True) = 1 := by
  simp only [prob, ite_true]
  exact expect_const hw 1

theorem prob_le_one (hw : IsLaws w) (P : (∀ c, α c) → Prop) : prob w P ≤ 1 :=
  (prob_mono hw fun _ _ ↦ trivial).trans_eq (prob_true hw)

/-- The union bound. -/
theorem prob_exists_le (hw : IsLaws w) {κ : Type*} (s : Finset κ) (P : κ → (∀ c, α c) → Prop) :
    prob w (fun x ↦ ∃ e ∈ s, P e x) ≤ ∑ e ∈ s, prob w (P e) := by
  unfold prob
  rw [← expect_sum]
  refine expect_mono hw fun x ↦ ?_
  have h0 : ∀ e ∈ s, (0 : ℝ) ≤ if P e x then 1 else 0 := fun e _ ↦ by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨e, he, h⟩ := h
    exact (ite_eq_left h).symm.trans_le (single_le_sum h0 he)
  · exact sum_nonneg h0

/-- Hoeffding's lemma. -/
theorem expect_exp_le (hw : IsLaws w) {f : (∀ c, α c) → ℝ} {b : ℝ} (hb : 0 < b)
    (bound : ∀ x, |f x| ≤ b) (mean : expect w f = 0) :
    expect w (fun x ↦ exp (f x)) ≤ exp (b ^ 2 / 2) := by
  have h : ∀ x, exp (f x) ≤ cosh b + sinh b / b * f x := fun x ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp (bound x)
    have h3 := convexOn_exp.2 (Set.mem_univ (-b)) (Set.mem_univ b)
      (div_nonneg (by linarith) (by positivity) : 0 ≤ (b - f x) / (2 * b))
      (div_nonneg (by linarith) (by positivity) : 0 ≤ (b + f x) / (2 * b)) (by field_simp; ring)
    have e1 : (b - f x) / (2 * b) * -b + (b + f x) / (2 * b) * b = f x := by field_simp; ring
    have e2 : (b - f x) / (2 * b) * exp (-b) + (b + f x) / (2 * b) * exp b =
        cosh b + sinh b / b * f x := by
      rw [cosh_eq, sinh_eq]
      field_simp
      ring
    simpa only [smul_eq_mul, e1, e2] using h3
  refine (expect_mono hw h).trans ?_
  rw [expect_add, expect_const hw, expect_const_mul, mean, mul_zero, add_zero]
  exact cosh_le_exp_half_sq b

/-- **Hoeffding's inequality** for functions of disjoint sets of coordinates. The lower tail follows
with `-f`. -/
theorem prob_sum_ge_le (hw : IsLaws w) {κ : Type*} (s : Finset κ) (U : κ → Finset I)
    (disjoint : (s : Set κ).PairwiseDisjoint U) (f : κ → (∀ c, α c) → ℝ)
    (dep : ∀ e ∈ s, DependsOn' (f e) (U e)) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (bound : ∀ e ∈ s, ∀ x, |f e x| ≤ b) (n : ℕ) (hn : #s ≤ n) (hn0 : 0 < n) :
    prob w (fun x ↦ t ≤ ∑ e ∈ s, (f e x - expect w (f e))) ≤
      exp (-(t ^ 2 / (8 * n * b ^ 2))) := by
  rcases ht.eq_or_lt with rfl | ht
  · refine (prob_le_one hw _).trans_eq ?_
    simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  obtain ⟨l, hl⟩ : ∃ l, l = t / (4 * n * b ^ 2) := ⟨_, rfl⟩
  have l0 : 0 < l := hl ▸ by positivity
  have one : ∀ e ∈ s, expect w (fun x ↦ exp (l * (f e x - expect w (f e)))) ≤
      exp (2 * l ^ 2 * b ^ 2) := fun e he ↦ by
    have h1 : -b ≤ expect w (f e) := (expect_const hw (-b)).symm.trans_le
      (expect_mono hw fun x ↦ (abs_le.mp (bound e he x)).1)
    have h2 : expect w (f e) ≤ b :=
      (expect_mono hw fun x ↦ (abs_le.mp (bound e he x)).2).trans_eq (expect_const hw b)
    refine (expect_exp_le hw (b := l * (2 * b)) (by positivity) (fun x ↦ ?_) ?_).trans_eq
      (congrArg exp (by ring))
    · obtain ⟨h3, h4⟩ := abs_le.mp (bound e he x)
      rw [abs_mul, abs_of_pos l0]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) l0.le
    · simp only [sub_eq_add_neg]
      rw [expect_const_mul, expect_add, expect_const hw, add_neg_cancel, mul_zero]
  calc prob w (fun x ↦ t ≤ ∑ e ∈ s, (f e x - expect w (f e)))
      ≤ expect w fun x ↦ exp (-(l * t)) * ∏ e ∈ s, exp (l * (f e x - expect w (f e))) :=
        expect_mono hw fun x ↦ by
          rw [← exp_sum, ← exp_add, ← mul_sum]
          split_ifs with h
          · have := mul_le_mul_of_nonneg_left h l0.le
            exact one_le_exp (by linarith)
          · exact (exp_pos _).le
    _ = exp (-(l * t)) * ∏ e ∈ s, expect w fun x ↦ exp (l * (f e x - expect w (f e))) := by
        rw [expect_const_mul, expect_prod hw s U disjoint
          (fun e x ↦ exp (l * (f e x - expect w (f e)))) fun e he x y h ↦ by
            simp only [dep e he x y h]]
    _ ≤ exp (-(l * t)) * exp (2 * l ^ 2 * b ^ 2) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        refine (prod_le_prod₀ (fun e _ ↦ expect_nonneg hw fun x ↦ (exp_pos _).le) one).trans ?_
        rw [prod_const]
        exact pow_le_pow_right₀ (one_le_exp (by positivity)) hn
    _ = exp (-(t ^ 2 / (8 * n * b ^ 2))) := by
        rw [← exp_natCast_mul, ← exp_add, hl]
        congr 1
        field_simp
        ring

/-! ## Constraints imposed one coordinate at a time -/

/-- A family of constraints: `good S` depends on the coordinates in `S` and gets harder with `S`. -/
structure Hereditary (good : Finset I → (∀ c, α c) → Prop) : Prop where
  empty : ∀ x, good ∅ x
  mono : ∀ S T, S ⊆ T → ∀ x, good T x → good S x
  dep : ∀ S x y, (∀ c ∈ S, x c = y c) → (good S x ↔ good S y)

/-- On the event `P`, a sum of nonnegative functions `g e` of the coordinates in `J e`, where
`i ∈ J e ⊆ S`, is at least `1`, and their expectations with the weights `exp (τ #(J e))` add up to
at most `r`. -/
def Covers (w : ∀ c, α c → ℝ) (τ : ℝ) (S : Finset I) (i : I) (P : (∀ c, α c) → Prop) (r : ℝ) :
    Prop :=
  ∃ (κ : Type) (s : Finset κ) (J : κ → Finset I) (g : κ → (∀ c, α c) → ℝ),
    (∀ e ∈ s, i ∈ J e ∧ J e ⊆ S ∧ DependsOn' (g e) (J e) ∧ ∀ x, 0 ≤ g e x) ∧
    (∀ x, P x → 1 ≤ ∑ e ∈ s, g e x) ∧ ∑ e ∈ s, exp (τ * #(J e)) * expect w (g e) ≤ r

section
variable {τ : ℝ} {S : Finset I} {i : I} {P Q : (∀ c, α c) → Prop} {r r' : ℝ}

theorem Covers.mono (h : Covers w τ S i P r) (hP : ∀ x, Q x → P x) (hr : r ≤ r') :
    Covers w τ S i Q r' := by
  obtain ⟨κ, s, J, g, h1, h2, h3⟩ := h
  exact ⟨κ, s, J, g, h1, fun x hx ↦ h2 x (hP x hx), h3.trans hr⟩

theorem Covers.or (h : Covers w τ S i P r) (h' : Covers w τ S i Q r') :
    Covers w τ S i (fun x ↦ P x ∨ Q x) (r + r') := by
  obtain ⟨κ, s, J, g, h1, h2, h3⟩ := h
  obtain ⟨κ', s', J', g', h1', h2', h3'⟩ := h'
  refine ⟨κ ⊕ κ', s.disjSum s', Sum.elim J J', Sum.elim g g', ?_, fun x hx ↦ ?_, ?_⟩
  · rintro (e | e) he
    exacts [h1 e (inl_mem_disjSum.mp he), h1' e (inr_mem_disjSum.mp he)]
  · rw [sum_disjSum]
    have p := sum_nonneg fun e he ↦ (h1 e he).2.2.2 x
    have p' := sum_nonneg fun e he ↦ (h1' e he).2.2.2 x
    rcases hx with hx | hx
    exacts [le_add_of_le_of_nonneg (h2 x hx) p', le_add_of_nonneg_of_le p (h2' x hx)]
  · rw [sum_disjSum]
    exact add_le_add h3 h3'

theorem Covers.exists_mem {ι : Type} (s : Finset ι) {P : ι → (∀ c, α c) → Prop} {r : ι → ℝ}
    (h : ∀ e ∈ s, Covers w τ S i (P e) (r e)) :
    Covers w τ S i (fun x ↦ ∃ e ∈ s, P e x) (∑ e ∈ s, r e) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Empty, ∅, fun _ ↦ ∅, fun _ _ ↦ 0, by simp, by simp, by simp⟩
  | insert e s he ih =>
    refine ((h e (mem_insert_self e s)).or (ih fun j hj ↦ h j (mem_insert_of_mem hj))).mono
      (fun x hx ↦ ?_) (sum_insert he).ge
    obtain ⟨j, hj, hx⟩ := hx
    rcases mem_insert.mp hj with rfl | hj
    exacts [Or.inl hx, Or.inr ⟨j, hj, hx⟩]

/-- One event that depends on the coordinates in `J`. -/
theorem Covers.of_event (J : Finset I) (hi : i ∈ J) (hJ : J ⊆ S)
    (dep : ∀ x y, (∀ c ∈ J, x c = y c) → (P x ↔ P y)) :
    Covers w τ S i P (exp (τ * #J) * prob w P) :=
  ⟨Unit, {()}, fun _ ↦ J, fun _ x ↦ if P x then 1 else 0, fun _ _ ↦ ⟨hi, hJ,
    fun x y h ↦ if_congr (dep x y h) rfl rfl, fun x ↦ by dsimp only; split_ifs <;> norm_num⟩,
    fun x hx ↦ by simp [hx], (sum_singleton _ _).le⟩

end

/-- The hypothesis of Lemma A: the event that adding `i` to `S` fails is covered at cost at most
`1 - exp (-τ)`. -/
def Budget (w : ∀ c, α c → ℝ) (good : Finset I → (∀ c, α c) → Prop) (τ : ℝ) : Prop :=
  ∀ S, ∀ i ∈ S, Covers w τ S i (fun x ↦ good (S.erase i) x ∧ ¬good S x) (1 - exp (-τ))

variable {good : Finset I → (∀ c, α c) → Prop} {τ : ℝ}

theorem prob_sdiff_le (hw : IsLaws w) (hτ : 0 ≤ τ) (S : Finset I)
    (one : ∀ T ⊆ S, ∀ i ∈ T, prob w (good (T.erase i)) ≤ exp τ * prob w (good T)) (J : Finset I) :
    prob w (good (S \ J)) ≤ exp (τ * #J) * prob w (good S) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [sdiff_insert, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm, exp_add, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (exp_pos τ).le)
    by_cases h : j ∈ S \ J
    · exact one _ sdiff_subset j h
    · rw [erase_eq_of_notMem h]
      exact le_mul_of_one_le_left (prob_nonneg hw _) (one_le_exp hτ)

/-- A function of the coordinates in `J` is independent of the constraints on the others. -/
theorem expect_mul_good (hw : IsLaws w) (hered : Hereditary good) {J : Finset I}
    {f : (∀ c, α c) → ℝ} (dep : DependsOn' f J) (S : Finset I) :
    expect w (fun x ↦ f x * if good (S \ J) x then 1 else 0) =
      expect w f * prob w (good (S \ J)) :=
  expect_mul hw dep (fun x y h ↦ if_congr (hered.dep _ x y h) rfl rfl) disjoint_sdiff

/-- Adding one coordinate. -/
theorem prob_erase_le (hw : IsLaws w) (hered : Hereditary good) (hτ : 0 ≤ τ)
    (budget : Budget w good τ) (S : Finset I) :
    ∀ i ∈ S, prob w (good (S.erase i)) ≤ exp τ * prob w (good S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i hi
    obtain ⟨κ, s, J, g, h1, h2, h3⟩ := budget S i hi
    have hp := prob_nonneg hw (good (S.erase i))
    have fail : prob w (good (S.erase i)) ≤
        prob w (good S) + ∑ e ∈ s, expect w (g e) * prob w (good (S \ J e)) := by
      rw [← sum_congr rfl fun e he ↦ expect_mul_good hw hered (h1 e he).2.2.1 S, ← expect_sum]
      unfold prob
      rw [← expect_add]
      refine expect_mono hw fun x ↦ ?_
      have h0 : 0 ≤ ∑ e ∈ s, g e x * if good (S \ J e) x then 1 else 0 :=
        sum_nonneg fun e he ↦ mul_nonneg ((h1 e he).2.2.2 x) (by split_ifs <;> norm_num)
      by_cases hx : good (S.erase i) x
      · by_cases hS : good S x
        · rw [ite_eq_left hx, ite_eq_left hS]
          linarith
        · have h : ∀ e ∈ s, (g e x * if good (S \ J e) x then 1 else 0) = g e x := fun e he ↦ by
            rw [ite_eq_left (hered.mono _ _ (fun c hc ↦ ?_) x hx), mul_one]
            exact mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp hc).2 (h ▸ (h1 e he).1), (mem_sdiff.mp hc).1⟩
          rw [ite_eq_left hx, ite_eq_right hS, sum_congr rfl h, zero_add]
          exact h2 x ⟨hx, hS⟩
      · rw [ite_eq_right hx]
        exact add_nonneg (by split_ifs <;> norm_num) h0
    have delete : ∀ e ∈ s, prob w (good (S \ J e)) ≤
        exp (τ * #(J e)) * prob w (good (S.erase i)) := fun e he ↦ by
      have h := prob_sdiff_le (good := good) hw hτ (S.erase i)
        (fun T hT ↦ ih T (hT.trans_ssubset (erase_ssubset hi))) (J e)
      rwa [erase_sdiff_comm, erase_eq_of_notMem fun h ↦ (mem_sdiff.mp h).2 (h1 e he).1] at h
    have total : ∑ e ∈ s, expect w (g e) * prob w (good (S \ J e)) ≤
        (1 - exp (-τ)) * prob w (good (S.erase i)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 hp)
      rw [sum_mul]
      refine sum_le_sum fun e he ↦ ?_
      rw [mul_comm (exp _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (delete e he) (expect_nonneg hw (h1 e he).2.2.2)
    have h : exp (-τ) * prob w (good (S.erase i)) ≤ prob w (good S) := by linarith
    calc prob w (good (S.erase i)) = exp τ * (exp (-τ) * prob w (good (S.erase i))) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos τ).le

/-- **Lemma A.** If every step stays within the budget, then all constraints hold with probability
at least `exp (-τ #I)`. -/
theorem exp_neg_le_prob (hw : IsLaws w) (hered : Hereditary good) (hτ : 0 ≤ τ)
    (budget : Budget w good τ) : exp (-(τ * Fintype.card I)) ≤ prob w (good univ) := by
  have h := prob_sdiff_le hw hτ univ (fun T _ ↦ prob_erase_le hw hered hτ budget T) univ
  have h0 : 1 ≤ prob w (good (univ \ univ)) := by
    rw [sdiff_self, ← prob_true hw]
    exact prob_mono hw fun x _ ↦ hered.empty x
  rw [exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _)]
  exact h0.trans h

/-- Under the same hypotheses, a nonnegative function of the coordinates in `J` grows on average by
at most the factor `exp (τ #J)` if all constraints are imposed. -/
theorem expect_good_le (hw : IsLaws w) (hered : Hereditary good) (hτ : 0 ≤ τ)
    (budget : Budget w good τ) (J : Finset I) (f : (∀ c, α c) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (dep : DependsOn' f J) : expect w (fun x ↦ if good univ x then f x else 0) ≤
      exp (τ * #J) * expect w f * prob w (good univ) := by
  have h := prob_sdiff_le hw hτ univ (fun T _ ↦ prob_erase_le hw hered hτ budget T) J
  calc expect w (fun x ↦ if good univ x then f x else 0)
      ≤ expect w fun x ↦ f x * if good (univ \ J) x then 1 else 0 := expect_mono hw fun x ↦ by
        by_cases hx : good univ x
        · rw [ite_eq_left hx, ite_eq_left (hered.mono _ _ sdiff_subset x hx), mul_one]
        · rw [ite_eq_right hx]
          exact mul_nonneg (hf x) (by split_ifs <;> norm_num)
    _ = expect w f * prob w (good (univ \ J)) := expect_mul_good hw hered dep univ
    _ ≤ expect w f * (exp (τ * #J) * prob w (good univ)) :=
        mul_le_mul_of_nonneg_left h (expect_nonneg hw hf)
    _ = _ := by ring

/-- The constraints that no bad event `e` with support `U e ⊆ S` occurs. -/
def avoid {κ : Type} (bad : κ → (∀ c, α c) → Prop) (U : κ → Finset I) (S : Finset I)
    (x : ∀ c, α c) : Prop := ∀ e, U e ⊆ S → ¬bad e x

/-- **The simple case**: finitely many bad events `e` with supports `U e`. -/
theorem budget_avoid (hw : IsLaws w) {κ : Type} [Fintype κ] (bad : κ → (∀ c, α c) → Prop)
    (U : κ → Finset I) (nonempty : ∀ e, (U e).Nonempty)
    (dep : ∀ e x y, (∀ c ∈ U e, x c = y c) → (bad e x ↔ bad e y))
    (budget : ∀ i, ∑ e with i ∈ U e, exp (τ * #(U e)) * prob w (bad e) ≤ 1 - exp (-τ)) :
    Hereditary (avoid bad U) ∧ Budget w (avoid bad U) τ := by
  refine ⟨⟨fun x e h ↦ absurd (subset_empty.mp h) (nonempty e).ne_empty,
    fun S T hST x h e he ↦ h e (he.trans hST), fun S x y h ↦ forall₂_congr fun e he ↦
      not_congr (dep e x y fun c hc ↦ h c (he hc))⟩, fun S i _ ↦ ?_⟩
  refine (Covers.exists_mem (univ.filter fun e ↦ i ∈ U e ∧ U e ⊆ S) fun e he ↦
    Covers.of_event (U e) (mem_filter.mp he).2.1 (mem_filter.mp he).2.2 (dep e)).mono
    (fun x hx ↦ ?_) ?_
  · obtain ⟨h1, h2⟩ := hx
    unfold avoid at h2
    push Not at h2
    obtain ⟨e, he, hb⟩ := h2
    exact ⟨e, mem_filter.mpr ⟨mem_univ e, by_contra fun h ↦ h1 e (subset_erase.mpr ⟨he, h⟩) hb, he⟩,
      hb⟩
  · refine (sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦
      mul_nonneg (exp_pos _).le (prob_nonneg hw (bad e))).trans (budget i)
    exact mem_filter.mpr ⟨mem_univ e, (mem_filter.mp he).2.1⟩

end ProductLaw
