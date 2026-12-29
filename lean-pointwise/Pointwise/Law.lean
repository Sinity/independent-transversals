import Mathlib

/-!
# Laws on finite sets

A law is a weight function with sum one. `E` is the mean. `bind` draws in two steps. `pi p` is the
law of independent variables with the laws `p v`. `Dep A f` says that `f` depends only on the
variables in `A`.
-/

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

/-- indicator -/
def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
lemma ind_false {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h
lemma ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  by_cases h : p <;> simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
lemma ind_all {ι : Type*} (s : Finset ι) (p : ι → Prop) :
    ind (∀ i ∈ s, p i) = ∏ i ∈ s, ind (p i) := by
  unfold ind
  rw [Finset.prod_ite_zero]
  simp
lemma ind_exists_le {ι : Type*} [Fintype ι] (p : ι → Prop) : ind (∃ i, p i) ≤ ∑ i, ind (p i) := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [ind_true ⟨i, hi⟩, ← ind_true hi]
    exact single_le_sum (f := fun i => ind (p i)) (fun i _ => ind_nonneg _) (mem_univ i)
  · rw [ind_false h]; exact sum_nonneg fun i _ => ind_nonneg _
lemma sum_ind {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ∑ i, ind (p i) = ((univ.filter p).card : ℝ) := by
  unfold ind; rw [← sum_boole]; exact sum_congr rfl fun i _ => by congr
lemma sum_ind_eq {ι : Type*} [Fintype ι] (a : ι) (f : ι → ℝ) : ∑ x, ind (x = a) * f x = f a := by
  unfold ind; simp

/-- a probability law on a finite set -/
structure Law (X : Type*) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable {X Y : Type*} [Fintype X] [Fintype Y] (P : Law X)

/-- mean -/
def E (f : X → ℝ) : ℝ := ∑ x, P.w x * f x

lemma E_add (f g : X → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]
lemma E_sub (f g : X → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]
lemma E_smul (c : ℝ) (f : X → ℝ) : P.E (fun x => c * f x) = c * P.E f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring
lemma E_mul_const (c : ℝ) (f : X → ℝ) : P.E (fun x => f x * c) = P.E f * c := by
  simp only [E, sum_mul]; exact sum_congr rfl fun x _ => by ring
lemma E_const (c : ℝ) : P.E (fun _ => c) = c := by
  unfold E; rw [← sum_mul, P.total, one_mul]
lemma E_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E, mul_sum]; exact sum_comm
/-- Only points of positive weight matter. -/
lemma E_mono_supp {f g : X → ℝ} (h : ∀ x, P.w x ≠ 0 → f x ≤ g x) : P.E f ≤ P.E g := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : P.w x = 0
  · rw [hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x)
lemma E_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g := P.E_mono_supp fun x _ => h x
lemma E_congr_supp {f g : X → ℝ} (h : ∀ x, P.w x ≠ 0 → f x = g x) : P.E f = P.E g :=
  le_antisymm (P.E_mono_supp fun x hx => (h x hx).le) (P.E_mono_supp fun x hx => (h x hx).ge)
lemma E_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)
lemma E_le_of {f : X → ℝ} {c : ℝ} (h : ∀ x, P.w x ≠ 0 → f x ≤ c) : P.E f ≤ c :=
  (P.E_mono_supp h).trans_eq (P.E_const c)
lemma le_E_of {f : X → ℝ} {c : ℝ} (h : ∀ x, P.w x ≠ 0 → c ≤ f x) : c ≤ P.E f :=
  (P.E_const c).symm.trans_le (P.E_mono_supp h)
lemma E_ind_le_one (p : X → Prop) : P.E (fun x => ind (p x)) ≤ 1 :=
  P.E_le_of fun _ _ => ind_le_one _
lemma E_ind_eq (a : X) : P.E (fun x => ind (x = a)) = P.w a := by
  unfold E; rw [← sum_ind_eq a P.w]; exact sum_congr rfl fun x _ => mul_comm _ _

/-- point mass -/
def dirac (a : X) : Law X where
  w x := ind (x = a)
  nonneg _ := ind_nonneg _
  total := by simpa using sum_ind_eq a (fun _ => (1 : ℝ))

lemma dirac_E (a : X) (f : X → ℝ) : (dirac a).E f = f a := sum_ind_eq a f

lemma dirac_supp {a x : X} (h : (dirac a).w x ≠ 0) : x = a := by
  by_contra hx; exact h (ind_false hx)

/-- draw `x` from `P`, then a point from `Q x` -/
def bind (Q : X → Law Y) : Law Y where
  w y := ∑ x, P.w x * (Q x).w y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((Q x).nonneg y)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, (Q _).total, mul_one, P.total]

lemma bind_E (Q : X → Law Y) (f : Y → ℝ) : (P.bind Q).E f = P.E fun x => (Q x).E f := by
  simp only [E, bind, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma bind_supp {Q : X → Law Y} {y : Y} (h : (P.bind Q).w y ≠ 0) :
    ∃ x, P.w x ≠ 0 ∧ (Q x).w y ≠ 0 := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

/-- One second step for each outcome of the first one. -/
lemma exists_kernel [Nonempty Y] {R : X → Law Y → Prop} (h : ∀ x, P.w x ≠ 0 → ∃ Q, R x Q) :
    ∃ Q : X → Law Y, ∀ x, P.w x ≠ 0 → R x (Q x) :=
  ⟨fun x => if hx : P.w x ≠ 0 then (h x hx).choose else dirac (Classical.arbitrary Y),
    fun x hx => by beta_reduce; rw [dite_eq_left hx]; exact (h x hx).choose_spec⟩

/-- the law of `g x` -/
def map (g : X → Y) : Law Y := P.bind fun x => dirac (g x)

lemma map_E (g : X → Y) (f : Y → ℝ) : (P.map g).E f = P.E fun x => f (g x) := by
  unfold map; rw [bind_E]; simp only [dirac_E]

lemma map_supp {g : X → Y} {y : Y} (h : (P.map g).w y ≠ 0) : ∃ x, P.w x ≠ 0 ∧ y = g x := by
  obtain ⟨x, hx, hy⟩ := P.bind_supp h
  exact ⟨x, hx, dirac_supp hy⟩

/-! ### Independent variables -/

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β]

/-- independent variables with the laws `p v` -/
def pi (p : V → Law β) : Law (V → β) where
  w x := ∏ v, (p v).w (x v)
  nonneg x := prod_nonneg fun v _ => (p v).nonneg _
  total := by
    rw [← Fintype.prod_sum fun v b => (p v).w b]
    simp only [(p _).total, prod_const_one]

lemma pi_supp {p : V → Law β} {x : V → β} (h : (pi p).w x ≠ 0) (v : V) : (p v).w (x v) ≠ 0 :=
  fun h0 => h (prod_eq_zero (mem_univ v) h0)

lemma pi_E_prod (p : V → Law β) (W : Finset V) (F : V → β → ℝ) :
    (pi p).E (fun x => ∏ v ∈ W, F v (x v)) = ∏ v ∈ W, (p v).E (F v) := by
  have h1 : ∀ x : V → β, ∏ v ∈ W, F v (x v) = ∏ v, if v ∈ W then F v (x v) else 1 := fun x => by
    rw [prod_ite_mem, univ_inter]
  have h2 : ∏ v ∈ W, (p v).E (F v) = ∏ v, (p v).E fun b => if v ∈ W then F v b else 1 := by
    have : ∏ v ∈ W, (p v).E (F v) = ∏ v, if v ∈ W then (p v).E (F v) else 1 := by
      rw [prod_ite_mem, univ_inter]
    rw [this]
    refine prod_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · exact ((p v).E_const 1).symm
  rw [h2]
  unfold E
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [h1, prod_mul_distrib]; rfl

lemma pi_E_single (p : V → Law β) (v : V) (F : β → ℝ) :
    (pi p).E (fun x => F (x v)) = (p v).E F := by
  have h := pi_E_prod p {v} fun _ => F
  simpa using h

end Law

/-! ### Functions of some of the variables -/

section Dep
variable {V β : Type*}

/-- `f` depends only on the variables in `A` -/
def Dep (A : Finset V) (f : (V → β) → ℝ) : Prop := ∀ x y, (∀ v ∈ A, x v = y v) → f x = f y

lemma Dep.mono {A B : Finset V} {f : (V → β) → ℝ} (h : Dep A f) (hAB : A ⊆ B) : Dep B f :=
  fun x y hxy => h x y fun v hv => hxy v (hAB hv)
lemma Dep.mul {A : Finset V} {f g : (V → β) → ℝ} (hf : Dep A f) (hg : Dep A g) :
    Dep A fun x => f x * g x := fun x y h => by
  change f x * g x = f y * g y; rw [hf x y h, hg x y h]
lemma dep_ind {A : Finset V} {B : (V → β) → Prop}
    (h : ∀ x y : V → β, (∀ v ∈ A, x v = y v) → (B x ↔ B y)) : Dep A fun x => ind (B x) :=
  fun x y hxy => ind_congr (h x y hxy)
lemma dep_single (v : V) (F : β → ℝ) : Dep {v} fun x : V → β => F (x v) :=
  fun x y h => by change F (x v) = F (y v); rw [h v (mem_singleton_self v)]
lemma dep_prod (W : Finset V) (F : V → β → ℝ) : Dep W fun x : V → β => ∏ v ∈ W, F v (x v) :=
  fun x y h => prod_congr rfl fun v hv => by rw [h v hv]

variable [Fintype V] [DecidableEq V] [Fintype β]

/-- Functions of disjoint sets of variables are independent. -/
lemma Law.E_indep (p : V → Law β) {A B : Finset V} (hAB : Disjoint A B) {f g : (V → β) → ℝ}
    (hf : Dep A f) (hg : Dep B g) :
    (Law.pi p).E (fun x => f x * g x) = (Law.pi p).E f * (Law.pi p).E g := by
  have e : Function.Involutive fun q : (V → β) × (V → β) =>
      (A.piecewise q.1 q.2, A.piecewise q.2 q.1) := by
    rintro ⟨x, y⟩
    ext v <;> by_cases h : v ∈ A <;> simp [h]
  let W : (V → β) → ℝ := (Law.pi p).w
  have hW : ∀ x y, W (A.piecewise x y) * W (A.piecewise y x) = W x * W y := fun x y => by
    change (∏ v, _) * (∏ v, _) = (∏ v, _) * ∏ v, _
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    by_cases h : v ∈ A
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ h]
    · rw [piecewise_eq_of_notMem _ _ _ h, piecewise_eq_of_notMem _ _ _ h, mul_comm]
  have h := Equiv.sum_comp e.toPerm
    fun q : (V → β) × (V → β) => W q.1 * W q.2 * (f q.1 * g q.1)
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type] at h
  have h1 : ∀ x y : V → β, W (A.piecewise x y) * W (A.piecewise y x)
      * (f (A.piecewise x y) * g (A.piecewise x y)) = (W x * f x) * (W y * g y) := fun x y => by
    rw [hW, hf (A.piecewise x y) x fun v hv => piecewise_eq_of_mem _ _ _ hv,
      hg (A.piecewise x y) y fun v hv => piecewise_eq_of_notMem _ _ _
        fun h => disjoint_left.1 hAB h hv]
    ring
  simp only [h1] at h
  unfold Law.E
  rw [sum_mul_sum, h]
  refine sum_congr rfl fun x _ => ?_
  have h2 : ∑ y, W y = 1 := (Law.pi p).total
  calc _ = W x * (f x * g x) * ∑ y, W y := by rw [h2, mul_one]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

end Dep
end
end Pointwise
