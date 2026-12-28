import Main

/-!
# Finite product probability

`Sys I L` of System.lean is used only through its row weights `α`: `S.E` is the mean for the product
law of independent variables `x i`, `i : I`, with values in `L`. This file has independence, the
probability of events, and the local lemma (Lemma 7.7 of the paper, part 1, for functions `1_B`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

/-- independent variables with the laws `p i` -/
def prodSys {I L : Type*} [Fintype I] [Fintype L] (p : I → L → ℝ) (p0 : ∀ i x, 0 ≤ p i x)
    (p1 : ∀ i, ∑ x, p i x = 1) : Sys I L where
  α := p
  α0 := p0
  α1 := p1
  C _ _ _ _ := False
  symm _ _ _ _ h := h
  irr _ _ _ h := h
  load _ _ := by simp

namespace Sys
variable {I L : Type*} [Fintype I] [Fintype L] (S : Sys I L)

lemma Dep.mono {A B : Finset I} {F : (I → L) → ℝ} (h : Dep A F) (hAB : A ⊆ B) : Dep B F :=
  fun z z' hz => h z z' fun i hi => hz i (hAB hi)

lemma Dep.mul {A : Finset I} {F G : (I → L) → ℝ} (hF : Dep A F) (hG : Dep A G) :
    Dep A fun z => F z * G z := fun z z' h => by
  change F z * G z = F z' * G z'
  rw [hF z z' h, hG z z' h]

lemma Dep.prod {ι : Type*} {A : Finset I} (s : Finset ι) {F : ι → (I → L) → ℝ}
    (h : ∀ i ∈ s, Dep A (F i)) : Dep A fun z => ∏ i ∈ s, F i z :=
  fun z z' hz => prod_congr rfl fun i hi => h i hi z z' hz

lemma Dep.comp {A : Finset I} {F : (I → L) → ℝ} (h : Dep A F) (g : ℝ → ℝ) :
    Dep A fun z => g (F z) := fun z z' hz => congrArg g (h z z' hz)

lemma dep_univ (F : (I → L) → ℝ) : Dep univ F :=
  fun z z' h => congrArg F (funext fun i => h i (mem_univ i))

lemma dep_const (A : Finset I) (c : ℝ) : Dep (L := L) A fun _ => c := fun _ _ _ => rfl

/-- indicator -/
def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
lemma ind_false {p : Prop} (h : ¬ p) : ind p = 0 := ite_eq_right h
lemma ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  by_cases h : p
  · rw [ind_true h, ind_false (not_not.2 h)]; norm_num
  · rw [ind_false h, ind_true h]; norm_num
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma dep_ind {A : Finset I} {B : (I → L) → Prop}
    (h : ∀ z z' : I → L, (∀ i ∈ A, z i = z' i) → (B z ↔ B z')) : Dep A fun z => ind (B z) :=
  fun z z' hz => ind_congr (h z z' hz)

/-! ### Linearity and order -/

lemma E_sub (G G' : (I → L) → ℝ) : S.E (fun z => G z - G' z) = S.E G - S.E G' := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma E_mul_const (G : (I → L) → ℝ) (c : ℝ) : S.E (fun z => G z * c) = S.E G * c := by
  simp only [E, sum_mul, mul_assoc]

lemma E_fsum {ι : Type*} (s : Finset ι) (G : ι → (I → L) → ℝ) :
    S.E (fun z => ∑ i ∈ s, G i z) = ∑ i ∈ s, S.E (G i) := by
  simp only [E, mul_sum]
  exact sum_comm

/-- Only words of positive weight matter. -/
lemma E_mono_supp {G G' : (I → L) → ℝ} (h : ∀ z, (∀ i, S.α i (z i) ≠ 0) → G z ≤ G' z) :
    S.E G ≤ S.E G' := by
  refine sum_le_sum fun z _ => ?_
  by_cases hz : ∀ i, S.α i (z i) ≠ 0
  · exact mul_le_mul_of_nonneg_left (h z hz) (S.wt0 z)
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have : S.wt z = 0 := prod_eq_zero (mem_univ i) hi
    rw [this, zero_mul, zero_mul]

lemma E_le_of {G : (I → L) → ℝ} {c : ℝ} (h : ∀ z, G z ≤ c) : S.E G ≤ c :=
  (S.E_mono h).trans_eq (S.E_const c)

lemma le_E_of {G : (I → L) → ℝ} {c : ℝ} (h : ∀ z, c ≤ G z) : c ≤ S.E G :=
  (S.E_const c).symm.trans_le (S.E_mono h)

lemma abs_E_le (G : (I → L) → ℝ) : |S.E G| ≤ S.E fun z => |G z| := by
  unfold E
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (S.wt0 z)]

/-! ### One variable at a time -/

/-- mean over the variable `i` -/
def Av (i : I) (G : (I → L) → ℝ) (z : I → L) : ℝ := ∑ x, S.α i x * G (update z i x)

lemma E_Av (i : I) (G : (I → L) → ℝ) : S.E (S.Av i G) = S.E G := (S.E_update i G).symm

lemma Av_mono {i : I} {G G' : (I → L) → ℝ} (h : ∀ z, G z ≤ G' z) (z : I → L) :
    S.Av i G z ≤ S.Av i G' z :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (S.α0 i x)

lemma Av_const (i : I) (c : ℝ) (z : I → L) : S.Av i (fun _ => c) z = c := by
  unfold Av; rw [← sum_mul, S.α1, one_mul]

lemma Av_nonneg {i : I} {G : (I → L) → ℝ} (h : ∀ z, 0 ≤ G z) (z : I → L) : 0 ≤ S.Av i G z :=
  sum_nonneg fun x _ => mul_nonneg (S.α0 i x) (h _)

/-- A factor that does not depend on `i` can be taken out. -/
lemma Av_mul {i : I} {A : Finset I} (hi : i ∉ A) {F : (I → L) → ℝ} (hF : Dep A F)
    (G : (I → L) → ℝ) (z : I → L) : S.Av i (fun z => F z * G z) z = F z * S.Av i G z := by
  unfold Av
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : F (update z i x) = F z := hF _ _ fun j hj =>
    update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
  beta_reduce
  rw [h]; ring

lemma M_congr (T : Finset I) (F : (I → L) → ℝ) {y y' : I → L} (h : ∀ i ∈ T, y i = y' i) :
    S.M T F y = S.M T F y' := by
  unfold M; congr 1; funext z; congr 1; funext i
  by_cases hi : i ∈ T
  · rw [piecewise_eq_of_mem _ _ _ hi, piecewise_eq_of_mem _ _ _ hi, h i hi]
  · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi]

lemma dep_M (T : Finset I) (F : (I → L) → ℝ) : Dep T (S.M T F) := fun _ _ h => S.M_congr T F h

/-- Functions of disjoint sets of variables are independent. -/
lemma E_indep {A B : Finset I} (hAB : Disjoint A B) {F G : (I → L) → ℝ} (hF : Dep A F)
    (hG : Dep B G) : S.E (fun z => F z * G z) = S.E F * S.E G := by
  have h1 : ∀ y, S.M B F y = S.E F := fun y => by
    unfold M; congr 1; funext z
    exact hF _ _ fun i hi => piecewise_eq_of_notMem _ _ _ (disjoint_left.1 hAB hi)
  have h2 := S.E_tower B F hG
  simp only [h1] at h2
  rw [← h2, S.E_smul]

/-! ### Events -/

/-- probability -/
def Pr (B : (I → L) → Prop) : ℝ := S.E fun z => ind (B z)

lemma Pr_nonneg (B : (I → L) → Prop) : 0 ≤ S.Pr B := S.E0 fun _ => ind_nonneg _

lemma Pr_le_one (B : (I → L) → Prop) : S.Pr B ≤ 1 := S.E_le_of fun _ => ind_le_one _

lemma Pr_mono {B B' : (I → L) → Prop} (h : ∀ z, B z → B' z) : S.Pr B ≤ S.Pr B' :=
  S.E_mono fun z => ind_mono (h z)

lemma Pr_or (B B' : (I → L) → Prop) : S.Pr (fun z => B z ∨ B' z) ≤ S.Pr B + S.Pr B' := by
  unfold Pr
  rw [← S.E_add]
  refine S.E_mono fun z => ?_
  by_cases h : B z <;> by_cases h' : B' z <;> simp [ind, h, h']

/-- union bound -/
lemma Pr_exists {ι : Type*} (s : Finset ι) (B : ι → (I → L) → Prop) :
    S.Pr (fun z => ∃ i ∈ s, B i z) ≤ ∑ i ∈ s, S.Pr (B i) := by
  unfold Pr
  rw [← S.E_fsum]
  refine S.E_mono fun z => ?_
  by_cases h : ∃ i ∈ s, B i z
  · obtain ⟨i, hi, hB⟩ := h
    rw [ind_true ⟨i, hi, hB⟩, ← ind_true hB]
    exact single_le_sum (f := fun i => ind (B i z)) (fun i _ => ind_nonneg _) hi
  · rw [ind_false h]
    exact sum_nonneg fun i _ => ind_nonneg _

lemma Pr_exists_le {ι : Type*} (s : Finset ι) (B : ι → (I → L) → Prop) {c : ℝ}
    (h : ∀ i ∈ s, S.Pr (B i) ≤ c) : S.Pr (fun z => ∃ i ∈ s, B i z) ≤ s.card * c :=
  (S.Pr_exists s B).trans ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))

/-- Markov's inequality for an exponential -/
lemma Pr_markov {Y : (I → L) → ℝ} {t u b : ℝ} (t0 : 0 ≤ t)
    (h : S.E (fun z => Real.exp (t * Y z)) ≤ Real.exp b) :
    S.Pr (fun z => u < Y z) ≤ Real.exp (b - t * u) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ h
  unfold Pr
  rw [← S.E_mul_const]
  refine S.E_mono fun z => ?_
  by_cases hz : u < Y z
  · rw [ind_true hz, one_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz.le t0)
  · rw [ind_false hz, zero_mul]
    exact (Real.exp_pos _).le

/-! ### The local lemma -/

variable {ι : Type*} (B : ι → (I → L) → Prop)

/-- none of the events in `s` occurs -/
def none (s : Finset ι) (z : I → L) : ℝ := ind (∀ i ∈ s, ¬ B i z)

omit [Fintype I] [Fintype L] in
lemma none_nonneg (s : Finset ι) (z : I → L) : 0 ≤ none B s z := ind_nonneg _

omit [Fintype I] [Fintype L] in
lemma none_insert (s : Finset ι) (i : ι) (z : I → L) :
    none B (insert i s) z = none B s z - ind (B i z) * none B s z := by
  unfold none
  have : (∀ j ∈ insert i s, ¬ B j z) ↔ (¬ B i z ∧ ∀ j ∈ s, ¬ B j z) := by simp
  rw [ind_congr this, ind_and, ind_not]; ring

omit [Fintype I] [Fintype L] in
lemma none_mono {s t : Finset ι} (h : s ⊆ t) (z : I → L) : none B t z ≤ none B s z :=
  ind_mono fun hz i hi => hz i (h hi)

/-- **Local lemma.** The event `B i` depends on the variables in `vb i`. If
`P(B i) ∏_(v ∈ vb i) q v ≤ x i` and `q v ≥ ∏ (1 - x i)⁻¹` over the events that involve `v`, then
no event occurs with positive probability, and conditional on this a function `f ≥ 0` of the
variables in `A` has mean at most `(∏_(v ∈ A) q v) E f`. -/
theorem local_lemma [Fintype ι] (vb : ι → Finset I) (x : ι → ℝ) (q : I → ℝ)
    (dep : ∀ i, Dep (vb i) fun z => ind (B i z)) (x0 : ∀ i, 0 ≤ x i) (x1 : ∀ i, x i < 1)
    (hq : ∀ v, ∏ i ∈ univ.filter (fun i => v ∈ vb i), (1 - x i)⁻¹ ≤ q v)
    (hx : ∀ i, S.Pr (B i) * ∏ v ∈ vb i, q v ≤ x i) (s : Finset ι) :
    0 < S.E (none B s) ∧ ∀ (A : Finset I) (f : (I → L) → ℝ), (∀ z, 0 ≤ f z) → Dep A f →
      S.E (fun z => f z * none B s z) ≤ (∏ v ∈ A, q v) * S.E f * S.E (none B s) := by
  have f1 : ∀ i, 1 ≤ (1 - x i)⁻¹ := fun i =>
    (one_le_inv₀ (by linarith [x1 i])).2 (by linarith [x0 i])
  have q1 : ∀ v, 1 ≤ q v := fun v => le_trans (one_le_prod₀ fun i _ => f1 i) (hq v)
  induction s using Finset.strongInduction with
  | H s ih =>
  -- excluding one more event
  have step : ∀ t i, i ∉ t → insert i t ⊆ s →
      (1 - x i) * S.E (none B t) ≤ S.E (none B (insert i t)) := by
    intro t i hi hs
    have ht : t ⊂ s := (ssubset_insert hi).trans_subset hs
    have h1 := (ih t ht).2 (vb i) (fun z => ind (B i z)) (fun _ => ind_nonneg _) (dep i)
    have h2 : S.E (none B (insert i t))
        = S.E (none B t) - S.E (fun z => ind (B i z) * none B t z) := by
      rw [← S.E_sub]; congr 1; funext z; exact none_insert B t i z
    have h3 := mul_le_mul_of_nonneg_right (hx i) (ih t ht).1.le
    unfold Pr at h3
    rw [h2]; nlinarith
  -- excluding the events of `t`
  have chain : ∀ r t : Finset ι, Disjoint r t → r ∪ t ⊆ s →
      (∏ i ∈ r, (1 - x i)) * S.E (none B t) ≤ S.E (none B (r ∪ t)) := by
    intro r
    induction r using Finset.induction_on with
    | empty => intro t _ _; simp
    | @insert i r hi ihr =>
      intro t hd hs
      rw [disjoint_insert_left] at hd
      rw [insert_union] at hs ⊢
      have h1 := ihr t hd.2 ((subset_insert _ _).trans hs)
      have h2 := step (r ∪ t) i (by simp [hi, hd.1]) hs
      rw [prod_insert hi, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (by linarith [x1 i])).trans h2
  have pos : 0 < S.E (none B s) := by
    have h := chain s ∅ (disjoint_empty_right _) (by simp)
    rw [union_empty] at h
    refine lt_of_lt_of_le ?_ h
    have : S.E (none B ∅) = 1 := by
      unfold none
      simp only [notMem_empty, false_implies, implies_true]
      rw [ind_true trivial]; exact S.E_const 1
    rw [this, mul_one]
    exact prod_pos fun i _ => by linarith [x1 i]
  refine ⟨pos, fun A f f0 hf => ?_⟩
  -- the events that involve `A`, and the rest
  let s₁ := s.filter fun i => ¬ Disjoint (vb i) A
  let s₂ := s.filter fun i => Disjoint (vb i) A
  have hs : s₁ ∪ s₂ = s := by
    rw [union_comm]; exact filter_union_filter_not_eq _ _
  have hd : Disjoint s₁ s₂ := (disjoint_filter_filter_not s s _).symm
  have h1 : S.E (fun z => f z * none B s z) ≤ S.E f * S.E (none B s₂) := by
    refine (S.E_mono fun z => mul_le_mul_of_nonneg_left
      (none_mono B (filter_subset _ s : s₂ ⊆ s) z) (f0 z)).trans_eq ?_
    refine S.E_indep (B := s₂.biUnion vb) ?_ hf ?_
    · rw [disjoint_biUnion_right]
      exact fun i hi => (mem_filter.1 hi).2.symm
    · refine dep_ind fun z z' hz => forall₂_congr fun i hi => ?_
      have h := dep i z z' fun v hv => hz v (mem_biUnion.2 ⟨i, hi, hv⟩)
      by_cases h1 : B i z <;> by_cases h2 : B i z' <;> simp [ind, h1, h2] at h ⊢
  have h2 : (∏ i ∈ s₁, (1 - x i)) * S.E (none B s₂) ≤ S.E (none B s) := by
    have := chain s₁ s₂ hd hs.le
    rwa [hs] at this
  have h3 : ∏ i ∈ s₁, (1 - x i)⁻¹ ≤ ∏ v ∈ A, q v := by
    have e : ∏ v ∈ A, ∏ i ∈ univ.filter (fun i => v ∈ vb i), (1 - x i)⁻¹
        = ∏ i, ∏ v ∈ A, if v ∈ vb i then (1 - x i)⁻¹ else 1 := by
      rw [prod_comm]
      exact prod_congr rfl fun v _ => prod_filter _ _
    have g1 : ∀ i, ∀ v ∈ A, 1 ≤ if v ∈ vb i then (1 - x i)⁻¹ else 1 := fun i v _ => by
      split_ifs
      · exact f1 i
      · exact le_rfl
    calc ∏ i ∈ s₁, (1 - x i)⁻¹
        ≤ ∏ i ∈ s₁, ∏ v ∈ A, if v ∈ vb i then (1 - x i)⁻¹ else 1 := by
          refine prod_le_prod₀ (fun i _ => zero_le_one.trans (f1 i)) fun i hi => ?_
          obtain ⟨v, hv, hvA⟩ := not_disjoint_iff.1 (mem_filter.1 hi).2
          have h := prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.2 hvA)
            (fun v hv => zero_le_one.trans (g1 i v (singleton_subset_iff.2 hvA hv)))
            (fun v hv _ => g1 i v hv)
          rwa [prod_singleton, ite_eq_left hv] at h
      _ ≤ ∏ i, ∏ v ∈ A, if v ∈ vb i then (1 - x i)⁻¹ else 1 :=
          prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
            (fun i _ => zero_le_one.trans (one_le_prod₀ (g1 i))) fun i _ _ => one_le_prod₀ (g1 i)
      _ = _ := e.symm
      _ ≤ _ := prod_le_prod₀ (fun v _ => prod_nonneg fun i _ => zero_le_one.trans (f1 i))
          fun v _ => hq v
  have h4 : S.E (none B s₂) ≤ (∏ i ∈ s₁, (1 - x i)⁻¹) * S.E (none B s) := by
    rw [prod_inv_distrib, ← div_eq_inv_mul, le_div_iff₀ (prod_pos fun i _ => by linarith [x1 i]),
      mul_comm]
    exact h2
  have h5 := h4.trans (mul_le_mul_of_nonneg_right h3 pos.le)
  calc _ ≤ _ := h1
    _ ≤ S.E f * ((∏ v ∈ A, q v) * S.E (none B s)) := mul_le_mul_of_nonneg_left h5 (S.E0 f0)
    _ = _ := by ring

/-- The law conditional on none of the events. -/
theorem exists_law [Fintype ι] (vb : ι → Finset I) (x : ι → ℝ) (q : I → ℝ)
    (dep : ∀ i, Dep (vb i) fun z => ind (B i z)) (x0 : ∀ i, 0 ≤ x i) (x1 : ∀ i, x i < 1)
    (hq : ∀ v, ∏ i ∈ univ.filter (fun i => v ∈ vb i), (1 - x i)⁻¹ ≤ q v)
    (hx : ∀ i, S.Pr (B i) * ∏ v ∈ vb i, q v ≤ x i) :
    ∃ P : (I → L) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, P z ≠ 0 → (∀ i, ¬ B i z) ∧ ∀ v, S.α v (z v) ≠ 0) ∧
      ∀ (A : Finset I) (f : (I → L) → ℝ), (∀ z, 0 ≤ f z) → Dep A f →
        ∑ z, P z * f z ≤ (∏ v ∈ A, q v) * S.E f := by
  obtain ⟨pos, h⟩ := S.local_lemma B vb x q dep x0 x1 hq hx univ
  refine ⟨fun z => S.wt z * none B univ z / S.E (none B univ), fun z =>
    div_nonneg (mul_nonneg (S.wt0 z) (none_nonneg B _ z)) pos.le, ?_, fun z hz => ?_,
    fun A f f0 hf => ?_⟩
  · rw [← sum_div]; exact div_self pos.ne'
  · have h1 : S.wt z * none B univ z ≠ 0 := fun h0 => hz (by beta_reduce; rw [h0, zero_div])
    refine ⟨fun i hi => right_ne_zero_of_mul h1 ?_, fun v hv => left_ne_zero_of_mul h1 ?_⟩
    · exact ind_false fun h0 => h0 i (mem_univ i) hi
    · exact prod_eq_zero (mem_univ v) hv
  · have h1 := h A f f0 hf
    rw [← div_le_iff₀ pos] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold E
    rw [sum_div]
    exact sum_congr rfl fun z _ => by ring

/-- **Rare events.** One event for each variable `v`, which depends on the variables in `nb v`. -/
theorem rare_law (B : I → (I → L) → Prop) (nb : I → Finset I) {m : ℕ} {p₀ : ℝ} (m1 : 1 ≤ m)
    (symm : ∀ u v, u ∈ nb v → v ∈ nb u) (card : ∀ v, (nb v).card ≤ m)
    (dep : ∀ v, Dep (nb v) fun z => ind (B v z)) (p0 : 0 ≤ p₀) (hp : ∀ v, S.Pr (B v) ≤ p₀)
    (small : 4 * (m : ℝ) ^ 2 * p₀ ≤ 1) :
    ∃ P : (I → L) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, P z ≠ 0 → (∀ i, ¬ B i z) ∧ ∀ v, S.α v (z v) ≠ 0) ∧
      ∀ (A : Finset I) (f : (I → L) → ℝ), (∀ z, 0 ≤ f z) → Dep A f →
        ∑ z, P z * f z ≤ (1 + 4 * m * p₀) ^ A.card * S.E f := by
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have hm : 4 * (m : ℝ) * p₀ ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ m) p0) (sub_nonneg.2 m1')]
  have h4 : 4 * p₀ ≤ 1 := by nlinarith
  have base : 0 < 1 - 2 * p₀ := by linarith
  have inv1 : 1 ≤ (1 - 2 * p₀)⁻¹ := (one_le_inv₀ base).2 (by linarith)
  -- the number q
  have b1 : 1 - 2 * m * p₀ ≤ (1 - 2 * p₀) ^ m := by
    have h := one_add_mul_le_pow (a := -(2 * p₀)) (by linarith) m
    calc _ = 1 + (m : ℝ) * -(2 * p₀) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have b2 : (1 - 2 * p₀)⁻¹ ^ m ≤ 1 + 4 * m * p₀ := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos base m)]
    have h1 : 0 ≤ 1 + 4 * m * p₀ := by positivity
    have h2 := mul_le_mul_of_nonneg_left b1 h1
    have h3 : 0 ≤ (m : ℝ) * p₀ := by positivity
    nlinarith
  have b3 : ((1 - 2 * p₀)⁻¹ ^ m) ^ m ≤ 2 := by
    rw [← pow_mul, inv_pow, inv_le_comm₀ (pow_pos base _) (by norm_num)]
    have h := one_add_mul_le_pow (a := -(2 * p₀)) (by linarith) (m * m)
    push_cast at h
    calc (2 : ℝ)⁻¹ ≤ 1 + (m : ℝ) * m * -(2 * p₀) := by nlinarith
      _ ≤ _ := h
      _ = _ := by ring
  have e1 : 1 ≤ (1 - 2 * p₀)⁻¹ ^ m := one_le_pow₀ inv1
  have hq : ∀ v, ∏ i ∈ univ.filter (fun i => v ∈ nb i), (1 - 2 * p₀)⁻¹
      ≤ (1 - 2 * p₀)⁻¹ ^ m := fun v => by
    rw [prod_const]
    refine pow_le_pow_right₀ inv1 ((card_le_card fun i hi => ?_).trans (card v))
    exact symm _ _ (mem_filter.1 hi).2
  have hx : ∀ v, S.Pr (B v) * ∏ _u ∈ nb v, (1 - 2 * p₀)⁻¹ ^ m ≤ 2 * p₀ := fun v => by
    rw [prod_const]
    have h5 : ((1 - 2 * p₀)⁻¹ ^ m) ^ (nb v).card ≤ 2 :=
      (pow_le_pow_right₀ e1 (card v)).trans b3
    have h6 : 0 ≤ ((1 - 2 * p₀)⁻¹ ^ m) ^ (nb v).card := by positivity
    calc _ ≤ p₀ * 2 := mul_le_mul (hp v) h5 h6 p0
      _ = _ := by ring
  obtain ⟨P, h0, h1, h2, h3⟩ := S.exists_law B nb (fun _ => 2 * p₀) (fun _ => (1 - 2 * p₀)⁻¹ ^ m)
    dep (fun _ => by linarith) (fun _ => by linarith) hq hx
  refine ⟨P, h0, h1, h2, fun A f f0 hf => (h3 A f f0 hf).trans ?_⟩
  rw [prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) b2 _) (S.E0 f0)

/-- lower bounds from the upper bounds for the complement -/
lemma law_lower {P : (I → L) → ℝ} (P1 : ∑ z, P z = 1) {A : Finset I} {Q F : ℝ}
    (h : ∀ (f : (I → L) → ℝ), (∀ z, 0 ≤ f z) → Dep A f → ∑ z, P z * f z ≤ Q * S.E f)
    (Q1 : 1 ≤ Q) {f : (I → L) → ℝ} (f0 : ∀ z, 0 ≤ f z) (fF : ∀ z, f z ≤ F) (hf : Dep A f) :
    S.E f - (Q - 1) * F ≤ ∑ z, P z * f z := by
  have h1 := h (fun z => F - f z) (fun z => sub_nonneg.2 (fF z)) fun z z' hz => by
    change F - f z = F - f z'
    rw [hf z z' hz]
  have h2 : ∑ z, P z * (F - f z) = F - ∑ z, P z * f z := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, P1, one_mul]
  have h3 : S.E (fun z => F - f z) = F - S.E f := by rw [S.E_sub, S.E_const]
  rw [h2, h3] at h1
  have h4 : 0 ≤ (Q - 1) * S.E f := mul_nonneg (by linarith) (S.E0 f0)
  nlinarith

end Sys
end
end Thick
