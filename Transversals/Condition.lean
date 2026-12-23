module

public import Transversals.Basic

@[expose] public section

/-! Uniform product measure, a support-sensitive conditional estimate and the local lemma. -/

namespace Transversals.Batch
open Finset
open scoped Classical
noncomputable section

variable {Ω ι α κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Uniform expectation. -/
def avg (f : Ω → ℝ) : ℝ := (∑ w, f w) / Fintype.card Ω

/-- Unnormalized expectation on the event of avoiding all bad events in S. -/
def safeAvg (Bad : κ → (ι → α) → Prop) (S : Finset κ) (f : (ι → α) → ℝ) : ℝ :=
  avg fun w => if ∀ e ∈ S, ¬Bad e w then f w else 0

/-- Conditioning on avoidance inflates an observable by at most an exponential
factor in its support size. We cross-multiply to avoid division by probabilities. -/
def Control (Bad : κ → (ι → α) → Prop) (S : Finset κ) (h : ℝ) : Prop :=
  ∀ (J : Finset ι) (f : (ι → α) → ℝ), (∀ w, 0 ≤ f w) →
    (∀ u v : ι → α, (∀ i ∈ J, u i = v i) → f u = f v) →
      safeAvg Bad S f ≤ Real.exp (h * J.card) * avg f * safeAvg Bad S (fun _ => 1)

theorem avg_nonneg {f : Ω → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun w _ => hf w) (by positivity)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

@[simp] theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hn]

theorem avg_add (f g : Ω → ℝ) : avg (fun w => f w + g w) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul_left (c : ℝ) (f : Ω → ℝ) : avg (fun w => c * f w) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

variable (Bad : κ → (ι → α) → Prop) (S : Finset κ)

theorem safeAvg_nonneg {f : (ι → α) → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ safeAvg Bad S f :=
  avg_nonneg fun w => by split <;> simp [hf]

theorem safeAvg_mono {f g : (ι → α) → ℝ} (h : ∀ w, f w ≤ g w) :
    safeAvg Bad S f ≤ safeAvg Bad S g :=
  avg_mono fun w => by split <;> simp [h]

@[simp] theorem safeAvg_empty (f : (ι → α) → ℝ) : safeAvg Bad ∅ f = avg f := by
  simp [safeAvg]

theorem safeAvg_add (f g : (ι → α) → ℝ) :
    safeAvg Bad S (fun w => f w + g w) = safeAvg Bad S f + safeAvg Bad S g := by
  unfold safeAvg
  rw [← avg_add]
  congr 1
  funext w
  split <;> simp

theorem safeAvg_mul_left (c : ℝ) (f : (ι → α) → ℝ) :
    safeAvg Bad S (fun w => c * f w) = c * safeAvg Bad S f := by
  unfold safeAvg
  rw [← avg_mul_left]
  congr 1
  funext w
  split <;> simp

private theorem avg_pair (f g : Ω → ℝ) :
    avg (fun z : Ω × Ω => f z.1 * g z.2) = avg f * avg g := by
  simp only [avg, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, Fintype.card_prod,
    Nat.cast_mul, div_mul_div_comm]

/-- Resample off J by exchanging coordinates between two independent assignments. -/
private def swapOutside (J : Finset ι) :
    Equiv.Perm ((ι → α) × (ι → α)) :=
  let swap := fun z : (ι → α) × (ι → α) =>
    ((fun i => if i ∈ J then z.1 i else z.2 i), (fun i => if i ∈ J then z.2 i else z.1 i))
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [swap, hi]
  ⟨swap, swap, inv, inv⟩


theorem avg_indep [Nonempty α] (J : Finset ι) (f g : (ι → α) → ℝ)
    (hf : ∀ u v : ι → α, (∀ i ∈ J, u i = v i) → f u = f v)
    (hg : ∀ u v : ι → α, (∀ i ∉ J, u i = v i) → g u = g v) :
    avg (fun w => f w * g w) = avg f * avg g := by
  let F := fun z : (ι → α) × (ι → α) => f z.1 * g z.2
  let e : Equiv.Perm ((ι → α) × (ι → α)) := swapOutside J
  calc
    _ = avg (fun z : (ι → α) × (ι → α) => (f z.1 * g z.1) * 1) := by
      rw [avg_pair (fun w => f w * g w) (fun _ => 1), avg_const, mul_one]
    _ = avg (fun z => F (e z)) := by
      congr 1
      funext z
      rw [mul_one]
      exact congrArg₂ (· * ·)
        (hf _ _ fun i hi => by simp [e, swapOutside, hi])
        (hg _ _ fun i hi => by simp [e, swapOutside, hi])
    _ = avg F := by unfold avg; rw [Equiv.sum_comp]
    _ = _ := avg_pair f g

private theorem safeAvg_indep [Nonempty α] (U : κ → Finset ι)
    (hsupp : ∀ e (u v : ι → α), (∀ i ∈ U e, u i = v i) → (Bad e u ↔ Bad e v))
    (J : Finset ι) (f : (ι → α) → ℝ)
    (hf : ∀ u v : ι → α, (∀ i ∈ J, u i = v i) → f u = f v)
    (hsep : ∀ e ∈ S, ∀ i ∈ U e, i ∉ J) :
    safeAvg Bad S f = avg f * safeAvg Bad S (fun _ => 1) := by
  let g := fun w : ι → α => if ∀ e ∈ S, ¬Bad e w then (1 : ℝ) else 0
  have hg : ∀ u v : ι → α, (∀ i ∉ J, u i = v i) → g u = g v := by
    intro u v huv
    have he : (∀ e ∈ S, ¬Bad e u) ↔ (∀ e ∈ S, ¬Bad e v) := by
      apply forall_congr'
      intro e
      apply forall_congr'
      intro he
      exact not_congr (hsupp e u v fun i hi => huv i (hsep e he i hi))
    simp [g, he]
  simpa only [safeAvg, g, mul_ite, mul_one, mul_zero] using avg_indep J f g hf hg

private theorem safeAvg_antitone {R : Finset κ} (hr : R ⊆ S)
    (f : (ι → α) → ℝ) (hf : ∀ w, 0 ≤ f w) : safeAvg Bad S f ≤ safeAvg Bad R f := by
  apply avg_mono
  intro w
  by_cases hs : ∀ e ∈ S, ¬Bad e w
  · have hr' : ∀ e ∈ R, ¬Bad e w := fun e he => hs e (hr he)
    rw [ite_eq_left hs, ite_eq_left hr']
  · rw [ite_eq_right hs]
    split <;> simp [hf]

theorem safeAvg_insert (e : κ) :
    safeAvg Bad (insert e S) (fun _ => 1) +
      safeAvg Bad S (fun w => if Bad e w then 1 else 0) =
        safeAvg Bad S (fun _ => 1) := by
  unfold safeAvg
  rw [← avg_add]
  congr 1
  funext w
  by_cases h : Bad e w <;> simp [h]

/-- Add the events of A one by one. Every test is run on a strict subset of S. -/
private theorem chain (x : κ → ℝ) (h : ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1)
    (test : ∀ T e, e ∉ T → Control Bad T h →
      safeAvg Bad T (fun w => if Bad e w then 1 else 0) ≤
        x e * safeAvg Bad T (fun _ => 1))
    (ih : ∀ T ⊂ S, Control Bad T h)
    (R A : Finset κ) (hs : A ∪ R ⊆ S) (hd : Disjoint A R) :
    (∏ e ∈ A, (1 - x e)) * safeAvg Bad R (fun _ => 1) ≤
      safeAvg Bad (A ∪ R) (fun _ => 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ind =>
    rw [insert_union] at hs ⊢
    have hn : e ∉ A ∪ R := by
      have hr : e ∉ R := fun hr => disjoint_left.mp hd (mem_insert_self _ _) hr
      simp [he, hr]
    have hsub : A ∪ R ⊂ S := ssubset_iff.mpr ⟨e, hn, hs⟩
    have ht := test _ e hn (ih _ hsub)
    have hi := ind hsub.1 (Disjoint.mono_left (subset_insert _ _) hd)
    rw [prod_insert he, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (hx e).2.le)).trans ?_
    linarith only [ht, safeAvg_insert Bad (A ∪ R) e]

variable [Fintype κ]

omit [Fintype ι] in
/-- Charging every support incidence can only shrink a product of factors in [0,1]. -/
theorem support_budget (U : κ → Finset ι) (x : κ → ℝ) (h : ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1)
    (budget : ∀ i, Real.exp (-h) ≤ ∏ e ∈ univ.filter (fun e => i ∈ U e), (1 - x e))
    (J : Finset ι) (A : Finset κ) (ht : ∀ e ∈ A, ∃ i ∈ J, i ∈ U e) :
    Real.exp (-(h * J.card)) ≤ ∏ e ∈ A, (1 - x e) := by
  have hn (e : κ) : 0 ≤ 1 - x e := sub_nonneg.mpr (hx e).2.le
  have hl (e : κ) : 1 - x e ≤ 1 := sub_le_self _ (hx e).1
  calc
    _ = ∏ _i ∈ J, Real.exp (-h) := by
      rw [prod_const, ← Real.exp_natCast_mul, mul_neg, mul_comm]
    _ ≤ ∏ i ∈ J, ∏ e ∈ univ.filter (fun e => i ∈ U e), (1 - x e) :=
      prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => budget i)
    _ = ∏ e : κ, ∏ i ∈ J.filter (fun i => i ∈ U e), (1 - x e) := by
      simp only [prod_filter]
      rw [prod_comm]
    _ ≤ ∏ e ∈ A, ∏ i ∈ J.filter (fun i => i ∈ U e), (1 - x e) := by
      apply prod_le_prod_of_subset_of_le_one₀ (subset_univ A)
      · exact fun e _ => prod_nonneg fun _ _ => hn e
      · exact fun e _ _ => prod_le_one₀ (fun _ _ => hn e) (fun _ _ => hl e)
    _ ≤ _ := by
      apply prod_le_prod₀ (fun e _ => prod_nonneg fun _ _ => hn e)
      intro e he
      obtain ⟨i, hi, hu⟩ := ht e he
      have hs : ({i} : Finset ι) ⊆ J.filter (fun i => i ∈ U e) :=
        singleton_subset_iff.mpr (mem_filter.mpr ⟨hi, hu⟩)
      simpa only [prod_singleton] using
        prod_le_prod_of_subset_of_le_one₀ (f := fun _ => 1 - x e) hs
          (fun _ _ => hn e) (fun _ _ _ => hl e)

variable [Nonempty α] (U : κ → Finset ι) (x : κ → ℝ) (h : ℝ)
    (hsupp : ∀ e (u v : ι → α), (∀ i ∈ U e, u i = v i) → (Bad e u ↔ Bad e v))
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1)
    (budget : ∀ i, Real.exp (-h) ≤ ∏ e ∈ univ.filter (fun e => i ∈ U e), (1 - x e))
    (test : ∀ T e, e ∉ T → Control Bad T h →
      safeAvg Bad T (fun w => if Bad e w then 1 else 0) ≤
        x e * safeAvg Bad T (fun _ => 1))

include hsupp hx budget test

/-- Only events meeting the support J need to be charged. The other events
are independent of the observable and can remain in the conditioning set. -/
theorem control : Control Bad S h := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro J f hf hdep
    let R := S.filter (fun e => ∀ i ∈ U e, i ∉ J)
    let A := S \ R
    have hr : R ⊆ S := filter_subset ..
    have heq : A ∪ R = S := sdiff_union_of_subset hr
    have hd : Disjoint A R := disjoint_left.mpr fun _ he => (mem_sdiff.mp he).2
    have ht : ∀ e ∈ A, ∃ i ∈ J, i ∈ U e := by
      intro e he
      obtain ⟨hes, her⟩ := mem_sdiff.mp he
      by_contra hn
      exact her (mem_filter.mpr ⟨hes, fun i hi hij => hn ⟨i, hij, hi⟩⟩)
    have h1 := chain Bad S x h hx test ih R A heq.subset hd
    rw [heq] at h1
    have h2 := support_budget U x h hx budget J A ht
    have h3 : Real.exp (-(h * J.card)) * safeAvg Bad R (fun _ => 1) ≤
        safeAvg Bad S (fun _ => 1) :=
      (mul_le_mul_of_nonneg_right h2 (safeAvg_nonneg Bad R fun _ => zero_le_one)).trans h1
    have h4 : safeAvg Bad R (fun _ => 1) ≤ Real.exp (h * J.card) *
        safeAvg Bad S (fun _ => 1) := by
      have hh := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (h * J.card)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hh
    calc
      _ ≤ safeAvg Bad R f := safeAvg_antitone Bad S hr f hf
      _ = avg f * safeAvg Bad R (fun _ => 1) :=
        safeAvg_indep Bad R U hsupp J f hdep fun _ he => (mem_filter.mp he).2
      _ ≤ avg f * (Real.exp (h * J.card) * safeAvg Bad S (fun _ => 1)) :=
        mul_le_mul_of_nonneg_left h4 (avg_nonneg hf)
      _ = _ := by ring

/-- Conditional local lemma, with the full product lower bound. -/
theorem avoidance_bound :
    (∏ e, (1 - x e)) ≤ safeAvg Bad univ (fun _ => 1) := by
  simpa using chain Bad univ x h hx test
    (fun T _ => control Bad T U x h hsupp hx budget test)
    ∅ univ (subset_univ _) (by simp)

end
end Transversals.Batch
