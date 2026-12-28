import CacForm

/-!
# Rooted laws

`κ a` is the law of the rows `J` given the label `a` of the root. `Rtd κ h D` are the conditions
R1–R3 of the paper for all sets of rows and all weights, where `h j` is the set of hosts of the
row `j` and `D` the set of labels of the root with two conflicts. No conflicts occur in this file.

* `Rtd.subst`: a row is replaced by other rows. This is Lemma 6.2, except for two laws with the same
  root, and Lemma 6.3, when the root is not in the K₂₂.
* `Rtd.glue`: two laws with the same root.
* `Rtd.extend`: Lemma 6.4.
A strong law is a rooted law that does not depend on the label of the root (`strong_iff`).
-/

namespace Cactus
open Finset
noncomputable section

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- a probability law of the rows for each label of the root -/
structure IsKer (κ : L → (J → L) → ℝ) : Prop where
  nn : ∀ a z, 0 ≤ κ a z
  one : ∀ a, ∑ z, κ a z = 1

/-- the measure `∑_a p(a) κ_a` -/
def push (κ : L → (J → L) → ℝ) (p : L → ℝ) (z : J → L) : ℝ := ∑ a, p a * κ a z

omit [Fintype J] [DecidableEq J] in
lemma push_nn {κ : L → (J → L) → ℝ} (h : ∀ a z, 0 ≤ κ a z) {p : L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (z : J → L) : 0 ≤ push κ p z := sum_nonneg fun a _ => mul_nonneg (hp a) (h a z)

lemma sum_push {κ : L → (J → L) → ℝ} (h : IsKer κ) (p : L → ℝ) :
    ∑ z, push κ p z = ∑ a, p a := by
  unfold push
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [← mul_sum, h.one, mul_one]

/-- unit vector -/
def u1 (a : L) : L → ℝ := fun b => if b = a then 1 else 0

omit [Fintype J] [DecidableEq J] in
lemma push_u1 (κ : L → (J → L) → ℝ) (a : L) : push κ (u1 a) = κ a := by
  funext z; simp [push, u1]

lemma u1_nn (a b : L) : 0 ≤ u1 a b := by unfold u1; split_ifs <;> norm_num

lemma sum_u1 (a : L) : ∑ b, u1 a b = 1 := by simp [u1]

/-- the function N(p) of the paper for the set and the weights coded by `k` -/
def N (κ : L → (J → L) → ℝ) (k : J → Option (L → ℝ)) (p : L → ℝ) : ℝ := qf (Kr k) (push κ p)

/-- admissible weights -/
def Adm (h : J → Finset L) (k : J → Option (L → ℝ)) : Prop := ∀ j w, k j = some w → Wt (h j) w

/-- the set of rows is not empty -/
def Ne (k : J → Option (L → ℝ)) : Prop := ∃ j, k j ≠ none

omit [Fintype J] [DecidableEq J] in
lemma Adm.nn {h : J → Finset L} {k : J → Option (L → ℝ)} (H : Adm h k) :
    ∀ j w, k j = some w → ∀ a, 0 ≤ w a := fun j w e => (H j w e).nonneg

omit [Fintype J] [DecidableEq J] in
lemma not_Ne {k : J → Option (L → ℝ)} (h : ¬ Ne k) : k = fun _ => none := by
  funext j; by_contra hj; exact h ⟨j, hj⟩

lemma N_nn {κ : L → (J → L) → ℝ} (hκ : ∀ a z, 0 ≤ κ a z) {k : J → Option (L → ℝ)}
    (hk : ∀ j w, k j = some w → ∀ a, 0 ≤ w a) {p : L → ℝ} (hp : ∀ a, 0 ≤ p a) : 0 ≤ N κ k p :=
  bf_nonneg (cp_Kr hk).nonneg (push_nn hκ hp) (push_nn hκ hp)

lemma N_none {κ : L → (J → L) → ℝ} (h : IsKer κ) (p : L → ℝ) :
    N κ (fun _ => none) p = (∑ a, p a) ^ 2 := by
  unfold N
  rw [← sum_push h p, ← qf_one]
  congr 1
  funext z z'
  exact Kr_none z z'

/-- (R3) -/
def R3 (D : Finset L) (F : (L → ℝ) → ℝ) : Prop :=
  ∃ (t : ℝ) (V : L → ℝ), 0 ≤ t ∧ t ≤ 1 ∧ Wt D V ∧
    ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → F p ≤ t * qf (ker (some V)) p + (1 - t) * qf (ker none) p

/-- (R1) and (R3) -/
def R13 (D : Finset L) (F : (L → ℝ) → ℝ) : Prop := Wt D (fun a => F (u1 a)) ∧ R3 D F

lemma R3.mono {D D' : Finset L} {F : (L → ℝ) → ℝ} (h : R3 D F) (hD : D ⊆ D') : R3 D' F := by
  obtain ⟨t, V, t0, t1, hV, h⟩ := h
  exact ⟨t, V, t0, t1, hV.mono hD, h⟩

lemma R13.mono {D D' : Finset L} {F : (L → ℝ) → ℝ} (h : R13 D F) (hD : D ⊆ D') : R13 D' F :=
  ⟨h.1.mono hD, h.2.mono hD⟩

lemma R3.mix {D : Finset L} {F F₁ F₂ : (L → ℝ) → ℝ} (h₁ : R3 D F₁) (h₂ : R3 D F₂) {s : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (h : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → F p ≤ s * F₁ p + (1 - s) * F₂ p) : R3 D F := by
  obtain ⟨t₁, V₁, a0, a1, hV₁, h₁⟩ := h₁
  obtain ⟨t₂, V₂, b0, b1, hV₂, h₂⟩ := h₂
  have s1' : 0 ≤ 1 - s := by linarith
  set t := s * t₁ + (1 - s) * t₂ with ht
  have x0 : 0 ≤ s * t₁ := mul_nonneg s0 a0
  have y0 : 0 ≤ (1 - s) * t₂ := mul_nonneg s1' b0
  have t0 : 0 ≤ t := add_nonneg x0 y0
  have t1 : t ≤ 1 := by nlinarith
  obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ t * r = s * t₁ := by
    rcases t0.eq_or_lt with e | tp
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨s * t₁ / t, div_nonneg x0 t0, (div_le_one tp).2 (by linarith), by field_simp⟩
  refine ⟨t, fun a => r * V₁ a + (1 - r) * V₂ a, t0, t1, hV₁.mix hV₂ r0 r1, fun p hp => ?_⟩
  refine (h p hp).trans ?_
  have e : t * qf (ker (some fun a => r * V₁ a + (1 - r) * V₂ a)) p
      = (s * t₁) * qf (ker (some V₁)) p + ((1 - s) * t₂) * qf (ker (some V₂)) p := by
    have e2 : (1 - s) * t₂ = t * (1 - r) := by rw [mul_sub, hr, ht]; ring
    rw [e2, ← hr, qf_some, qf_some, qf_some]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    ring
  rw [e, ht]
  have := mul_le_mul_of_nonneg_left (h₁ p hp) s0
  have := mul_le_mul_of_nonneg_left (h₂ p hp) s1'
  linarith

lemma R13.mix {D : Finset L} {F F₁ F₂ : (L → ℝ) → ℝ} (h₁ : R13 D F₁) (h₂ : R13 D F₂) {s : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (hF : ∀ a, 0 ≤ F (u1 a))
    (h : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → F p ≤ s * F₁ p + (1 - s) * F₂ p) : R13 D F :=
  ⟨(h₁.1.mix h₂.1 s0 s1).anti hF fun a => h _ (u1_nn a), h₁.2.mix h₂.2 s0 s1 h⟩

lemma R13.of_le_sq (D : Finset L) {F : (L → ℝ) → ℝ} (hF : ∀ a, 0 ≤ F (u1 a))
    (h : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → F p ≤ (∑ a, p a) ^ 2) : R13 D F :=
  ⟨Wt.of_le_one D hF fun a => by have := h _ (u1_nn a); rwa [sum_u1, one_pow] at this,
    0, fun _ => 1, le_rfl, zero_le_one, Wt.one D, fun p hp => by
      rw [qf_none]; have := h p hp; linarith⟩

lemma R13.of_le {D : Finset L} {F F₁ : (L → ℝ) → ℝ} (h₁ : R13 D F₁) (hF : ∀ a, 0 ≤ F (u1 a))
    (h : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → F p ≤ F₁ p) : R13 D F :=
  h₁.mix h₁ zero_le_one le_rfl hF fun p hp => by have := h p hp; linarith

/-- the vector (1,1,1,1) -/
def one4 : L → ℝ := fun _ => 1

lemma one4_nn (a : L) : 0 ≤ one4 a := zero_le_one

lemma sum_one4 : ∑ a, one4 a = 4 := by simp [one4]

/-- (R1)–(R3) for all sets of rows and all weights. `N κ k one4 ≤ 8` is (R2). -/
def Rtd (κ : L → (J → L) → ℝ) (h : J → Finset L) (D : Finset L) : Prop :=
  ∀ k, Adm h k → Ne k → R13 D (N κ k) ∧ N κ k one4 ≤ 8

/-- only (R2) and (R3), for rows that hang on a row of a larger system -/
def Weak (κ : L → (T → L) → ℝ) (h : T → Finset L) (D : Finset L) : Prop :=
  ∀ k, Adm h k → Ne k → R3 D (N κ k) ∧ N κ k one4 ≤ 8

lemma Rtd.mono {κ : L → (J → L) → ℝ} {h h' : J → Finset L} {D D' : Finset L} (H : Rtd κ h D)
    (hh : ∀ j, h' j ⊆ h j) (hD : D ⊆ D') : Rtd κ h' D' := fun k hk ne =>
  have := H k (fun j w e => (hk j w e).mono (hh j)) ne
  ⟨this.1.mono hD, this.2⟩

/-- renaming the rows -/
lemma Rtd.equiv (e : J ≃ T) {κ : L → (J → L) → ℝ} {h : J → Finset L} {D : Finset L}
    (H : Rtd κ h D) : Rtd (fun a (z : T → L) => κ a fun j => z (e j)) (fun t => h (e.symm t)) D := by
  intro k hk ne
  have key : N (fun a (z : T → L) => κ a fun j => z (e j)) k = N κ fun j => k (e j) := by
    funext p
    unfold N
    rw [← qf_equiv (e.arrowCongr (Equiv.refl L))]
    congr 1
    · funext z z'
      unfold Kr
      rw [← Equiv.prod_comp e]
      simp [Equiv.arrowCongr]
    · funext z
      simp [push, Equiv.arrowCongr]
  rw [key]
  refine H _ (fun j w hw => by have := hk _ w hw; beta_reduce at this; rwa [e.symm_apply_apply] at this) ?_
  obtain ⟨t, ht⟩ := ne
  exact ⟨e.symm t, by beta_reduce; rwa [e.apply_symm_apply]⟩

lemma IsKer.equiv (e : J ≃ T) {κ : L → (J → L) → ℝ} (H : IsKer κ) :
    IsKer (fun a (z : T → L) => κ a fun j => z (e j)) :=
  ⟨fun a z => H.nn a _, fun a => by
    rw [← H.one a]
    exact Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl L)) fun z => κ a z⟩


/-! ### Replacing a row -/

lemma sum_words_sum {β : Type*} [AddCommMonoid β] (f : (J ⊕ T → L) → β) :
    ∑ z, f z = ∑ x : J → L, ∑ w : T → L, f (Sum.elim x w) := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J T L).symm, Fintype.sum_prod_type]
  rfl

lemma sum_words_unit {β : Type*} [AddCommMonoid β] (f : (Unit → L) → β) :
    ∑ z, f z = ∑ a : L, f fun _ => a := by
  rw [← Equiv.sum_comp (Equiv.funUnique Unit L).symm]
  rfl

/-- the row `inr ()` with the label `q` is replaced by the rows `T` with the law `τ q` -/
def subst (κ : L → (J ⊕ Unit → L) → ℝ) (τ : L → (T → L) → ℝ) (a : L) (z : J ⊕ T → L) : ℝ :=
  ∑ q, κ a (Sum.elim (fun j => z (.inl j)) fun _ => q) * τ q fun t => z (.inr t)

lemma IsKer.subst {κ : L → (J ⊕ Unit → L) → ℝ} {τ : L → (T → L) → ℝ} (hκ : IsKer κ)
    (hτ : IsKer τ) : IsKer (subst κ τ) := by
  refine ⟨fun a z => sum_nonneg fun q _ => mul_nonneg (hκ.nn _ _) (hτ.nn _ _), fun a => ?_⟩
  rw [← hκ.one a, sum_words_sum, sum_words_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_words_unit]
  unfold Cactus.subst
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← mul_sum, hτ.one, mul_one]

/-- (R2) says that every row is uniform on average. -/
lemma Rtd.uniform {κ : L → (J → L) → ℝ} {h : J → Finset L} {D : Finset L} (hκ : IsKer κ)
    (H : Rtd κ h D) (j : J) (x : L) : ∑ a, ∑ z, (if z j = x then κ a z else 0) = 1 := by
  set m : L → ℝ := fun x => ∑ a, ∑ z, if z j = x then κ a z else 0 with hm
  have s4 : ∑ x, m x = 4 := by
    rw [hm, sum_comm]
    calc ∑ a, ∑ x, ∑ z, (if z j = x then κ a z else 0) = ∑ a : L, (1 : ℝ) :=
          sum_congr rfl fun a _ => by
            rw [sum_comm, ← hκ.one a]
            exact sum_congr rfl fun z _ => by simp
      _ = 4 := by simp
  have h2 := (H (fun i => if i = j then some fun _ => 1 else none)
    (fun i w e => by
      by_cases hi : i = j
      · simp only [hi, ite_true, Option.some.injEq] at e; subst e; exact Wt.one _
      · simp [hi] at e) ⟨j, by simp⟩).2
  have e : N κ (fun i => if i = j then some fun _ => 1 else none) one4 = 2 * ∑ x, m x ^ 2 := by
    unfold N qf bf
    have hk : ∀ z z' : J → L, Kr (fun i => if i = j then some fun _ => (1:ℝ) else none) z z'
        = 2 * ∑ x, (if z j = x then 1 else 0) * (if z' j = x then 1 else 0) := by
      intro z z'
      unfold Kr
      rw [prod_eq_single j (fun i _ hi => by simp [hi, ker]) (fun h => absurd (mem_univ j) h)]
      simp only [ite_true, ker, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, mul_one]
      by_cases e : z j = z' j <;> simp [e, Ne.symm]
    have hm' : ∀ x, m x = ∑ z, (if z j = x then 1 else 0) * push κ one4 z := by
      intro x
      rw [hm]
      beta_reduce
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases e : z j = x <;> simp [e, push, one4]
    simp only [hk, hm', sq, mul_sum, sum_mul]
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
  rw [e] at h2
  have h3 : ∑ x, (m x - 1) ^ 2 ≤ 0 := by
    have : ∑ x, (m x - 1) ^ 2 = ∑ x, m x ^ 2 - 2 * ∑ x, m x + 4 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_one, one_pow, mul_sum]
      simp
    rw [this, s4]; linarith
  have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (m x - 1)).1
    (le_antisymm h3 (sum_nonneg fun x _ => sq_nonneg _)) x (mem_univ x)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h4
  linarith

/-- **Substitution.** This contains Lemma 6.2 up to `Rtd.glue`, and Lemma 6.3 away from the
root. -/
theorem Rtd.subst {κ : L → (J ⊕ Unit → L) → ℝ} {τ : L → (T → L) → ℝ} {h : J ⊕ Unit → Finset L}
    {hT : T → Finset L} {D : Finset L} (hκ : IsKer κ) (hτ : IsKer τ) (H : Rtd κ h D)
    (W : Weak τ hT (h (.inr ()))) :
    Rtd (Cactus.subst κ τ) (Sum.elim (fun j => h (.inl j)) hT) D := by
  intro k hk ne
  set k₀ : J → Option (L → ℝ) := fun j => k (.inl j) with hk₀
  set k₁ : T → Option (L → ℝ) := fun t => k (.inr t) with hk₁
  have ha₀ : Adm (fun j => h (.inl j)) k₀ := fun j w e => hk (.inl j) w e
  have ha₁ : Adm hT k₁ := fun t w e => hk (.inr t) w e
  have nn : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → 0 ≤ N (Cactus.subst κ τ) k p := fun p hp =>
    N_nn (IsKer.subst hκ hτ).nn hk.nn hp
  -- the form as a tensor
  set M : L → L → ℝ := fun q q' => bf (Kr k₁) (τ q) (τ q') with hM
  have hqM : ∀ p : L → ℝ, qf M p = N τ k₁ p := fun p => (qf_push (cp_Kr ha₁.nn) τ p).symm
  have tens : ∀ p, N (Cactus.subst κ τ) k p
      = qf (fun u u' : (J → L) × L => Kr k₀ u.1 u'.1 * M u.2 u'.2)
        (fun u => push κ p (Sum.elim u.1 fun _ => u.2)) := by
    intro p
    unfold N
    rw [qf_sum, ← qf_tensor_push (cp_Kr ha₀.nn) (cp_Kr ha₁.nn)]
    congr 1
    funext u
    simp only [push, Cactus.subst, Sum.elim_inl, Sum.elim_inr, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => by ring
  -- the same with a row kernel
  have tens' : ∀ (o : Option (L → ℝ)) (p : L → ℝ), N κ (Sum.elim k₀ fun _ => o) p
      = qf (fun u u' : (J → L) × L => Kr k₀ u.1 u'.1 * ker o u.2 u'.2)
        (fun u => push κ p (Sum.elim u.1 fun _ => u.2)) := by
    intro o p
    unfold N
    rw [qf_sum, ← qf_equiv ((Equiv.refl (J → L)).prodCongr (Equiv.funUnique Unit L).symm)]
    congr 1
    funext u u'
    simp [Kr, Equiv.prodCongr]
  have adm' : ∀ o : Option (L → ℝ), (∀ w, o = some w → Wt (h (.inr ())) w) →
      Adm h (Sum.elim k₀ fun _ => o) := by
    rintro o ho (j | ⟨⟩) w e
    · exact ha₀ j w e
    · exact ho w e
  by_cases h1 : Ne k₁
  · obtain ⟨⟨t, V, t0, t1, hV, hle⟩, hR2⟩ := W k₁ ha₁ h1
    have le : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → N (Cactus.subst κ τ) k p
        ≤ t * N κ (Sum.elim k₀ fun _ => some V) p + (1 - t) * N κ (Sum.elim k₀ fun _ => none) p := by
      intro p hp
      rw [tens, tens', tens']
      refine qf_tensor_le (cp_Kr ha₀.nn) (fun q hq => ?_) fun u => push_nn hκ.nn hp _
      rw [hqM]
      exact hle q hq
    have g1 := H (Sum.elim k₀ fun _ => some V) (adm' _ fun w e => by cases e; exact hV)
      ⟨.inr (), by simp⟩
    by_cases h0 : Ne k₀
    · have g2 := H (Sum.elim k₀ fun _ => none) (adm' _ fun w e => by cases e)
        (by obtain ⟨j, hj⟩ := h0; exact ⟨.inl j, hj⟩)
      refine ⟨g1.1.mix g2.1 t0 t1 (fun a => nn _ (u1_nn a)) le, (le _ one4_nn).trans ?_⟩
      have := mul_le_mul_of_nonneg_left g1.2 t0
      have := mul_le_mul_of_nonneg_left g2.2 (sub_nonneg.2 t1)
      linarith
    · have ek : (Sum.elim k₀ fun _ : Unit => (none : Option (L → ℝ))) = fun _ => none := by
        rw [not_Ne h0]; funext j; rcases j with j | j <;> rfl
      have e0 : ∀ p, N κ (Sum.elim k₀ fun _ => none) p = (∑ a, p a) ^ 2 := by
        intro p; rw [ek]; exact N_none hκ p
      refine ⟨g1.1.mix (R13.of_le_sq D (F := fun p => (∑ a, p a) ^ 2) (fun a => sq_nonneg _)
        fun p _ => le_rfl) t0 t1 (fun a => nn _ (u1_nn a)) fun p hp => ?_, ?_⟩
      · rw [← e0]; exact le p hp
      · refine le_trans (le_of_eq ?_) hR2
        rw [tens, ← hqM]
        have hm : ∀ q, ∑ x : J → L, push κ one4 (Sum.elim x fun _ => q) = 1 := by
          intro q
          rw [← H.uniform hκ (.inr ()) q]
          unfold push
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_words_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_words_unit, sum_eq_single q (fun b _ hb => by simp [hb])
            (fun h => absurd (mem_univ q) h)]
          simp [one4]
        have hK0 : ∀ x x' : J → L, Kr k₀ x x' = 1 := by
          intro x x'; rw [not_Ne h0]; exact Kr_none x x'
        have : ∀ x x' : J → L, Kr k₀ x x' = ∑ _i : Fin 1, (1:ℝ) * 1 := by
          intro x x'; rw [hK0, Fin.sum_univ_one, mul_one]
        rw [qf_tensor (φ := fun (_ : Fin 1) (_ : J → L) => (1:ℝ)) this]
        simp only [one_mul, hm, Finset.univ_unique, sum_const, card_singleton, one_smul]
        rfl
  · have h0 : Ne k₀ := by
      obtain ⟨j | t, hj⟩ := ne
      · exact ⟨j, hj⟩
      · exact absurd ⟨t, hj⟩ h1
    have eq : ∀ p, N (Cactus.subst κ τ) k p = N κ (Sum.elim k₀ fun _ => none) p := by
      intro p
      rw [tens, tens']
      congr 1
      funext u u'
      congr 1
      have : ∀ z z' : T → L, Kr k₁ z z' = 1 := by intro z z'; rw [not_Ne h1]; exact Kr_none z z'
      simp only [hM, bf, this, one_mul, ker]
      rw [← sum_mul_sum, hτ.one, hτ.one, one_mul]
    have g2 := H (Sum.elim k₀ fun _ => none) (adm' _ fun w e => by cases e)
        (by obtain ⟨j, hj⟩ := h0; exact ⟨.inl j, hj⟩)
    have e : N (Cactus.subst κ τ) k = N κ (Sum.elim k₀ fun _ => none) := funext eq
    rw [e]; exact g2

end
end Cactus
