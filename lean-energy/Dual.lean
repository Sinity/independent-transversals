-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Agreement energies of finite word families. The target set X can be any
finite family of legal words. No graph assumption enters these results.
The weight t i here is the increment of the agreement factor in row i,
so it is d times the scalar t of Section 6 in the equal-label case. -/
namespace Agreement
noncomputable section
open Finset
open scoped Classical

variable {X I Y : Type*} [Fintype X]

def form (K : X → X → ℝ) (p q : X → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * q y * K x y

def potential (K : X → X → ℝ) (q : X → ℝ) (x : X) : ℝ :=
  ∑ y, q y * K x y

def Law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def kernel (w : X → I → Y) (t : I → ℝ) (J : Finset I) (x y : X) : ℝ :=
  ∏ i ∈ J, (1 + if w x i = w y i then t i else 0)

def project (w : X → I → Y) (S : Finset I) (x : X) : S → Y :=
  fun i => w x i

def collision (w : X → I → Y) (S : Finset I) (p : X → ℝ) : ℝ :=
  form (fun x y => if project w S x = project w S y then 1 else 0) p p

omit [Fintype X] in
theorem kernel_symm (w : X → I → Y) (t : I → ℝ) (J : Finset I) (x y : X) :
    kernel w t J x y = kernel w t J y x := by
  unfold kernel
  refine prod_congr rfl fun i _ => ?_
  by_cases h : w x i = w y i
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype X] in
theorem kernel_expand (w : X → I → Y) (t : I → ℝ) (J : Finset I) (x y : X) :
    kernel w t J x y = ∑ S ∈ J.powerset,
      (∏ i ∈ S, t i) * (if project w S x = project w S y then (1:ℝ) else 0) := by
  unfold kernel
  rw [prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [mul_one]
    refine prod_congr rfl fun i hi => ?_
    have he : w x i = w y i := congrFun h ⟨i,hi⟩
    simp [he]
  · rw [mul_zero]
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    exact prod_eq_zero i.property (ite_eq_right hi)

/-- Equation (12), with arbitrary row increments. -/
theorem expansion (w : X → I → Y) (t : I → ℝ) (J : Finset I) (p : X → ℝ) :
    form (kernel w t J) p p =
      ∑ S ∈ J.powerset, (∏ i ∈ S, t i) * collision w S p := by
  unfold collision form
  simp only [kernel_expand, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun S _ => ?_
  ring

theorem collision_sq [Fintype Y] (w : X → I → Y) (S : Finset I) (p : X → ℝ) :
    collision w S p =
      ∑ a : S → Y, (∑ x, if project w S x = a then p x else 0)^2 := by
  unfold collision form
  simp only [sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : project w S x = project w S y
  · simp [h, mul_comm]
  · simp [h]

theorem positive_semidefinite [Fintype Y] (w : X → I → Y) (t : I → ℝ)
    (J : Finset I) (ht : ∀ i, 0 ≤ t i) (p : X → ℝ) :
    0 ≤ form (kernel w t J) p p := by
  rw [expansion]
  refine sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun i _ => ht i) ?_
  rw [collision_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem form_potential (K : X → X → ℝ) (p q : X → ℝ) :
    form K p q = ∑ x, p x * potential K q x := by
  simp only [form, potential, mul_sum, mul_assoc]

theorem average_ge {K : X → X → ℝ} {p q : X → ℝ} (hp : Law p) {m : ℝ}
    (hm : ∀ x, m ≤ potential K q x) : m ≤ form K p q := by
  rw [form_potential]
  calc
    m = ∑ x, p x * m := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hm x) (hp.1 x)

theorem form_sub {K : X → X → ℝ} (hs : ∀ x y, K x y = K y x)
    (p q : X → ℝ) (a b : ℝ) :
    form K (fun x => a * p x - b * q x) (fun x => a * p x - b * q x) =
    a^2 * form K p p + b^2 * form K q q - 2*a*b * form K p q := by
  have swap : form K q p = form K p q := by
    unfold form
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs y x, mul_comm (q y)]
  rw [show 2*a*b * form K p q = a*b * form K p q + a*b * form K q p by rw [swap]; ring]
  unfold form
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

/-- A lower bound certified by any test law, in division-free form. -/
theorem certified_lower {K : X → X → ℝ} (hs : ∀ x y, K x y = K y x)
    (hK : ∀ v, 0 ≤ form K v v) {p q : X → ℝ} (hp : Law p)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ x, m ≤ potential K q x)
    (hq : 0 < form K q q) : m^2 ≤ form K p p * form K q q := by
  have h := hK (fun x => form K q q * p x - form K p q * q x)
  rw [form_sub hs p q] at h
  have h' : (form K p q)^2 ≤ form K p p * form K q q := by
    apply le_of_mul_le_mul_right _ hq
    nlinarith only [h]
  exact (pow_le_pow_left₀ hm0 (average_ge hp hm) 2).trans h'

/-- The equilibrium inequalities certify a *global* minimum even
when some coordinates of the candidate law are zero. -/
theorem optimal_of_potential {K : X → X → ℝ} (hs : ∀ x y, K x y = K y x)
    (hK : ∀ v, 0 ≤ form K v v) {q : X → ℝ} (hq : Law q)
    (h : ∀ x, form K q q ≤ potential K q x) :
    Law q ∧ ∀ p : X → ℝ, Law p → form K q q ≤ form K p p := by
  refine ⟨hq, fun p hp => ?_⟩
  have H := hK (fun x => 1 * p x - 1 * q x)
  rw [form_sub hs p q] at H
  linarith only [H, average_ge hp h]

/-- No interiority hypothesis. This is the first variation towards δₓ. -/
theorem potential_of_optimal {K : X → X → ℝ} (hs : ∀ x y, K x y = K y x)
    {q : X → ℝ} (hq : Law q)
    (hmin : ∀ p : X → ℝ, Law p → form K q q ≤ form K p p) (x : X) :
    form K q q ≤ potential K q x := by
  let δ : X → ℝ := fun y => if y = x then 1 else 0
  have hδ : Law δ := by
    constructor
    · intro y
      simp only [δ]
      split <;> norm_num
    · simp [δ]
  have hx : form K q δ = potential K q x := by
    unfold form potential
    refine sum_congr rfl fun y _ => ?_
    simp [δ, mul_ite, ite_mul, hs y x]
  by_contra! h
  let r := form K q q - potential K q x
  let M := form K q q + form K δ δ - 2 * potential K q x
  have hr : 0 < r := sub_pos.mpr h
  let a := r / (|M| + r)
  have hd := add_pos_of_nonneg_of_pos (abs_nonneg M) hr
  have ha : 0 < a := div_pos hr hd
  have ha' : a ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_left (abs_nonneg _))
  have hM : a * M ≤ r := calc
    _ ≤ a * (|M| + r) := mul_le_mul_of_nonneg_left
      ((le_abs_self M).trans (le_add_of_nonneg_right hr.le)) ha.le
    _ = r := div_mul_cancel₀ _ hd.ne'
  let p := fun y => (1 - a) * q y - (-a) * δ y
  have hp : Law p := by
    constructor
    · intro y
      exact sub_nonneg.mpr (le_trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hδ.1 y))
        (mul_nonneg (sub_nonneg.mpr ha') (hq.1 y)))
    · simp only [p, sum_sub_distrib, ← mul_sum, hq.2, hδ.2]
      ring
  have hh := hmin p hp
  unfold p at hh
  rw [form_sub hs q δ, hx] at hh
  have hbad : a * (2 * r - a * M) > 0 := mul_pos ha (by linarith only [hr, hM])
  unfold r M at hbad
  linarith only [hh, hbad]

/-- At equilibrium the lower bound is attained at every positive coordinate. -/
theorem support_equality {K : X → X → ℝ} {q : X → ℝ} (hq : Law q)
    (h : ∀ x, form K q q ≤ potential K q x) {x : X} (hx : 0 < q x) :
    potential K q x = form K q q := by
  by_contra hne
  have hlt : ∑ y, q y * form K q q < ∑ y, q y * potential K q y := by
    refine sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (hq.1 y)) ?_
    exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (h x) (Ne.symm hne)) hx⟩
  rw [← sum_mul, hq.2, one_mul, ← form_potential] at hlt
  exact lt_irrefl _ hlt

theorem collision_empty (w : X → I → Y) {p : X → ℝ} (hp : Law p) :
    collision w ∅ p = 1 := by
  have same (x y : X) : project w ∅ x = project w ∅ y := by
    funext i
    exact False.elim (notMem_empty i.val i.property)
  have aux (x y : X) :
      (if project w ∅ x = project w ∅ y then (1:ℝ) else 0) = 1 :=
    ite_eq_left (same x y)
  simp only [collision, form, aux, mul_one, ← mul_sum, hp.2]

/-- Equal masses within each row. Here d i is the reciprocal label mass,
and t i is now the normalized row parameter of Section 7. -/
theorem projection_envelope (w : X → I → Y) {p : X → ℝ} (hp : Law p)
    (J : Finset I) (d t : I → ℝ) (ht : ∀ i, 0 ≤ t i)
    (h : ∀ S ∈ J.powerset, S.Nonempty →
      (∏ i ∈ S, d i) * collision w S p ≤ 1/2) :
    form (kernel w (fun i => d i * t i) J) p p ≤
      (1 + ∏ i ∈ J, (1 + t i)) / 2 := by
  rw [expansion, prod_one_add]
  calc
    _ ≤ ∑ S ∈ J.powerset,
        ((if S = ∅ then (1:ℝ)/2 else 0) + (∏ i ∈ S, t i) * (1/2)) := by
      refine sum_le_sum fun S hS => ?_
      by_cases h0 : S = ∅
      · subst S
        rw [collision_empty w hp]
        norm_num
      rw [ite_eq_right h0, zero_add, prod_mul_distrib, mul_comm (∏ i ∈ S, d i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h S hS (ne_empty_iff_nonempty.mp h0))
        (prod_nonneg fun i _ => ht i)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul]
      simp only [sum_ite_eq', mem_powerset, empty_subset, ite_true]
      ring

/-- The nontrivial case when projecting a balanced split onto one new row.
p is the old joint mass with the other recorded coordinates fixed. -/
theorem split_contraction {U V : Type*} [Fintype U] [Fintype V]
    (μ : U → ℝ) (ν : V → ℝ) (p : U → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (mμ : ∑ i, μ i = 1) (mν : ∑ j, ν j = 1) :
    (∑ j, (ν j * ∑ i, p i)^2 / ν j) ≤ ∑ i, (p i)^2 / μ i := by
  let r := ∑ i, p i
  have he (j : V) : (ν j * r)^2 / ν j = ν j * r^2 := by
    have := hν j
    field_simp
  have hi (i : U) : 2 * r * p i - μ i * r^2 ≤ p i ^ 2 / μ i := by
    apply (le_div_iff₀ (hμ i)).mpr
    nlinarith only [sq_nonneg (p i - μ i * r)]
  change (∑ j, (ν j * r)^2 / ν j) ≤ _
  simp_rw [he]
  rw [← sum_mul, mν, one_mul]
  have H := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, mμ] at H
  change 2 * r * r - 1 * r^2 ≤ _ at H
  linarith only [H]

/-- Diagonal lower bound, including t = 0. No injectivity of w is needed. -/
theorem diagonal (w : X → I → Y) (J : Finset I) {p : X → ℝ} (hp : Law p)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∏ i ∈ J, (1 + t i)) ≤
      (Fintype.card X : ℝ) * form (kernel w t J) p p := by
  let z := ∏ i ∈ J, (1 + t i)
  have hz : 0 ≤ z := prod_nonneg fun i _ => add_nonneg zero_le_one (ht i)
  have hk (x y : X) : 0 ≤ kernel w t J x y := by
    refine prod_nonneg fun i _ => add_nonneg zero_le_one ?_
    split <;> simp [ht]
  have h : (∑ x, p x ^ 2) * z ≤ form (kernel w t J) p p := by
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    have he : kernel w t J x x = z := by simp [z, kernel]
    rw [sq, ← he]
    exact single_le_sum (f := fun y => p x * p y * kernel w t J x y)
      (fun y _ => mul_nonneg (mul_nonneg (hp.1 x) (hp.1 y)) (hk x y)) (mem_univ x)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) p
  simp only [one_mul, one_pow, hp.2, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  calc
    z = 1 * z := (one_mul _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcs hz).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private lemma binomial_bound {t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    (1+t)^(k+1) ≤ t^(k+1) + (2^(k+1)-1)*t^k := by
  induction k with
  | zero => norm_num [add_comm]
  | succ k ih =>
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    calc
      _ = (1+t)^(k+1)*t + (1+t)^(k+1) := by ring
      _ ≤ (t^(k+1) + (2^(k+1)-1)*t^k) * t + (2*t)^(k+1) :=
        add_le_add (mul_le_mul_of_nonneg_right ih ht0)
          (pow_le_pow_left₀ (add_nonneg zero_le_one ht0) (by linarith) _)
      _ = _ := by ring

/-- A finite proof of the count consequence of (13). A different law can be
used at every t. Only the envelope for t ≥ 1 is needed. -/
theorem count_of_envelope (w : X → I → Y) (J : Finset I) (hn : 0 < J.card)
    (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 1 ≤ t → ∃ p : X → ℝ, Law p ∧
      form (kernel w (fun _ => d*t) J) p p ≤ (1+(1+t)^J.card)/2) :
    2*d^J.card ≤ (Fintype.card X : ℝ) := by
  let N := (Fintype.card X : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk] at h ⊢
  by_contra! hbad
  let gap := 2*d^(k+1) - N
  have hg : 0 < gap := sub_pos.mpr hbad
  let t := 1 + (N*2^(k+1))/gap
  have ht : 1 ≤ t := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hN (pow_nonneg (by norm_num) _)) hg.le)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨p,hp,he⟩ := h t ht
  have hdiag := diagonal w J hp (fun _ => d*t) (fun _ => mul_nonneg hd ht0.le)
  rw [prod_const, hk] at hdiag
  have h1 : (d*t)^(k+1) ≤ N * ((1+(1+t)^(k+1))/2) := calc
    _ ≤ (1+d*t)^(k+1) :=
      pow_le_pow_left₀ (mul_nonneg hd ht0.le) (le_add_of_nonneg_left zero_le_one) _
    _ ≤ _ := hdiag.trans (mul_le_mul_of_nonneg_left he hN)
  have h2 : 1+(1+t)^(k+1) ≤ t^(k+1) + 2^(k+1)*t^k := by
    linarith only [binomial_bound ht k, one_le_pow₀ ht (n := k)]
  have heq : gap*t = gap + N*2^(k+1) := by
    unfold t
    rw [mul_add, mul_one, mul_div_cancel₀ _ hg.ne']
  have hc : N*2^(k+1)*t^k < gap*t*t^k :=
    mul_lt_mul_of_pos_right (by rw [heq]; exact lt_add_of_pos_left _ hg) (pow_pos ht0 _)
  rw [mul_pow] at h1
  unfold gap at hc
  change _ ≤ (Fintype.card X : ℝ) * _ at h1
  rw [pow_succ t] at h2
  rw [pow_succ t] at h1
  unfold N at hc hN
  linarith only [hc, h1, mul_le_mul_of_nonneg_left h2 hN]

/-- Compactness of the simplex gives an actual optimal law. -/
theorem exists_optimal [Nonempty X] (K : X → X → ℝ) :
    ∃ p : X → ℝ, Law p ∧ ∀ q : X → ℝ, Law q → form K p p ≤ form K q q := by
  let L : Set (X → ℝ) := {p | Law p}
  have he : L = (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} := by
    ext p
    simp [L, Law]
  have hclosed : IsClosed L := by
    rw [he]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finsetSum _ (fun x _ => continuous_apply x)) continuous_const)
  have hc : IsCompact L := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)) hclosed
    intro p hp
    change Law p at hp
    refine ⟨hp.1, fun x => ?_⟩
    exact (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ x)).trans_eq hp.2
  obtain ⟨x⟩ := ‹Nonempty X›
  have hn : L.Nonempty := by
    refine ⟨fun y => if y = x then 1 else 0, ?_⟩
    simp [L, Law]
    intro y
    split <;> norm_num
  have hf : Continuous (fun p : X → ℝ => form K p p) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  obtain ⟨p,hp,h⟩ := hc.exists_isMinOn hn hf.continuousOn
  exact ⟨p,hp,fun q hq => h hq⟩

/-- The nonempty full-coordinate term is strictly positive on any vector
with a nonzero entry, when the recorded words distinguish the states. -/
theorem strict_positive [Fintype Y] (w : X → I → Y) (J : Finset I)
    (hinj : Function.Injective (project w J)) (t : I → ℝ) (ht : ∀ i, 0 < t i)
    (p : X → ℝ) {x : X} (hx : p x ≠ 0) : 0 < form (kernel w t J) p p := by
  have hc (S : Finset I) : 0 ≤ collision w S p := by
    rw [collision_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hJ : 0 < collision w J p := by
    rw [collision_sq]
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f := fun a => (∑ y, if project w J y = a then p y else 0)^2)
      (fun a _ => sq_nonneg _) (mem_univ (project w J x)))
    simpa [hinj.eq_iff] using sq_pos_of_ne_zero hx
  rw [expansion]
  exact lt_of_lt_of_le (mul_pos (prod_pos (s := J) fun i _ => ht i) hJ)
    (single_le_sum (f := fun S => (∏ i ∈ S, t i) * collision w S p)
      (fun S _ => mul_nonneg (prod_nonneg fun i _ => (ht i).le) (hc S))
      (mem_powerset.mpr (Subset.refl J)))

theorem exists_unique_optimal [Fintype Y] [Nonempty X] (w : X → I → Y) (J : Finset I)
    (hinj : Function.Injective (project w J)) (t : I → ℝ) (ht : ∀ i, 0 < t i) :
    ∃! p : X → ℝ, Law p ∧ ∀ q : X → ℝ, Law q →
      form (kernel w t J) p p ≤ form (kernel w t J) q q := by
  let K := kernel w t J
  obtain ⟨q,hq,hmin⟩ := exists_optimal K
  refine ⟨q, ⟨hq,hmin⟩, ?_⟩
  rintro p ⟨hp,hpmin⟩
  funext x
  by_contra hne
  have hs := kernel_symm w t J
  have hcross := average_ge hp (potential_of_optimal hs hq hmin)
  have hdiff := strict_positive w J hinj t ht (fun i => 1 * p i - 1 * q i)
    (x := x) (by simpa using sub_ne_zero.mpr hne)
  rw [form_sub hs p q] at hdiff
  have hle : form (kernel w t J) p p ≤ form (kernel w t J) q q := hpmin q hq
  linarith only [hcross, hdiff, hle]

/-- Every m below all potentials gives a certificate. Allowing all these m
avoids choosing a representative in a tie for the minimum. -/
def certificates (K : X → X → ℝ) : Set ℝ :=
  {v | ∃ q : X → ℝ, Law q ∧ ∃ m : ℝ, 0 ≤ m ∧ (∀ x, m ≤ potential K q x) ∧
    v = m^2 / form K q q}

/-- The minimum over laws is exactly the greatest dual certificate.
This includes zero intensities, even when minimizers are not unique. -/
theorem duality [Fintype Y] [Nonempty X] (w : X → I → Y) (t : I → ℝ)
    (J : Finset I) (ht : ∀ i, 0 ≤ t i) :
    ∃ p : X → ℝ, Law p ∧
      (∀ q : X → ℝ, Law q → form (kernel w t J) p p ≤ form (kernel w t J) q q) ∧
      IsGreatest (certificates (kernel w t J)) (form (kernel w t J) p p) := by
  have hpos (q : X → ℝ) (hq : Law q) : 0 < form (kernel w t J) q q := by
    have H := lt_of_lt_of_le
      (prod_pos (s := J) fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (ht i))
      (diagonal w J hq t ht)
    by_contra! h
    exact H.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)
  obtain ⟨p,hp,hmin⟩ := exists_optimal (kernel w t J)
  have hs := kernel_symm w t J
  refine ⟨p,hp,hmin,⟨?_,?_⟩⟩
  · refine ⟨p,hp,_,(hpos _ hp).le,potential_of_optimal hs hp hmin,?_⟩
    rw [eq_div_iff (hpos _ hp).ne', sq]
  · rintro _ ⟨q,hq,m,hm0,hm,rfl⟩
    exact (div_le_iff₀ (hpos q hq)).mpr
      (certified_lower hs (positive_semidefinite w t J ht) hp hm0 hm (hpos q hq))

theorem zero_boundary (w : X → I → Y) (J : Finset I) {p : X → ℝ} (hp : Law p) :
    form (kernel w (fun _ => 0) J) p p = 1 := by
  simp [form, kernel, ← mul_sum, hp.2]

/-! Label-dependent increments. In (14), a i y is the reciprocal of
the mass of y in row i. A zero increment is also allowed. -/
def weightedKernel (w : X → I → Y) (a : I → Y → ℝ) (t : I → ℝ)
    (J : Finset I) (x y : X) : ℝ :=
  kernel w (fun i => a i (w x i) * t i) J x y

def weightedCollision (w : X → I → Y) (a : I → Y → ℝ)
    (S : Finset I) (p : X → ℝ) : ℝ :=
  form (fun x y => if project w S x = project w S y then ∏ i ∈ S, a i (w x i)
    else 0) p p

theorem weighted_collision_sq [Fintype Y] (w : X → I → Y) (a : I → Y → ℝ)
    (S : Finset I) (p : X → ℝ) :
    weightedCollision w a S p =
      ∑ b : S → Y, (∏ i : S, a i.val (b i)) *
        (∑ x, if project w S x = b then p x else 0)^2 := by
  unfold weightedCollision form
  simp only [sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : project w S x = project w S y
  · have hprod : (∏ i : S, a i.val (project w S x i)) = ∏ i ∈ S, a i (w x i) :=
      prod_coe_sort S (fun i => a i (w x i))
    have hattach : (∏ i ∈ S.attach, a i.val (project w S x i)) =
        ∏ i ∈ S, a i (w x i) := hprod
    simp [← h, hattach, mul_comm, mul_assoc]
  · simp [h, Ne.symm h]

theorem weighted_expansion (w : X → I → Y) (a : I → Y → ℝ)
    (t : I → ℝ) (J : Finset I) (p : X → ℝ) :
    form (weightedKernel w a t J) p p =
      ∑ S ∈ J.powerset, (∏ i ∈ S, t i) * weightedCollision w a S p := by
  unfold weightedCollision weightedKernel form
  simp only [kernel_expand, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib]
  split <;> ring

/-- For a single law, the simultaneous bound for *all* row parameters
is equivalent to the finite family of inequalities (14). -/
theorem simultaneous_iff [Fintype Y] (w : X → I → Y) (a : I → Y → ℝ)
    (ha : ∀ i y, 0 ≤ a i y) {p : X → ℝ} (hp : Law p) (J : Finset I) :
    (∀ t : I → ℝ, (∀ i, 0 ≤ t i) →
      form (weightedKernel w a t J) p p ≤ (1 + ∏ i ∈ J, (1 + t i)) / 2) ↔
    (∀ S ∈ J.powerset, S.Nonempty → weightedCollision w a S p ≤ 1/2) := by
  constructor
  · intro h S hS hs
    by_contra! hb
    let gap := 2 * weightedCollision w a S p - 1
    have hg : 0 < gap := by unfold gap; linarith
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.card_pos.ne'
    let T := 1 + 2^(k+1)/gap
    have hT : 1 ≤ T := le_add_of_nonneg_right
      (div_nonneg (pow_nonneg (by norm_num) _) hg.le)
    have hT0 := zero_lt_one.trans_le hT
    let t : I → ℝ := fun i => if i ∈ S then T else 0
    have ht (i : I) : 0 ≤ t i := by unfold t; split <;> first | exact hT0.le | exact le_rfl
    have he := h t ht
    rw [weighted_expansion, ← prod_subset (mem_powerset.mp hS)
      (f := fun i => 1 + t i) (fun i _ hi => by simp [t, hi])] at he
    have hc (A : Finset I) : 0 ≤ weightedCollision w a A p := by
      rw [weighted_collision_sq]
      exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => ha _ _) (sq_nonneg _)
    have h1 := (single_le_sum (f := fun A => (∏ i ∈ A, t i) * weightedCollision w a A p)
      (fun A _ => mul_nonneg (prod_nonneg fun i _ => ht i) (hc A)) hS).trans he
    have hprod : (∏ i ∈ S, t i) = T^(k+1) := by
      rw [prod_congr (s₂ := S) (g := fun _ => T) rfl (fun i hi => by simp [t,hi]),
        prod_const, hk]
    have hprod' : (∏ i ∈ S, (1 + t i)) = (1+T)^(k+1) := by
      rw [prod_congr (s₂ := S) (g := fun _ => 1+T) rfl (fun i hi => by simp [t,hi]),
        prod_const, hk]
    rw [hprod, hprod'] at h1
    have h2 : (2:ℝ)^(k+1)*T^k < gap * T * T^k := by
      refine mul_lt_mul_of_pos_right ?_ (pow_pos hT0 _)
      unfold T
      rw [mul_add, mul_one, mul_div_cancel₀ _ hg.ne']
      exact lt_add_of_pos_left _ hg
    unfold gap at h2
    have h3 := binomial_bound hT k
    rw [pow_succ T] at h1 h3
    linarith only [h1,h2,h3,one_le_pow₀ hT (n := k)]
  · intro h t ht
    rw [weighted_expansion, prod_one_add]
    calc
      _ ≤ ∑ S ∈ J.powerset,
          ((if S = ∅ then (1:ℝ)/2 else 0) + (∏ i ∈ S, t i) * (1/2)) := by
        refine sum_le_sum fun S hS => ?_
        by_cases h0 : S = ∅
        · subst S
          have hE : weightedCollision w a ∅ p = collision w ∅ p := by
            simp [weightedCollision, collision]
          rw [hE, collision_empty w hp]
          norm_num
        rw [ite_eq_right h0, zero_add]
        exact mul_le_mul_of_nonneg_left (h S hS (ne_empty_iff_nonempty.mp h0))
          (prod_nonneg fun i _ => ht i)
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul]
        simp only [sum_ite_eq', mem_powerset, empty_subset, ite_true]
        ring

end
end Agreement

#print axioms Agreement.expansion
#print axioms Agreement.collision_sq
#print axioms Agreement.positive_semidefinite
#print axioms Agreement.certified_lower
#print axioms Agreement.optimal_of_potential
#print axioms Agreement.kernel_symm
#print axioms Agreement.form_potential
#print axioms Agreement.average_ge
#print axioms Agreement.form_sub
#print axioms Agreement.potential_of_optimal
#print axioms Agreement.support_equality
#print axioms Agreement.collision_empty
#print axioms Agreement.projection_envelope
#print axioms Agreement.split_contraction
#print axioms Agreement.diagonal
#print axioms Agreement.count_of_envelope
#print axioms Agreement.kernel_expand
#print axioms Agreement.exists_optimal
#print axioms Agreement.strict_positive
#print axioms Agreement.exists_unique_optimal
#print axioms Agreement.duality
#print axioms Agreement.zero_boundary
#print axioms Agreement.weighted_collision_sq
#print axioms Agreement.weighted_expansion
#print axioms Agreement.simultaneous_iff
