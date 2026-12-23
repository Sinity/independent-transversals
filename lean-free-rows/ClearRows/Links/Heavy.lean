module

public import ClearRows.Links.Chain
import ClearRows.Links.Corner
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The bound for all systems

A system `p`, `v` has weights `v i j` of sum at most `1` for each row `i`, and values of pairs
`p i j ≤ v i j * v j i` with `p i j ≤ v i j / 2`. A pair is heavy if `v i j` and `v j i` are more
than `1 / 2`. A system without heavy pairs is covered by `light_bound`. A heavy pair is removed by
moving weight from the pair to the other rows; `mu` is quadratic in the weight that is moved.

* `bound`: `mu p s` is at least `ring #s`, coefficient by coefficient.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I]

/-- The conditions for the values `p` and the weights `v` in the rows `s`. -/
structure System (p v : I → I → ℝ) (s : Finset I) : Prop where
  symm : ∀ i j, p i j = p j i
  nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ p i j
  weight_nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ v i j
  le_mul : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i j ≤ v i j * v j i
  le_half : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i j ≤ v i j / 2
  sum_le : ∀ i ∈ s, ∑ j ∈ s.erase i, v i j ≤ 1

lemma System.mono {p v : I → I → ℝ} {s t : Finset I} (h : System p v s) (hts : t ⊆ s) :
    System p v t where
  symm := h.symm
  nonneg i hi j hj := h.nonneg i (hts hi) j (hts hj)
  weight_nonneg i hi j hj := h.weight_nonneg i (hts hi) j (hts hj)
  le_mul i hi j hj := h.le_mul i (hts hi) j (hts hj)
  le_half i hi j hj := h.le_half i (hts hi) j (hts hj)
  sum_le i hi := (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hts) fun j hj _ ↦
    h.weight_nonneg i (hts hi) j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).trans
      (h.sum_le i (hts hi))

lemma Light.system {v : I → I → ℝ} {s : Finset I} (h : Light v s) : System (both v) v s where
  symm := both_symm v
  nonneg i _ j _ _ := mul_nonneg (h.nonneg i j) (h.nonneg j i)
  weight_nonneg i _ j _ _ := h.nonneg i j
  le_mul _ _ _ _ _ := le_rfl
  le_half i _ j _ _ := by
    have := mul_le_mul_of_nonneg_left (h.le_half j i) (h.nonneg i j)
    unfold both
    linarith
  sum_le := h.sum_le

/-- The bound for fewer than `n` rows. -/
def BoundAll (n : ℕ) (I : Type*) [DecidableEq I] : Prop :=
  ∀ (p v : I → I → ℝ) (s : Finset I), System p v s → #s < n → Nonneg (mu p s - ring #s)

lemma BoundAll.nonneg {n : ℕ} (ih : BoundAll n I) {p v : I → I → ℝ} {s : Finset I}
    (h : System p v s) (hs : #s < n) : Nonneg (mu p s) := by
  simpa using (ih p v s h hs).add (nonneg_ring #s)

/-- Larger values in one row give a smaller polynomial. -/
lemma mu_sub_mu_row {p q : I → I → ℝ} (hp : ∀ i j, p i j = p j i) (hq : ∀ i j, q i j = q j i)
    {s : Finset I} {i : I} (hi : i ∈ s)
    (h : ∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k → p j k = q j k)
    (le : ∀ j ∈ s.erase i, p i j ≤ q i j)
    (pos : ∀ j ∈ s.erase i, Nonneg (mu p ((s.erase i).erase j))) : Nonneg (mu p s - mu q s) := by
  have e : mu p s - mu q s =
      2 * u * ∑ j ∈ s.erase i, C (q i j - p i j) * mu p ((s.erase i).erase j) := by
    have h1 : ∑ j ∈ s.erase i, C (q i j) * mu q ((s.erase i).erase j) =
        ∑ j ∈ s.erase i, C (q i j) * mu p ((s.erase i).erase j) :=
      sum_congr rfl fun j _ ↦ by
        rw [mu_congr hp hq fun k hk l hl ↦ h k (mem_of_mem_erase hk) l (mem_of_mem_erase hl)]
    rw [mu_eq hp hi, mu_eq hq hi, expand, expand, h1, mu_congr hp hq h]
    simp only [C_sub, sub_mul, sum_sub_distrib]
    ring
  rw [e, two_mul]
  exact (nonneg_u.add nonneg_u).mul (Nonneg.sum fun j hj ↦
    (Nonneg.C (sub_nonneg.mpr (le j hj))).mul (pos j hj))

/-- Larger values give a smaller polynomial. -/
lemma mu_sub_mu {n : ℕ} (ih : BoundAll n I) {p q v : I → I → ℝ} {s : Finset I} (hp : System p v s)
    (hq : System q v s) (hs : #s ≤ n) (le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i j ≤ q i j) :
    Nonneg (mu p s - mu q s) := by
  let r (t : Finset I) (i j : I) : ℝ := if i ∈ t ∨ j ∈ t then q i j else p i j
  have hr (t : Finset I) : System (r t) v s := by
    refine ⟨fun i j ↦ ?_, fun i hi j hj h ↦ ?_, hp.weight_nonneg, fun i hi j hj h ↦ ?_,
      fun i hi j hj h ↦ ?_, hp.sum_le⟩
    · simp only [r, or_comm (a := i ∈ t), hp.symm i j, hq.symm i j]
    all_goals
      simp only [r]
      split_ifs
    exacts [hq.nonneg i hi j hj h, hp.nonneg i hi j hj h, hq.le_mul i hi j hj h,
      hp.le_mul i hi j hj h, hq.le_half i hi j hj h, hp.le_half i hi j hj h]
  have key (t : Finset I) : Nonneg (mu p s - mu (r t) s) := by
    induction t using Finset.induction_on with
    | empty =>
      have : r ∅ = p := by
        funext i j
        simp [r]
      rw [this, sub_self]
      exact Nonneg.zero
    | insert i t _ iht =>
      have h : Nonneg (mu (r t) s - mu (r (insert i t)) s) := by
        by_cases hi : i ∈ s
        · refine mu_sub_mu_row (hr t).symm (hr _).symm hi (fun j hj k hk _ ↦ ?_) (fun j hj ↦ ?_)
            fun j hj ↦ ?_
          · simp [r, ne_of_mem_erase hj, ne_of_mem_erase hk]
          · have := le i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
            simp only [r, mem_insert_self, true_or, ite_true]
            split_ifs
            exacts [le_rfl, this]
          · refine ih.nonneg ((hr t).mono ((erase_subset _ _).trans (erase_subset _ _))) ?_
            exact card_erase_le.trans_lt ((card_erase_lt_of_mem hi).trans_le hs)
        · rw [mu_congr (hr t).symm (hr (insert i t)).symm fun j hj k hk _ ↦ by
            have h1 : j ≠ i := fun e ↦ hi (e ▸ hj)
            have h2 : k ≠ i := fun e ↦ hi (e ▸ hk)
            simp [r, h1, h2], sub_self]
          exact Nonneg.zero
      simpa using iht.add h
  rw [mu_congr hq.symm (hr s).symm fun i hi j _ _ ↦ by simp [r, hi]]
  exact key s

/-! ### Two rows with new values -/

/-- New values for the rows `i` and `j`: `c` for the pair, `f` for `i` and `g` for `j`. -/
def glue (p : I → I → ℝ) (i j : I) (c : ℝ) (f g : I → ℝ) (k l : I) : ℝ :=
  if k = i then if l = j then c else f l
  else if k = j then if l = i then c else g l
  else if l = i then f k else if l = j then g k else p k l

lemma glue_symm {p : I → I → ℝ} (hp : ∀ i j, p i j = p j i) {i j : I} (h : i ≠ j) (c : ℝ)
    (f g : I → ℝ) (k l : I) : glue p i j c f g k l = glue p i j c f g l k := by
  unfold glue
  split_ifs <;> simp_all

/-- The polynomial of the system `glue p i j c f g`, where `t` has the other rows. -/
noncomputable def glueMu (p : I → I → ℝ) (t : Finset I) (c : ℝ) (f g : I → ℝ) : ℝ[X] :=
  (w ^ 2 - 2 * u * C c) * mu p t - 2 * u * w * ∑ k ∈ t, C (f k) * mu p (t.erase k) -
    2 * u * w * ∑ l ∈ t, C (g l) * mu p (t.erase l) +
      4 * u ^ 2 * ∑ k ∈ t, ∑ l ∈ t.erase k, C (f k) * C (g l) * mu p ((t.erase k).erase l)

lemma glueMu_comm (p : I → I → ℝ) (t : Finset I) (c : ℝ) (f g : I → ℝ) :
    glueMu p t c f g = glueMu p t c g f := by
  have h : ∑ k ∈ t, ∑ l ∈ t.erase k, C (f k) * C (g l) * mu p ((t.erase k).erase l) =
      ∑ k ∈ t, ∑ l ∈ t.erase k, C (g k) * C (f l) * mu p ((t.erase k).erase l) := by
    rw [sum_comm' (t' := t) (s' := fun l ↦ t.erase l) fun k l ↦ by
      simp only [mem_erase]; tauto]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [erase_right_comm, mul_comm (C (f l))]
  rw [glueMu, glueMu, h]
  ring

lemma mu_glue {p : I → I → ℝ} (hp : ∀ i j, p i j = p j i) {s : Finset I} {i j : I} (hi : i ∈ s)
    (hj : j ∈ s) (h : i ≠ j) (c : ℝ) (f g : I → ℝ) :
    mu (glue p i j c f g) s = glueMu p ((s.erase i).erase j) c f g := by
  have hs := glue_symm hp h c f g
  have ne {k : I} (hk : k ∈ (s.erase i).erase j) : k ≠ i ∧ k ≠ j :=
    ⟨ne_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase hk⟩
  have e {t : Finset I} (ht : t ⊆ (s.erase i).erase j) : mu (glue p i j c f g) t = mu p t :=
    mu_congr hs hp fun k hk l hl _ ↦ by simp [glue, ne (ht hk), ne (ht hl)]
  have ei {k : I} (hk : k ∈ (s.erase i).erase j) : glue p i j c f g i k = f k := by
    simp [glue, ne hk]
  have ej {k : I} (hk : k ∈ (s.erase i).erase j) : glue p i j c f g j k = g k := by
    simp [glue, ne hk, h.symm]
  have eij : glue p i j c f g i j = c := by simp [glue]
  rw [mu_eq_expandTwo hs hi hj h, expandTwo, glueMu, e subset_rfl, eij]
  congr 1
  · congr 1
    · congr 2
      exact sum_congr rfl fun k hk ↦ by rw [ei hk, e (erase_subset _ _)]
    · congr 1
      exact sum_congr rfl fun k hk ↦ by rw [ej hk, e (erase_subset _ _)]
  · congr 1
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun l hl ↦ ?_
    rw [ei hk, ej (mem_of_mem_erase hl), e ((erase_subset _ _).trans (erase_subset _ _))]

/-- The function with the value `x` at `k` and `0` elsewhere. -/
def point (k : I) (x : ℝ) (l : I) : ℝ := if l = k then x else 0

/-- All weight of one row is moved to one other row. -/
lemma exists_point (p : I → I → ℝ) (t : Finset I) (c : ℝ) {x : I → ℝ} (d g : I → ℝ) {r : ℝ}
    (x0 : ∀ k ∈ t, 0 ≤ x k) (hx : ∑ k ∈ t, x k ≤ r) (m : ℕ) (i : I) :
    ∃ k α, (α = 0 ∨ k ∈ t ∧ α = d k) ∧ (glueMu p t c (point k (r * α)) g).coeff m ≤
      (glueMu p t c (fun k ↦ x k * d k) g).coeff m := by
  let y := (w ^ 2 - 2 * u * C c) * mu p t - 2 * u * w * ∑ l ∈ t, C (g l) * mu p (t.erase l)
  let z (k : I) := C (d k) * (4 * u ^ 2 * ∑ l ∈ t.erase k, C (g l) * mu p ((t.erase k).erase l) -
    2 * u * w * mu p (t.erase k))
  have e (x : I → ℝ) (f : I → ℝ) (hf : ∀ k ∈ t, f k = x k * d k) :
      (glueMu p t c f g).coeff m = y.coeff m + ∑ k ∈ t, x k * (z k).coeff m := by
    have h : glueMu p t c f g = y + ∑ k ∈ t, C (x k) * z k := by
      have h1 : ∑ k ∈ t, C (x k) * z k =
          4 * u ^ 2 * ∑ k ∈ t, ∑ l ∈ t.erase k, C (f k) * C (g l) * mu p ((t.erase k).erase l) -
            2 * u * w * ∑ k ∈ t, C (f k) * mu p (t.erase k) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [hf k hk, C_mul]
        simp only [mul_assoc (C (x k) * C (d k)), ← mul_sum, z]
        ring
      rw [h1, glueMu]
      ring
    simp only [h, coeff_add, finsetSum_coeff, coeff_C_mul]
  rw [e x _ fun _ _ ↦ rfl]
  rcases exists_single t (fun k ↦ (z k).coeff m) x x0 hx with h | ⟨k, hk, h⟩
  · refine ⟨i, 0, .inl rfl, ?_⟩
    rw [e 0 _ fun k _ ↦ by simp [point]]
    simpa using h
  · refine ⟨k, d k, .inr ⟨hk, rfl⟩, ?_⟩
    rw [e (point k r) _ fun l _ ↦ by unfold point; split_ifs with h <;> simp [h]]
    simpa [point, hk] using h

/-- The value of `glueMu` if each of the two rows has weight on one other row only. -/
lemma glueMu_point (p : I → I → ℝ) {t : Finset I} (c : ℝ) {k l : I} {x y : ℝ}
    (hk : x = 0 ∨ k ∈ t) (hl : y = 0 ∨ l ∈ t) : glueMu p t c (point k x) (point l y) =
      (w ^ 2 - 2 * u * C c) * mu p t - 2 * u * w * C x * mu p (t.erase k) -
        2 * u * w * C y * mu p (t.erase l) +
          4 * u ^ 2 * C x * C y * if k = l then 0 else mu p ((t.erase k).erase l) := by
  have single {k : I} {x : ℝ} {t : Finset I} (hk : x = 0 ∨ k ∈ t) (f : I → ℝ[X]) :
      ∑ l ∈ t, C (point k x l) * f l = C x * f k := by
    rcases hk with rfl | hk
    · simp [point]
    · rw [sum_eq_single k (fun l _ hl ↦ by simp [point, hl]) fun h ↦ absurd hk h]
      simp [point]
  have h (j : I) (hj : j ∈ t) : ∑ i ∈ t.erase j,
      C (point k x j) * C (point l y i) * mu p ((t.erase j).erase i) =
        C (point k x j) * (C y * if j = l then 0 else mu p ((t.erase j).erase l)) := by
    simp only [mul_assoc, ← mul_sum]
    split_ifs with hjl
    · rw [sum_eq_zero fun i hi ↦ by
        rw [point, ite_eq_right (hjl ▸ ne_of_mem_erase hi), C_0, zero_mul]]
      simp only [mul_zero]
    · rw [single (hl.imp_right fun h ↦ mem_erase.mpr ⟨Ne.symm hjl, h⟩)]
  rw [glueMu, single hk, single hl, sum_congr rfl h, single hk]
  ring

/-- If the value of one pair is raised, the bound for the rows `t` gains a term. -/
lemma sub_ring_of_raise {n : ℕ} (ih : BoundAll n I) {p v : I → I → ℝ} {t : Finset I}
    (h : System p v t) (ht : #t < n) {k l : I} {α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (α1 : α ≤ 1 / 2) (β1 : β ≤ 1 / 2)
    (hk : α = 0 ∨ k ∈ t ∧ α + ∑ j ∈ t.erase k, v k j ≤ 1)
    (hl : β = 0 ∨ l ∈ t ∧ β + ∑ j ∈ t.erase l, v l j ≤ 1) :
    Nonneg (mu p t - 2 * u * (C α * C β * if k = l then 0 else mu p ((t.erase k).erase l)) -
      ring #t) := by
  by_cases hkl : k = l
  · simpa [hkl] using ih p v t h ht
  rcases hk with rfl | ⟨hk, hk1⟩
  · simpa using ih p v t h ht
  rcases hl with rfl | ⟨hl, hl1⟩
  · simpa using ih p v t h ht
  rw [ite_eq_right hkl]
  have hl' : l ∈ t.erase k := mem_erase.mpr ⟨Ne.symm hkl, hl⟩
  have hk' : k ∈ t.erase l := mem_erase.mpr ⟨hkl, hk⟩
  let q (x y : I) : ℝ := p x y + if x = k ∧ y = l ∨ x = l ∧ y = k then α * β else 0
  let v' (x y : I) : ℝ := v x y + if x = k ∧ y = l then α else if x = l ∧ y = k then β else 0
  have hlk := Ne.symm hkl
  have h' : System q v' t := by
    refine ⟨fun x y ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_,
      fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · have e : (x = k ∧ y = l ∨ x = l ∧ y = k) ↔ (y = k ∧ x = l ∨ y = l ∧ x = k) := by tauto
      simp only [q, h.symm x y, e]
    · refine add_nonneg (h.nonneg x hx y hy hxy) ?_
      split_ifs
      exacts [mul_nonneg α0 β0, le_rfl]
    · refine add_nonneg (h.weight_nonneg x hx y hy hxy) ?_
      split_ifs
      exacts [α0, β0, le_rfl]
    · have h1 := h.le_mul x hx y hy hxy
      have h2 := h.weight_nonneg x hx y hy hxy
      have h3 := h.weight_nonneg y hy x hx hxy.symm
      simp only [q, v']
      by_cases c1 : x = k ∧ y = l
      · obtain ⟨rfl, rfl⟩ := c1
        simp only [hkl, hlk, and_self, true_or, ite_true, ite_false]
        nlinarith
      by_cases c2 : x = l ∧ y = k
      · obtain ⟨rfl, rfl⟩ := c2
        simp only [hkl, hlk, and_self, or_true, ite_true, ite_false]
        nlinarith
      · have c3 : ¬ (y = k ∧ x = l) := fun h ↦ c2 ⟨h.2, h.1⟩
        have c4 : ¬ (y = l ∧ x = k) := fun h ↦ c1 ⟨h.2, h.1⟩
        simpa [c1, c2, c3, c4] using h1
    · have h1 := h.le_half x hx y hy hxy
      simp only [q, v']
      by_cases c1 : x = k ∧ y = l
      · simp only [c1, true_or, ite_true, and_self]
        rw [c1.1, c1.2] at h1
        nlinarith
      by_cases c2 : x = l ∧ y = k
      · simp only [c2, or_true, ite_true, and_self, hlk, false_and, ite_false]
        rw [c2.1, c2.2] at h1
        nlinarith
      · simpa [c1, c2] using h1
    · simp only [v', sum_add_distrib]
      by_cases hxk : x = k
      · subst hxk
        have e : ∑ y ∈ t.erase x, (if x = x ∧ y = l then α else if x = l ∧ y = x then β else 0) =
            α := by simp [hkl, hl']
        linarith
      by_cases hxl : x = l
      · subst hxl
        have e : ∑ y ∈ t.erase x, (if x = k ∧ y = x then α else if x = x ∧ y = k then β else 0) =
            β := by simp [hlk, hk']
        linarith
      · simpa [hxk, hxl] using h.sum_le x hx
  have e : mu q t = mu p t - 2 * u * (C α * C β * mu p ((t.erase k).erase l)) := by
    have e1 {s : Finset I} (hs : s ⊆ t.erase k) : mu q s = mu p s :=
      mu_congr h'.symm h.symm fun x hx y hy _ ↦ by
        simp [q, ne_of_mem_erase (hs hx), ne_of_mem_erase (hs hy)]
    have e2 : ∑ j ∈ t.erase k, C (q k j) * mu q ((t.erase k).erase j) =
        ∑ j ∈ t.erase k, C (p k j) * mu p ((t.erase k).erase j) +
          C α * C β * mu p ((t.erase k).erase l) := by
      rw [← sum_ite_eq_of_mem' (t.erase k) l
        (fun j ↦ C α * C β * mu p ((t.erase k).erase j)) hl', ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [e1 (erase_subset _ _)]
      by_cases hjl : j = l
      · simp only [q, hjl, and_self, true_or, ite_true, C_add, C_mul]
        ring
      · simp [q, hjl, hkl]
    rw [mu_eq h'.symm hk, mu_eq h.symm hk, expand, expand, e1 subset_rfl, e2]
    ring
  rw [← e]
  exact ih q v' t h' ht

/-- The number of heavy pairs. -/
noncomputable def heavy (v : I → I → ℝ) (s : Finset I) : ℕ := by
  classical exact #{x ∈ s ×ˢ s | x.1 ≠ x.2 ∧ 1 / 2 < v x.1 x.2 ∧ 1 / 2 < v x.2 x.1}

/-- The polynomial identity for moving the weight `r` away from a heavy pair. -/
lemma move_identity (r α β : ℝ) (M K L Q R S : ℝ[X]) :
    (w ^ 2 - 2 * u * C ((1 - r) / 2)) * M - 2 * u * w * C (r * α) * K - 2 * u * w * C (r * β) * L +
        4 * u ^ 2 * C (r * α) * C (r * β) * Q - S =
      C (1 - 2 * r) * (ring 2 * (M - 2 * u * (C α * C β * Q) - R) + (ring 2 * R - S)) +
        C (2 * r) * ((w ^ 2 - 2 * u * C (1 / 4)) * M - 2 * u * w * C (1 / 2 * α) * K -
          2 * u * w * C (1 / 2 * β) * L + 4 * u ^ 2 * C (1 / 2 * α) * C (1 / 2 * β) * Q - S) +
        2 * C ((1 - 2 * r) * α * β) * u * Q * (1 + C (2 - 2 * r) * (a * b)) := by
  have h : C (1 / 2 : ℝ) * 2 = 1 := by
    rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]
    norm_num
  have h1 : C ((1 - r) / 2) = C (1 / 2) * (1 - C r) := by
    rw [← C_1, ← C_sub, ← C_mul]
    congr 1
    ring
  have h2 : C (1 / 4 : ℝ) = C (1 / 2) * C (1 / 2) := by
    rw [← C_mul]
    norm_num
  have h3 (x : ℝ) : C (2 * x) = 2 * C x := by rw [C_mul]; rfl
  have h4 : C (2 - 2 * r) = 2 - 2 * C r := by rw [C_sub, h3]; rfl
  simp only [h1, h2, h3, h4, C_mul, C_sub, C_1, ring_succ, u, w, a]
  generalize C (1 / 2 : ℝ) = c at h
  linear_combination (2 * ((1 + b) * b)) * ((C r * (2 * c + 1) - (1 - C r)) * M +
    2 * C r * (1 + b + b) * (C α * K + C β * L) -
      2 * C r * (2 * ((1 + b) * b)) * C α * C β * (2 * c + 1) * Q) * h

lemma heavy_lt {v v' : I → I → ℝ} {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h1 : 1 / 2 < v i j) (h2 : 1 / 2 < v j i) (hv : ∀ k, v' i k ≤ 1 / 2 ∧ v' j k ≤ 1 / 2)
    (same : ∀ k l, k ≠ i → k ≠ j → v' k l = v k l) : heavy v' s < heavy v s := by
  classical
  unfold heavy
  refine card_lt_card ((ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨(i, j), ?_, ?_⟩)
  · obtain ⟨hx, hne, h3, h4⟩ := mem_filter.mp hx
    have ne {k l : I} (h : 1 / 2 < v' k l) : k ≠ i ∧ k ≠ j :=
      ⟨by rintro rfl; exact absurd h (not_lt.mpr (hv l).1),
        by rintro rfl; exact absurd h (not_lt.mpr (hv l).2)⟩
    rw [same _ _ (ne h3).1 (ne h3).2] at h3
    rw [same _ _ (ne h4).1 (ne h4).2] at h4
    exact mem_filter.mpr ⟨hx, hne, h3, h4⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij, h1, h2⟩
  · exact fun h ↦ absurd (mem_filter.mp h).2.2.1 (not_lt.mpr (hv j).1)

/-- One heavy pair is removed. -/
lemma heavy_step {n : ℕ} (ih : BoundAll n I) {p v : I → I → ℝ} {s : Finset I} (h : System p v s)
    (hs : #s = n) (IH : ∀ p' v', System p' v' s → heavy v' s < heavy v s →
      Nonneg (mu p' s - ring n)) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h1 : 1 / 2 < v i j) (h2 : 1 / 2 < v j i) : Nonneg (mu p s - ring n) := by
  let t := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hij, hi⟩
  have ct1 := card_erase_add_one hi
  have ct2 : #t + 1 = #(s.erase i) := card_erase_add_one hj'
  have ts : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have ne {k : I} (hk : k ∈ t) : k ≠ i ∧ k ≠ j :=
    ⟨ne_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase hk⟩
  -- The two rows have weight at most `r` on the other rows.
  let r := 1 - min (v i j) (v j i)
  have r0 : r < 1 / 2 := by
    have : 1 / 2 < min (v i j) (v j i) := lt_min h1 h2
    linarith
  have si : ∑ k ∈ t, v i k ≤ r := by
    have h3 := h.sum_le i hi
    rw [← add_sum_erase _ _ hj'] at h3
    have := min_le_left (v i j) (v j i)
    linarith
  have sj : ∑ k ∈ t, v j k ≤ r := by
    have h3 := h.sum_le j hj
    rw [← add_sum_erase _ _ hi', erase_right_comm] at h3
    have := min_le_right (v i j) (v j i)
    linarith
  have vi (k : I) (hk : k ∈ t) : 0 ≤ v i k := h.weight_nonneg i hi k (ts hk) (ne hk).1.symm
  have vj (k : I) (hk : k ∈ t) : 0 ≤ v j k := h.weight_nonneg j hj k (ts hk) (ne hk).2.symm
  have r1 : 0 ≤ r := (sum_nonneg vi).trans si
  have wi (k : I) (hk : k ∈ t) : 0 ≤ v k i := h.weight_nonneg k (ts hk) i hi (ne hk).1
  have wj (k : I) (hk : k ∈ t) : 0 ≤ v k j := h.weight_nonneg k (ts hk) j hj (ne hk).2
  let d (i k : I) : ℝ := min (v k i) (1 / 2)
  -- The largest values for these weights.
  let q := glue p i j ((1 - r) / 2) (fun k ↦ v i k * d i k) (fun k ↦ v j k * d j k)
  have mem {k : I} (hk : k ∈ s) (h1 : k ≠ i) (h2 : k ≠ j) : k ∈ t :=
    mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hk⟩⟩
  have small {f : I → ℝ} (f0 : ∀ k ∈ t, 0 ≤ f k) (hf : ∑ k ∈ t, f k ≤ r) (k : I) (hk : k ∈ t) :
      f k ≤ 1 / 2 := ((single_le_sum f0 hk).trans hf).trans r0.le
  -- The pair of a row `i` with a small weight on `k`.
  have side {i k : I} (hi : i ∈ s) (hk : k ∈ s) (hik : i ≠ k) (hv : v i k ≤ 1 / 2) :
      0 ≤ v i k * d i k ∧ v i k * d i k ≤ v i k * v k i ∧ v i k * d i k ≤ v i k / 2 ∧
        v i k * d i k ≤ v k i / 2 ∧ p i k ≤ v i k * d i k := by
    have h1 := h.weight_nonneg i hi k hk hik
    have h2 := h.weight_nonneg k hk i hi hik.symm
    have h3 := h.le_mul i hi k hk hik
    have h4 := h.le_half i hi k hk hik
    simp only [d]
    rcases min_cases (v k i) (1 / 2 : ℝ) with ⟨e, h5⟩ | ⟨e, h5⟩ <;> rw [e] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have pair : 0 ≤ (1 - r) / 2 ∧ (1 - r) / 2 ≤ v i j * v j i ∧ (1 - r) / 2 ≤ v i j / 2 ∧
      (1 - r) / 2 ≤ v j i / 2 ∧ p i j ≤ (1 - r) / 2 := by
    have h3 := h.le_half i hi j hj hij
    have h4 := h.le_half j hj i hi hij.symm
    rw [h.symm j i] at h4
    have e : 1 - r = min (v i j) (v j i) := sub_sub_cancel _ _
    rw [e]
    rcases min_cases (v i j) (v j i) with ⟨e, h5⟩ | ⟨e, h5⟩ <;> rw [e] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have all (k : I) (hk : k ∈ s) (l : I) (hl : l ∈ s) (hkl : k ≠ l) :
      0 ≤ q k l ∧ q k l ≤ v k l * v l k ∧ q k l ≤ v k l / 2 ∧ p k l ≤ q k l := by
    obtain ⟨c1, c2, c3, c4, c5⟩ := pair
    simp only [q, glue]
    split_ifs with e1 e2 e3 e4 e5 e6
    · subst e1 e2
      exact ⟨c1, c2, c3, c5⟩
    · subst e1
      have hlt := mem hl hkl.symm e2
      obtain ⟨a1, a2, a3, -, a5⟩ := side hk hl hkl (small vi si l hlt)
      exact ⟨a1, a2, a3, a5⟩
    · subst e3 e4
      exact ⟨c1, by rwa [mul_comm], c4, by rwa [h.symm]⟩
    · subst e3
      have hlt := mem hl e4 hkl.symm
      obtain ⟨a1, a2, a3, -, a5⟩ := side hk hl hkl (small vj sj l hlt)
      exact ⟨a1, a2, a3, a5⟩
    · subst e5
      obtain ⟨a1, a2, -, a4, a5⟩ := side hl hk hkl.symm (small vi si k (mem hk e1 e3))
      exact ⟨a1, by rwa [mul_comm (v k l)], a4, by rwa [h.symm]⟩
    · subst e6
      obtain ⟨a1, a2, -, a4, a5⟩ := side hl hk hkl.symm (small vj sj k (mem hk e1 e3))
      exact ⟨a1, by rwa [mul_comm (v k l)], a4, by rwa [h.symm]⟩
    · exact ⟨h.nonneg k hk l hl hkl, h.le_mul k hk l hl hkl, h.le_half k hk l hl hkl, le_rfl⟩
  have hq : System q v s := ⟨glue_symm h.symm hij _ _ _, fun k hk l hl hkl ↦ (all k hk l hl hkl).1,
    h.weight_nonneg, fun k hk l hl hkl ↦ (all k hk l hl hkl).2.1,
    fun k hk l hl hkl ↦ (all k hk l hl hkl).2.2.1, h.sum_le⟩
  have le (k : I) (hk : k ∈ s) (l : I) (hl : l ∈ s) (hkl : k ≠ l) : p k l ≤ q k l :=
    (all k hk l hl hkl).2.2.2
  suffices hq' : Nonneg (mu q s - ring n) by
    simpa using (mu_sub_mu ih h hq hs.le le).add hq'
  rw [mu_glue h.symm hi hj hij]
  change Nonneg (glueMu p t _ _ _ - _)
  -- The weights of the two rows are moved to one other row each.
  have main (k l : I) (α β : ℝ) (hk : α = 0 ∨ k ∈ t ∧ α = d i k) (hl : β = 0 ∨ l ∈ t ∧ β = d j l) :
      Nonneg (glueMu p t ((1 - r) / 2) (point k (r * α)) (point l (r * β)) - ring n) := by
    have half {i k : I} {α : ℝ} (hk : α = 0 ∨ k ∈ t ∧ α = d i k) (w : ∀ k ∈ t, 0 ≤ v k i) :
        0 ≤ α ∧ α ≤ 1 / 2 := by
      rcases hk with rfl | ⟨hk, rfl⟩
      exacts [⟨le_rfl, by norm_num⟩, ⟨le_min (w k hk) (by norm_num), min_le_right _ _⟩]
    obtain ⟨α0, α1⟩ := half hk wi
    obtain ⟨β0, β1⟩ := half hl wj
    have room {i k : I} {α : ℝ} (hi : i ∈ s) (hit : i ∉ t) (hk : α = 0 ∨ k ∈ t ∧ α = d i k) :
        α = 0 ∨ k ∈ t ∧ α + ∑ j ∈ t.erase k, v k j ≤ 1 := by
      refine hk.imp_right fun ⟨hk, e⟩ ↦ ⟨hk, ?_⟩
      have hki : i ≠ k := fun h ↦ hit (h ▸ hk)
      have h3 : v k i + ∑ j ∈ t.erase k, v k j ≤ ∑ j ∈ s.erase k, v k j := by
        rw [← sum_insert fun h ↦ hit (mem_of_mem_erase h)]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x hx _ ↦
          h.weight_nonneg k (ts hk) x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm
        rcases mem_insert.mp hx with rfl | hx
        exacts [mem_erase.mpr ⟨hki, hi⟩, erase_subset_erase _ ts hx]
      have h4 := h.sum_le k (ts hk)
      have h5 : α ≤ v k i := e ▸ min_le_left _ _
      linarith
    have f0 := sub_ring_of_raise ih (h.mono ts) (by omega) α0 β0 α1 β1
      (room hi (fun h ↦ (ne h).1 rfl) hk) (room hj (fun h ↦ (ne h).2 rfl) hl)
    have f1 : Nonneg (glueMu p t (1 / 4) (point k (1 / 2 * α)) (point l (1 / 2 * β)) - ring n) := by
      rw [← mu_glue h.symm hi hj hij]
      let v' (x y : I) : ℝ := if x = i then if y = j ∨ y = k then 1 / 2 else 0
        else if x = j then if y = i ∨ y = l then 1 / 2 else 0 else v x y
      -- The value of a pair of a row `i` with a row `x` of `t`.
      have side' {i k : I} {α : ℝ} (hk : α = 0 ∨ k ∈ t ∧ α = d i k) (α0 : 0 ≤ α) (α1 : α ≤ 1 / 2)
          {x : I} (hx : 0 ≤ v x i) : 0 ≤ point k (1 / 2 * α) x ∧
            point k (1 / 2 * α) x ≤ (if x = k then 1 / 2 else 0) * v x i ∧
            point k (1 / 2 * α) x ≤ (if x = k then 1 / 2 else 0) / 2 ∧
            point k (1 / 2 * α) x ≤ v x i / 2 := by
        unfold point
        split_ifs with hxk
        · subst hxk
          have : α ≤ v x i := by
            rcases hk with rfl | ⟨-, rfl⟩
            exacts [hx, min_le_left _ _]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      have all' (x : I) (hx : x ∈ s) (y : I) (hy : y ∈ s) (hxy : x ≠ y) :
          let e := glue p i j (1 / 4) (point k (1 / 2 * α)) (point l (1 / 2 * β)) x y
          0 ≤ e ∧ 0 ≤ v' x y ∧ e ≤ v' x y * v' y x ∧ e ≤ v' x y / 2 := by
        have half0 (c : Prop) [Decidable c] : (0 : ℝ) ≤ if c then 1 / 2 else 0 := by
          split_ifs <;> norm_num
        by_cases e1 : x = i
        · subst e1
          by_cases e2 : y = j
          · subst e2
            simp only [glue, v', hij.symm, ite_true, ite_false, true_or]
            norm_num
          · have hyt := mem hy hxy.symm e2
            obtain ⟨a1, a2, a3, -⟩ := side' hk α0 α1 (wi y hyt)
            simp only [glue, v', e2, hxy.symm, ite_true, ite_false, false_or]
            exact ⟨a1, half0 _, a2, a3⟩
        by_cases e3 : x = j
        · subst e3
          by_cases e4 : y = i
          · subst e4
            simp only [glue, v', e1, ite_true, ite_false, true_or]
            norm_num
          · have hyt := mem hy e4 hxy.symm
            obtain ⟨a1, a2, a3, -⟩ := side' hl β0 β1 (wj y hyt)
            simp only [glue, v', e1, e4, hxy.symm, ite_true, ite_false, false_or]
            exact ⟨a1, half0 _, a2, a3⟩
        have hxt := mem hx e1 e3
        by_cases e5 : y = i
        · subst e5
          obtain ⟨a1, a2, -, a4⟩ := side' hk α0 α1 (wi x hxt)
          simp only [glue, v', e1, e3, ite_true, ite_false, false_or]
          exact ⟨a1, wi x hxt, by rwa [mul_comm (v x y)], a4⟩
        by_cases e6 : y = j
        · subst e6
          obtain ⟨a1, a2, -, a4⟩ := side' hl β0 β1 (wj x hxt)
          simp only [glue, v', e1, e3, e5, ite_true, ite_false, false_or]
          exact ⟨a1, wj x hxt, by rwa [mul_comm (v x y)], a4⟩
        simp only [glue, v', e1, e3, e5, e6, ite_false]
        exact ⟨h.nonneg x hx y hy hxy, h.weight_nonneg x hx y hy hxy, h.le_mul x hx y hy hxy,
          h.le_half x hx y hy hxy⟩
      have two (a b : I) (u : Finset I) : ∑ y ∈ u, (if y = a ∨ y = b then 1 / 2 else 0 : ℝ) ≤
          1 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h1 : #{y ∈ u | y = a ∨ y = b} ≤ 2 :=
          (card_le_card fun y hy ↦ by simpa using (mem_filter.mp hy).2).trans
            (card_le_two (a := a) (b := b))
        have h2 : (#{y ∈ u | y = a ∨ y = b} : ℝ) ≤ 2 := by exact_mod_cast h1
        linarith
      refine IH _ v' ⟨glue_symm h.symm hij _ _ _, fun x hx y hy hxy ↦ (all' x hx y hy hxy).1,
        fun x hx y hy hxy ↦ (all' x hx y hy hxy).2.1,
        fun x hx y hy hxy ↦ (all' x hx y hy hxy).2.2.1,
        fun x hx y hy hxy ↦ (all' x hx y hy hxy).2.2.2, fun x hx ↦ ?_⟩
        (heavy_lt hi hj hij h1 h2 (fun y ↦ ⟨?_, ?_⟩) fun x y hx hy ↦ by simp [v', hx, hy])
      · simp only [v']
        split_ifs
        exacts [two _ _ _, two _ _ _, h.sum_le x hx]
      · simp only [v', ite_true]
        split_ifs <;> norm_num
      · simp only [v', hij.symm, ite_false, ite_true]
        split_ifs <;> norm_num
    have hk' {x : ℝ} : x * α = 0 ∨ k ∈ t :=
      hk.imp (fun h ↦ by rw [h, mul_zero]) And.left
    have hl' {x : ℝ} : x * β = 0 ∨ l ∈ t :=
      hl.imp (fun h ↦ by rw [h, mul_zero]) And.left
    rw [glueMu_point p _ hk' hl'] at f1 ⊢
    rw [move_identity r α β _ _ _ _ (ring #t)]
    have hn : 2 + #t = n := by omega
    have q0 : Nonneg (if k = l then 0 else mu p ((t.erase k).erase l)) := by
      split_ifs
      · exact Nonneg.zero
      · refine ih.nonneg ((h.mono ts).mono ((erase_subset _ _).trans (erase_subset _ _))) ?_
        have := (card_erase_le (s := t.erase k) (a := l)).trans card_erase_le
        omega
    have two : Nonneg (2 : ℝ[X]) := Nonneg.C (r := 2) (by norm_num)
    refine (((Nonneg.C (by linarith)).mul (((nonneg_ring 2).mul f0).add
      (hn ▸ ring_mul_ring 2 #t))).add ((Nonneg.C (by linarith)).mul f1)).add
        ((((two.mul (Nonneg.C ?_)).mul nonneg_u).mul q0).mul (Nonneg.one.add
          ((Nonneg.C (by linarith)).mul (nonneg_a.mul nonneg_b))))
    exact mul_nonneg (mul_nonneg (by linarith) α0) β0
  intro m
  obtain ⟨k, α, hk, e1⟩ := exists_point p t ((1 - r) / 2) (d i) (fun k ↦ v j k * d j k) vi si m i
  obtain ⟨l, β, hl, e2⟩ := exists_point p t ((1 - r) / 2) (d j) (point k (r * α)) vj sj m i
  have h3 := main k l α β hk hl m
  rw [glueMu_comm] at e2
  rw [glueMu_comm p t _ _ (point k (r * α))] at e2
  rw [coeff_sub] at h3 ⊢
  linarith

/-- **The bound**, coefficient by coefficient. -/
theorem bound (n : ℕ) : BoundAll n I := by
  induction n with
  | zero => exact fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro p v s h hs
    rcases (Nat.lt_succ_iff.mp hs).lt_or_eq with hs | hs
    · exact ih p v s h hs
    rw [hs]
    clear * - ih h hs
    induction hm : heavy v s using Nat.strong_induction_on generalizing p v with
    | _ m IH =>
      subst hm
      by_cases hv : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ 1 / 2 < v i j ∧ 1 / 2 < v j i
      · obtain ⟨i, hi, j, hj, hij, h1, h2⟩ := hv
        exact heavy_step ih h hs (fun p' v' h' lt ↦ IH _ lt p' v' h' rfl) hi hj hij h1 h2
      push Not at hv
      -- Without heavy pairs, weights above `1 / 2` can be lowered to `1 / 2`.
      let x (i j : I) : ℝ := if i ∈ s ∧ j ∈ s ∧ i ≠ j then min (v i j) (1 / 2) else 0
      have ex {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : x i j = min (v i j) (1 / 2) :=
        ite_eq_left ⟨hi, hj, hij⟩
      have hx : Light x s := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_⟩
        · simp only [x]
          split_ifs with h3
          exacts [le_min (h.weight_nonneg i h3.1 j h3.2.1 h3.2.2) (by norm_num), le_rfl]
        · simp only [x]
          split_ifs
          exacts [min_le_right _ _, by norm_num]
        · refine le_trans (sum_le_sum fun j hj ↦ ?_) (h.sum_le i hi)
          rw [ex hi (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm]
          exact min_le_left _ _
      have le : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i j ≤ both x i j := fun i hi j hj hij ↦ by
        have h1 := h.le_mul i hi j hj hij
        have h2 := h.le_half i hi j hj hij
        have h3 := h.le_half j hj i hi hij.symm
        have h4 := hv i hi j hj hij
        rw [h.symm j i] at h3
        rw [both, ex hi hj hij, ex hj hi hij.symm]
        rcases le_or_gt (v i j) (1 / 2) with h5 | h5
        · rw [min_eq_left h5]
          rcases le_or_gt (v j i) (1 / 2) with h6 | h6
          · rwa [min_eq_left h6]
          · rw [min_eq_right h6.le]
            linarith
        · rw [min_eq_right h5.le, min_eq_left (h4 h5)]
          linarith
      have hp : System p x s := ⟨h.symm, h.nonneg, hx.system.weight_nonneg, le,
        fun i hi j hj hij ↦ (le i hi j hj hij).trans (hx.system.le_half i hi j hj hij),
        hx.sum_le⟩
      have h5 := light_bound (fun v s hv hs ↦ ih _ v s hv.system hs) hx hs
      simpa using (mu_sub_mu ih hp hx.system hs.le le).add h5

end ClearRows.Links
