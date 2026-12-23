module

public import ClearRows.Systems.Conflicts
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The conflicts of one label

One label is fixed. For a row `j`, `b j v` is one if the label `v` of the row `j` is in conflict
with the fixed label, and zero otherwise. In a choice `x` the fixed label has `hits b J x` conflicts
with the rows in `J`. A row with `m` conflicts adds `1 - m + over m` to the number of rows without
conflict, where `over m = max (m - 1) 0`.

* `label_bound`: the bound for one label, if `J` has at least five rows.
-/

@[expose] public section

namespace ClearRows.Pairs

open Finset Function

variable {I V : Type*} [DecidableEq I]

/-- The number of conflicts of a fixed label with the rows in `J`. -/
def hits (b : I → V → ℝ) (J : Finset I) (x : I → V) : ℝ := ∑ j ∈ J, b j (x j)

/-- The part of `m` above one. -/
noncomputable def over (m : ℝ) : ℝ := max (m - 1) 0

lemma over_nonneg (m : ℝ) : 0 ≤ over m := le_max_right _ _

lemma over_mono {m m' : ℝ} (h : m ≤ m') : over m ≤ over m' :=
  max_le_max_right _ (sub_le_sub_right h 1)

lemma over_zero : over 0 = 0 := by simp [over]

lemma over_add_one {m : ℝ} (h : 0 ≤ m) : over (m + 1) = m := by simp [over, h]

/-- The numbers that occur. -/
lemma over_bounds (m : ℕ) : over m * m = m * (m - 1) ∧
    (m * (m - 1) / 2 - m * (m - 1) * (m - 2) / 6 : ℝ) ≤ over m ∧
    (m * (m - 1) / 2 - m * (m - 1) * (m - 2) / 3 : ℝ) ≤ m * (over m - over (m - 1)) - over m := by
  rcases m with _ | _ | m
  · simp [over]
  · simp [over]
  · have h1 : over ((m + 1 + 1 : ℕ) : ℝ) = m + 1 := by
      push_cast
      exact over_add_one (by positivity)
    have h2 : over (((m + 1 + 1 : ℕ) : ℝ) - 1) = m := by
      push_cast
      rw [add_sub_cancel_right]
      exact over_add_one (by positivity)
    rw [h1, h2]
    push_cast
    have h : (0 : ℝ) ≤ m * (m - 1) := by
      rcases m with _ | m
      · simp
      · push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h0 := Nat.cast_nonneg (α := ℝ) m
    refine ⟨by ring, ?_, ?_⟩ <;> nlinarith [mul_nonneg h0 h]

variable {b : I → V → ℝ} (hb : ∀ j v, b j v = 0 ∨ b j v = 1)

include hb

lemma hits_eq_natCast (J : Finset I) (x : I → V) : ∃ m : ℕ, hits b J x = m := by
  induction J using Finset.induction_on with
  | empty => exact ⟨0, by simp [hits]⟩
  | insert j J hj ih =>
    obtain ⟨m, hm⟩ := ih
    have e : hits b (insert j J) x = b j (x j) + hits b J x := sum_insert hj
    rcases hb j (x j) with h | h
    · exact ⟨m, by rw [e, h, hm, zero_add]⟩
    · exact ⟨m + 1, by rw [e, h, hm, Nat.cast_add_one, add_comm]⟩

lemma hits_nonneg (J : Finset I) (x : I → V) : 0 ≤ hits b J x := by
  obtain ⟨m, hm⟩ := hits_eq_natCast hb J x
  exact hm ▸ Nat.cast_nonneg m

omit hb in
lemma hits_erase {J : Finset I} {j : I} (hj : j ∈ J) (x : I → V) :
    hits b J x = b j (x j) + hits b (J.erase j) x := (add_sum_erase J (fun j ↦ b j (x j)) hj).symm

/-- One row is left out. -/
lemma sum_over_erase (J : Finset I) (x : I → V) :
    ∑ j ∈ J, over (hits b (J.erase j) x) =
      #J * over (hits b J x) - hits b J x * (over (hits b J x) - over (hits b J x - 1)) := by
  have h (j : I) (hj : j ∈ J) : over (hits b (J.erase j) x) =
      over (hits b J x) - b j (x j) * (over (hits b J x) - over (hits b J x - 1)) := by
    rw [hits_erase hj]
    rcases hb j (x j) with h | h <;> rw [h] <;> ring_nf
  rw [sum_congr rfl h, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, hits]

lemma mul_hits_sub_one (J : Finset I) (x : I → V) : hits b J x * (hits b J x - 1) =
    ∑ j ∈ J, b j (x j) * hits b (J.erase j) x := by
  nth_rw 1 [hits]
  rw [sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hits_erase hj]
  rcases hb j (x j) with h | h <;> rw [h] <;> ring

lemma mul_hits_sub_two (J : Finset I) (x : I → V) :
    hits b J x * (hits b J x - 1) * (hits b J x - 2) =
      ∑ j ∈ J, b j (x j) * (hits b (J.erase j) x * (hits b (J.erase j) x - 1)) := by
  rw [mul_assoc]
  nth_rw 1 [hits]
  rw [sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hits_erase hj]
  rcases hb j (x j) with h | h <;> rw [h] <;> ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The conflicts among the other rows, by the number of labels that are in conflict with the fixed
label. -/
lemma over_mul_sum_eq (J : Finset I) (x : I → V) :
    over (hits b J x) * ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k) =
      ∑ j ∈ J, ∑ k ∈ J.erase j,
        (2 * ((1 - b j (x j)) * (1 - b k (x k)) * conf G (x j) (x k) *
            over (hits b ((J.erase j).erase k) x)) +
          3 * (b j (x j) * (1 - b k (x k)) * conf G (x j) (x k) *
            hits b ((J.erase j).erase k) x) +
          b j (x j) * b k (x k) * conf G (x j) (x k) *
            (1 + hits b ((J.erase j).erase k) x)) := by
  have swap : ∑ j ∈ J, ∑ k ∈ J.erase j, (1 - b j (x j)) * b k (x k) * conf G (x j) (x k) =
      ∑ j ∈ J, ∑ k ∈ J.erase j, b j (x j) * (1 - b k (x k)) * conf G (x j) (x k) := by
    rw [sum_comm' (t' := J) (s' := fun k ↦ J.erase k) fun j k ↦ by
      simp only [mem_erase]; tauto]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [conf_symm, mul_comm (1 - _)]
  have h : ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k) =
      ∑ j ∈ J, ∑ k ∈ J.erase j, (2 * (1 - b j (x j)) * (1 - b k (x k)) +
        3 * b j (x j) * (1 - b k (x k)) + b j (x j) * b k (x k)) * conf G (x j) (x k) := by
    have e1 : ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k) =
        ∑ j ∈ J, ∑ k ∈ J.erase j, (2 * (1 - b j (x j)) * (1 - b k (x k)) +
          b j (x j) * (1 - b k (x k)) + b j (x j) * b k (x k)) * conf G (x j) (x k) +
          2 * ∑ j ∈ J, ∑ k ∈ J.erase j, (1 - b j (x j)) * b k (x k) * conf G (x j) (x k) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    rw [e1, swap]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  rw [h, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h0 := hits_nonneg hb ((J.erase j).erase k) x
  rw [hits_erase hj, hits_erase hk]
  rcases hb j (x j) with h1 | h1 <;> rcases hb k (x k) with h2 | h2 <;> rw [h1, h2]
  · rw [zero_add, zero_add]
    ring
  · rw [zero_add, add_comm 1, over_add_one h0]
    ring
  · rw [zero_add, add_comm 1, over_add_one h0]
    ring
  · rw [add_comm 1, over_add_one (by linarith)]
    ring

variable [Fintype I] [Fintype V] {w : I → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u)
  (w1 : ∀ i, ∑ u, w i u = 1) {p : I → ℝ} (hp : ∀ j, ∑ v, w j v * b j v = p j)

omit hb in
include w1 hp in
lemma mean_hits (J : Finset I) : mean w (hits b J) = ∑ j ∈ J, p j := by
  change mean w (fun x ↦ ∑ j ∈ J, b j (x j)) = _
  rw [mean_sum]
  exact sum_congr rfl fun j _ ↦ (mean_one w1 j (b j)).trans (hp j)

omit hb in
include w1 hp in
/-- A row outside `J` is independent of the rows in `J`. -/
lemma mean_mul_hits {J : Finset I} {j : I} (hj : j ∉ J) (f : ℝ → ℝ) :
    mean w (fun x ↦ b j (x j) * f (hits b J x)) = p j * mean w fun x ↦ f (hits b J x) := by
  rw [mean_mul w1 {j} (fun x y h ↦ by rw [h j (mem_singleton_self j)]) fun x y h ↦ ?_,
    mean_one w1, hp]
  rw [hits, hits, sum_congr rfl fun k hk ↦ by
    rw [h k (by rw [mem_singleton]; rintro rfl; exact hj hk)]]

include w1 hp in
lemma mean_mul_hits_sub_one (J : Finset I) :
    mean w (fun x ↦ hits b J x * (hits b J x - 1)) = ∑ j ∈ J, p j * ∑ k ∈ J.erase j, p k := by
  simp only [mul_hits_sub_one hb, mean_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  exact (mean_mul_hits w1 hp (notMem_erase j J) id).trans (congrArg _ (mean_hits w1 hp _))

include w1 hp in
lemma mean_mul_hits_sub_two (J : Finset I) :
    mean w (fun x ↦ hits b J x * (hits b J x - 1) * (hits b J x - 2)) =
      (∑ j ∈ J, p j) * (∑ j ∈ J, p j * ∑ k ∈ J.erase j, p k) -
        2 * ∑ j ∈ J, p j ^ 2 * ∑ k ∈ J.erase j, p k := by
  have h (j : I) (hj : j ∈ J) : ∑ k ∈ J.erase j, p k * ∑ l ∈ (J.erase j).erase k, p l =
      (∑ k ∈ J.erase j, p k) ^ 2 - ∑ k ∈ J.erase j, p k ^ 2 := by
    rw [sq, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← add_sum_erase _ _ hk]
    ring
  have h2 : ∑ j ∈ J, p j * ∑ k ∈ J.erase j, p k ^ 2 = ∑ j ∈ J, p j ^ 2 * ∑ k ∈ J.erase j, p k := by
    simp only [mul_sum]
    rw [sum_comm' (t' := J) (s' := fun k ↦ J.erase k) fun j k ↦ by
      simp only [mem_erase]; tauto]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ mul_comm _ _
  simp only [mul_hits_sub_two hb, mean_sum]
  rw [sum_congr rfl fun j hj ↦ by
    rw [mean_mul_hits w1 hp (notMem_erase j J) fun m ↦ m * (m - 1), mean_mul_hits_sub_one hb w1 hp,
      h j hj, mul_sub], sum_sub_distrib, h2, mul_sum, two_mul, ← sub_sub, sub_left_inj,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← add_sum_erase J p hj]
  ring

omit hb in
include w1 in
/-- Two rows outside `J` are independent of the rows in `J`. -/
lemma mean_mul_hits_pair {J : Finset I} {j k : I} (hj : j ∉ J) (hk : k ∉ J) (φ : V → V → ℝ)
    (f : ℝ → ℝ) : mean w (fun x ↦ φ (x j) (x k) * f (hits b J x)) =
      mean w (fun x ↦ φ (x j) (x k)) * mean w fun x ↦ f (hits b J x) := by
  refine mean_mul w1 {j, k} (fun x y h ↦ by rw [h j (by simp), h k (by simp)]) fun x y h ↦ ?_
  rw [hits, hits, sum_congr rfl fun l hl ↦ by
    rw [h l (by rw [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> contradiction)]]

omit hb in
include w0 w1 in
/-- The conflicts of a label with the other rows in `J`. -/
lemma sum_mean_mul_conf_le {J : Finset I} {j : I}
    (half : ∀ v, w j v ≠ 0 → ∑ k ∈ J.erase j, load G w j k v ≤ 1 / 2) {f : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) : ∑ k ∈ J.erase j, mean w (fun x ↦ f (x j) * conf G (x j) (x k)) ≤
      (∑ v, w j v * f v) / 2 := by
  have h (k : I) (hk : k ∈ J.erase j) : mean w (fun x ↦ f (x j) * conf G (x j) (x k)) =
      ∑ v, w j v * f v * load G w j k v := by
    have hjk : j ≠ k := (ne_of_mem_erase hk).symm
    rw [mean_pair w1 hjk fun u v ↦ f u * conf G u v]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [load, rowLoad, hjk, ite_false, mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [sum_congr rfl h, sum_comm, sum_div]
  refine sum_le_sum fun v _ ↦ ?_
  rw [← mul_sum]
  by_cases hv : w j v = 0
  · simp [hv]
  · have := mul_le_mul_of_nonneg_left (half v hv) (mul_nonneg (w0 j v) (hf v))
    linarith

include hb w0 w1 hp in
/-- The mean of the conflicts among the other rows. -/
lemma mean_over_mul_sum_le {J : Finset I}
    (half : ∀ j ∈ J, ∀ v, w j v ≠ 0 → ∑ k ∈ J.erase j, load G w j k v ≤ 1 / 2)
    (small : ∑ j ∈ J, p j ≤ 1 / 2) :
    mean w (fun x ↦ over (hits b J x) *
        ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k)) ≤
      ∑ j ∈ J, (mean w (fun x ↦ over (hits b (J.erase j) x)) +
        p j * ((∑ k ∈ J.erase j, p k) * (5 / 2 - 2 * ∑ k ∈ J.erase j, p k))) := by
  have b0 (j : I) (v : V) : 0 ≤ b j v := by rcases hb j v with h | h <;> simp [h]
  have b1 (j : I) (v : V) : 0 ≤ 1 - b j v := by rcases hb j v with h | h <;> simp [h]
  have p0 (j : I) : 0 ≤ p j := hp j ▸ sum_nonneg fun v _ ↦ mul_nonneg (w0 j v) (b0 j v)
  let e (j : I) : ℝ := mean w fun x ↦ over (hits b (J.erase j) x)
  let a (j k : I) : ℝ := mean w fun x ↦ (1 - b j (x j)) * (1 - b k (x k)) * conf G (x j) (x k)
  let c (j k : I) : ℝ := mean w fun x ↦ b j (x j) * (1 - b k (x k)) * conf G (x j) (x k)
  let d (j k : I) : ℝ := mean w fun x ↦ b j (x j) * b k (x k) * conf G (x j) (x k)
  have nonneg {f : (I → V) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean w f := by
    simpa [mean] using mean_mono w0 (f := fun _ ↦ 0) fun x _ ↦ h x
  have a0 (j k : I) : 0 ≤ a j k :=
    nonneg fun x ↦ mul_nonneg (mul_nonneg (b1 _ _) (b1 _ _)) (conf_nonneg _ _)
  have c0 (j k : I) : 0 ≤ c j k :=
    nonneg fun x ↦ mul_nonneg (mul_nonneg (b0 _ _) (b1 _ _)) (conf_nonneg _ _)
  have d0 (j k : I) : 0 ≤ d j k :=
    nonneg fun x ↦ mul_nonneg (mul_nonneg (b0 _ _) (b0 _ _)) (conf_nonneg _ _)
  have asymm (j k : I) : a j k = a k j := by
    simp only [a, conf_symm (G := G), mul_comm (1 - b j _)]
  have pair (j : I) (hj : j ∈ J) (k : I) (hk : k ∈ J.erase j) :
      mean w (fun x ↦ 2 * ((1 - b j (x j)) * (1 - b k (x k)) * conf G (x j) (x k) *
            over (hits b ((J.erase j).erase k) x)) +
          3 * (b j (x j) * (1 - b k (x k)) * conf G (x j) (x k) *
            hits b ((J.erase j).erase k) x) +
          b j (x j) * b k (x k) * conf G (x j) (x k) *
            (1 + hits b ((J.erase j).erase k) x)) ≤
        a j k * (e j + e k) + 3 * c j k * ∑ k ∈ J.erase j, p k +
          d j k * (1 + ∑ k ∈ J.erase j, p k) := by
    have hj' : j ∉ (J.erase j).erase k := fun h ↦ notMem_erase j J (mem_of_mem_erase h)
    have hk' := notMem_erase k (J.erase j)
    have h1 := mean_mul_hits_pair (b := b) w1 hj' hk'
      (fun u v ↦ (1 - b j u) * (1 - b k v) * conf G u v) over
    have h2 := mean_mul_hits_pair (b := b) w1 hj' hk'
      (fun u v ↦ b j u * (1 - b k v) * conf G u v) id
    have h3 := mean_mul_hits_pair (b := b) w1 hj' hk'
      (fun u v ↦ b j u * b k v * conf G u v) (1 + ·)
    have h4 : mean w (hits b ((J.erase j).erase k)) ≤ ∑ k ∈ J.erase j, p k := by
      rw [mean_hits w1 hp, ← add_sum_erase _ _ hk]
      linarith [p0 k]
    have h5 : mean w (fun x ↦ over (hits b ((J.erase j).erase k) x)) ≤ e j :=
      mean_mono w0 fun x _ ↦ over_mono (by rw [hits_erase hk]; linarith [b0 k (x k)])
    have h6 : mean w (fun x ↦ over (hits b ((J.erase j).erase k) x)) ≤ e k :=
      mean_mono w0 fun x _ ↦ over_mono (by
        rw [erase_right_comm, hits_erase (mem_erase.mpr ⟨(ne_of_mem_erase hk).symm, hj⟩)]
        linarith [b0 j (x j)])
    simp only [id] at h2
    rw [mean_add, mean_add, mean_mul_left, mean_mul_left, h1, h2, h3, mean_add, mean_const w1]
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) (a0 j k)
    have h8 := mul_le_mul_of_nonneg_left h4 (c0 j k)
    have h9 := mul_le_mul_of_nonneg_left h4 (d0 j k)
    simp only [a, c, d] at h7 h8 h9 ⊢
    linarith
  have row (j : I) (hj : j ∈ J) : ∑ k ∈ J.erase j, (2 * a j k * e j +
      3 * c j k * ∑ k ∈ J.erase j, p k + d j k * (1 + ∑ k ∈ J.erase j, p k)) ≤
        e j + p j * ((∑ k ∈ J.erase j, p k) * (5 / 2 - 2 * ∑ k ∈ J.erase j, p k)) := by
    have h1 : ∑ k ∈ J.erase j, a j k ≤ 1 / 2 := by
      have h := sum_mean_mul_conf_le G w0 w1 (half j hj) (f := fun _ ↦ 1) fun _ ↦ zero_le_one
      simp only [mul_one, w1] at h
      refine (sum_le_sum fun k _ ↦ mean_mono w0 fun x _ ↦ ?_).trans h
      refine mul_le_mul_of_nonneg_right ?_ (conf_nonneg _ _)
      exact (mul_le_of_le_one_right (b1 _ _) (by linarith [b0 k (x k)])).trans
        (by linarith [b0 j (x j)])
    have h2 : ∑ k ∈ J.erase j, c j k + ∑ k ∈ J.erase j, d j k ≤ p j / 2 := by
      have h := sum_mean_mul_conf_le G w0 w1 (half j hj) (b0 j)
      rw [hp] at h
      refine le_of_eq_of_le ?_ h
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← mean_add]
      exact congrArg _ (funext fun x ↦ by ring)
    have h3 : ∑ k ∈ J.erase j, d j k ≤ p j * ∑ k ∈ J.erase j, p k := by
      rw [mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have h : mean w (fun x ↦ b j (x j) * b k (x k)) = p j * p k := by
        rw [mean_mul w1 {j} (f := fun x ↦ b j (x j)) (g := fun x ↦ b k (x k))
          (fun x y h ↦ by rw [h j (mem_singleton_self j)])
          (fun x y h ↦ by rw [h k (by simpa using ne_of_mem_erase hk)]), mean_one w1, mean_one w1,
          hp, hp]
      refine (mean_mono w0 fun x _ ↦ ?_).trans_eq h
      refine mul_le_of_le_one_right (mul_nonneg (b0 _ _) (b0 _ _)) ?_
      unfold conf
      split_ifs <;> norm_num
    have e0 : 0 ≤ e j := nonneg fun x ↦ over_nonneg _
    have s0 : 0 ≤ ∑ k ∈ J.erase j, p k := sum_nonneg fun k _ ↦ p0 k
    have s1 : ∑ k ∈ J.erase j, p k ≤ 1 / 2 := by
      rw [← add_sum_erase J p hj] at small
      linarith [p0 j]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
    have h4 := mul_le_mul_of_nonneg_right h1 e0
    have h5 := mul_le_mul_of_nonneg_right h2 s0
    have h6 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 - 2 * ∑ k ∈ J.erase j, p k)
    linarith
  have sym : ∑ j ∈ J, ∑ k ∈ J.erase j, a j k * (e j + e k) =
      ∑ j ∈ J, ∑ k ∈ J.erase j, 2 * a j k * e j := by
    have h : ∑ j ∈ J, ∑ k ∈ J.erase j, a j k * e k = ∑ j ∈ J, ∑ k ∈ J.erase j, a j k * e j := by
      rw [sum_comm' (t' := J) (s' := fun k ↦ J.erase k) fun j k ↦ by
        simp only [mem_erase]; tauto]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by rw [asymm]
    simp only [mul_add, sum_add_distrib, h, mul_assoc, ← mul_sum]
    ring
  simp only [over_mul_sum_eq hb G, mean_sum]
  refine (sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ pair j hj k hk).trans ?_
  refine le_trans (le_of_eq ?_) (sum_le_sum row)
  simp only [sum_add_distrib, sym]

include hb w0 w1 hp in
/-- **The bound for one label.** -/
theorem label_bound {J : Finset I} (hJ : 5 ≤ #J)
    (half : ∀ j ∈ J, ∀ v, w j v ≠ 0 → ∑ k ∈ J.erase j, load G w j k v ≤ 1 / 2)
    (small : ∑ j ∈ J, p j ≤ 1 / 2) :
    -2 * ∑ j ∈ J, p j * ∑ k ∈ J.erase j, p k ≤
      mean w fun x ↦ over (hits b J x) * (2 * #J - 3 * hits b J x -
        ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k)) := by
  have p0 (j : I) : 0 ≤ p j := hp j ▸ sum_nonneg fun v _ ↦ mul_nonneg (w0 j v) (by
    rcases hb j v with h | h <;> simp [h])
  have m2 := mean_mul_hits_sub_one hb w1 hp J
  have m3 := mean_mul_hits_sub_two hb w1 hp J
  have h1 := mean_over_mul_sum_le hb G w0 w1 hp half small
  set s := ∑ j ∈ J, p j
  set M := ∑ j ∈ J, p j * ∑ k ∈ J.erase j, p k
  set R := ∑ j ∈ J, p j ^ 2 * ∑ k ∈ J.erase j, p k
  have h2 : mean w (fun x ↦ over (hits b J x) * hits b J x) = M := by
    rw [← m2]
    refine congrArg _ (funext fun x ↦ ?_)
    obtain ⟨m, hm⟩ := hits_eq_natCast hb J x
    rw [hm]
    exact (over_bounds m).1
  have h3 : M / 2 - (s * M - 2 * R) / 6 ≤ mean w fun x ↦ over (hits b J x) := by
    have e (x : I → V) : hits b J x * (hits b J x - 1) / 2 -
        hits b J x * (hits b J x - 1) * (hits b J x - 2) / 6 =
          1 / 2 * (hits b J x * (hits b J x - 1)) -
            1 / 6 * (hits b J x * (hits b J x - 1) * (hits b J x - 2)) := by ring
    have h := mean_mono w0 (f := fun x ↦ hits b J x * (hits b J x - 1) / 2 -
        hits b J x * (hits b J x - 1) * (hits b J x - 2) / 6) (g := fun x ↦ over (hits b J x))
      fun x _ ↦ by
        obtain ⟨m, hm⟩ := hits_eq_natCast hb J x
        rw [hm]
        exact (over_bounds m).2.1
    simp only [e, mean_sub, mean_mul_left, m2, m3] at h
    linarith
  have h4 : ∑ j ∈ J, mean w (fun x ↦ over (hits b (J.erase j) x)) ≤
      (#J - 1) * mean w (fun x ↦ over (hits b J x)) - M / 2 + (s * M - 2 * R) / 3 := by
    rw [← mean_sum]
    have h := mean_mono w0 (f := fun x ↦ ∑ j ∈ J, over (hits b (J.erase j) x))
      (g := fun x ↦ (#J - 1) * over (hits b J x) - 1 / 2 * (hits b J x * (hits b J x - 1)) +
        1 / 3 * (hits b J x * (hits b J x - 1) * (hits b J x - 2))) fun x _ ↦ by
        rw [sum_over_erase hb]
        obtain ⟨m, hm⟩ := hits_eq_natCast hb J x
        rw [hm]
        linarith [(over_bounds m).2.2]
    simp only [mean_add, mean_sub, mean_mul_left, m2, m3] at h
    linarith
  have h5 : ∑ j ∈ J, p j * ((∑ k ∈ J.erase j, p k) * (5 / 2 - 2 * ∑ k ∈ J.erase j, p k)) =
      5 / 2 * M - 2 * (s * M - R) := by
    have h (j : I) (hj : j ∈ J) :
        p j * ((∑ k ∈ J.erase j, p k) * (5 / 2 - 2 * ∑ k ∈ J.erase j, p k)) =
          5 / 2 * (p j * ∑ k ∈ J.erase j, p k) - 2 * (s * (p j * ∑ k ∈ J.erase j, p k) -
            p j ^ 2 * ∑ k ∈ J.erase j, p k) := by
      have h : s = p j + ∑ k ∈ J.erase j, p k := (add_sum_erase J p hj).symm
      rw [h]
      ring
    rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum]
  have e (x : I → V) : over (hits b J x) * (2 * #J - 3 * hits b J x -
      ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k)) =
        2 * #J * over (hits b J x) - 3 * (over (hits b J x) * hits b J x) - over (hits b J x) *
          ∑ j ∈ J, ∑ k ∈ J.erase j, (2 - b j (x j)) * conf G (x j) (x k) := by ring
  simp only [e, mean_sub, mean_mul_left, h2]
  rw [sum_add_distrib, h5] at h1
  have N5 : (5 : ℝ) ≤ #J := by exact_mod_cast hJ
  have s0 : 0 ≤ s := sum_nonneg fun j _ ↦ p0 j
  have M0 : 0 ≤ M := sum_nonneg fun j _ ↦ mul_nonneg (p0 j) (sum_nonneg fun k _ ↦ p0 k)
  have R0 : 0 ≤ R := sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun k _ ↦ p0 k)
  have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (#J : ℝ) + 1)
  have h7 := mul_nonneg M0 (mul_nonneg (by linarith : 0 ≤ 1 - 2 * s) (sub_nonneg.mpr N5))
  have h8 := mul_nonneg M0 (mul_nonneg s0 (by linarith : 0 ≤ 5 * (#J : ℝ) - 21))
  have h9 := mul_nonneg R0 (by linarith : 0 ≤ (#J : ℝ) - 3)
  linarith

end ClearRows.Pairs
