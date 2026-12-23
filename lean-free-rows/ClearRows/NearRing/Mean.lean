module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Products around a ring of rows

The rows are the elements of `ZMod n`. A choice `x` takes one label from each row, with the weight
`∏ i, q i (x i)`. For functions `F i` of the labels of the rows `i` and `i + 1`, `arc q F i m u v`
is the sum of the product over the places from `i` to `i + m`, over all labels of the `m` rows
inside, with the labels `u` and `v` at the ends.

* `mean_ring`: the mean of a product around the ring, with a function of two labels.
-/

@[expose] public section

namespace ClearRows.NearRing

open Finset Function

variable {I V R : Type*} [Fintype I] [DecidableEq I] [Fintype V] [CommRing R]

/-- The mean of a function of the choice. -/
def mean (q : I → V → R) (f : (I → V) → R) : R := ∑ x : I → V, (∏ i, q i (x i)) * f x

variable {q : I → V → R}

lemma mean_one (h : ∀ i, ∑ u, q i u = 1) : mean q (fun _ ↦ 1) = 1 := by
  simp only [mean, mul_one]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [h]

lemma mean_mul_left (a : R) (f : (I → V) → R) : mean q (fun x ↦ a * f x) = a * mean q f := by
  simp only [mean, mul_sum, mul_left_comm]

lemma mean_sub (f g : (I → V) → R) : mean q (fun x ↦ f x - g x) = mean q f - mean q g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → (I → V) → R) :
    mean q (fun x ↦ ∑ k ∈ s, f k x) = ∑ k ∈ s, mean q (f k) := by
  simp only [mean, mul_sum]
  exact sum_comm

/-- The label of row `i` may be drawn again. -/
lemma mean_update (h : ∀ i, ∑ u, q i u = 1) (i : I) (f : (I → V) → R) :
    mean q f = mean q fun x ↦ ∑ u, q i u * f (update x i u) := by
  have swap (x : I → V) (u : V) :
      (∏ j, q j (update x i u j)) * q i (x i) = (∏ j, q j (x j)) * q i u := by
    have h : ∏ j ∈ univ.erase i, q j (update x i u j) = ∏ j ∈ univ.erase i, q j (x j) :=
      prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), h, update_self]
    ring
  have h1 : mean q f = ∑ p : (I → V) × V, (∏ j, q j (p.1 j)) * q i p.2 * f p.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, h, mul_one]
  have h2 : (mean q fun x ↦ ∑ u, q i u * f (update x i u)) =
      ∑ p : (I → V) × V, (∏ j, q j (p.1 j)) * q i p.2 * f (update p.1 i p.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring
  have inv : Involutive fun p : (I → V) × V ↦ (update p.1 i p.2, p.1 i) := fun p ↦ by simp
  rw [h1, h2, ← Equiv.sum_comp (inv.toPerm _)]
  exact sum_congr rfl fun p _ ↦ by simp [swap]

/-- The mean of a function of two labels. -/
lemma mean_pair (h : ∀ i, ∑ u, q i u = 1) {i j : I} (hij : i ≠ j) (f : V → V → R) :
    mean q (fun x ↦ f (x i) (x j)) = ∑ u, ∑ v, q i u * q j v * f u v := by
  rw [mean_update h i, mean_update h j]
  simp only [update_self, update_of_ne hij.symm]
  have e := mean_mul_left (q := q) (∑ v, q j v * ∑ u, q i u * f u v) fun _ ↦ 1
  simp only [mul_one, mean_one h] at e
  rw [e]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring

variable {n : ℕ}

lemma cast_ne {a b : ℕ} (h : a < b) (h' : b < a + n) : (a : ZMod n) ≠ b := fun e ↦ by
  have h1 := (Nat.modEq_iff_dvd' h.le).mp ((ZMod.natCast_eq_natCast_iff a b n).mp e)
  have := Nat.le_of_dvd (by omega) h1
  omega

/-- The sum over the rows between two rows. -/
def arc (q : ZMod n → V → R) (F : ZMod n → V → V → R) (i : ZMod n) : ℕ → V → V → R
  | 0, u, v => F i u v
  | m + 1, u, v => ∑ l, arc q F i m u l *
      (q (i + (m + 1 : ℕ)) l * F (i + (m + 1 : ℕ)) l v)

variable [NeZero n] {q : ZMod n → V → R} {F : ZMod n → V → V → R}

/-- The rows between two rows are summed out. -/
lemma mean_arc (h : ∀ i, ∑ u, q i u = 1) (i : ZMod n) {m : ℕ} (hm : m + 1 ≤ n)
    (Q : (ZMod n → V) → R)
    (hQ : ∀ x u, ∀ k : ℕ, 1 ≤ k → k ≤ m → Q (update x (i + k) u) = Q x) :
    mean q (fun x ↦ Q x * ∏ k ∈ range (m + 1), F (i + k) (x (i + k)) (x (i + (k + 1 : ℕ)))) =
      mean q fun x ↦ Q x * arc q F i m (x i) (x (i + (m + 1 : ℕ))) := by
  induction m generalizing Q with
  | zero => simp [arc]
  | succ m ih =>
    have ne {a b : ℕ} (h : a < b) (h' : b < a + n) : i + (a : ZMod n) ≠ i + b := fun e ↦
      cast_ne h h' (add_left_cancel e)
    have h0 : i ≠ i + ((m + 1 : ℕ) : ZMod n) := by
      simpa using ne (a := 0) (b := m + 1) (by omega) (by omega)
    have h1 := ih (by omega) (fun x ↦ Q x * F (i + (m + 1 : ℕ)) (x (i + (m + 1 : ℕ)))
      (x (i + (m + 1 + 1 : ℕ)))) fun x u k hk hk' ↦ by
        rw [hQ x u k hk (by omega), update_of_ne (ne (by omega) (by omega)).symm,
          update_of_ne (ne (by omega) (by omega)).symm]
    simp only [prod_range_succ _ (m + 1), mul_comm (∏ k ∈ range (m + 1), _), ← mul_assoc]
    rw [h1, mean_update h (i + (m + 1 : ℕ))]
    refine sum_congr rfl fun x _ ↦ congrArg _ ?_
    simp only [hQ x _ (m + 1) (by omega) le_rfl, update_self, update_of_ne h0,
      update_of_ne (ne (a := m + 1) (b := m + 1 + 1) (by omega) (by omega)).symm]
    rw [arc, mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring

/-- The places of the ring in two arcs. -/
lemma prod_ring (G : ZMod n → R) (i : ZMod n) {a b : ℕ} (hn : a + 1 + (b + 1) = n) :
    ∏ j, G j = (∏ k ∈ range (a + 1), G (i + k)) *
      ∏ k ∈ range (b + 1), G (i + (a + 1 : ℕ) + k) := by
  have h : ∏ j, G j = ∏ k ∈ range n, G (i + k) := by
    symm
    refine prod_bij (fun k _ ↦ i + (k : ZMod n)) (fun _ _ ↦ mem_univ _) (fun k hk l hl e ↦ ?_)
      (fun j _ ↦ ⟨(j - i).val, mem_range.mpr (ZMod.val_lt _), by simp⟩) fun _ _ ↦ rfl
    rw [mem_range] at hk hl
    rcases lt_trichotomy k l with h | h | h
    exacts [absurd (add_left_cancel e) (cast_ne h (by omega)), h,
      absurd (add_left_cancel e).symm (cast_ne h (by omega))]
  rw [h, congrArg (fun N ↦ ∏ k ∈ range N, G (i + (k : ZMod n))) hn.symm, prod_range_add]
  refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
  rw [Nat.cast_add, add_assoc]

/-- **The mean of a product around the ring.** -/
theorem mean_ring (h : ∀ i, ∑ u, q i u = 1) (i : ZMod n) {a b : ℕ} (hn : a + 1 + (b + 1) = n)
    (g : V → V → R) :
    mean q (fun x ↦ g (x i) (x (i + (a + 1 : ℕ))) * ∏ j, F j (x j) (x (j + 1))) =
      ∑ u, ∑ v, q i u * q (i + (a + 1 : ℕ)) v *
        (g u v * (arc q F i a u v * arc q F (i + (a + 1 : ℕ)) b v u)) := by
  have ne {a b : ℕ} (h : a < b) (h' : b < a + n) : i + (a : ZMod n) ≠ i + b := fun e ↦
    cast_ne h h' (add_left_cancel e)
  have e0 : i + ((a + 1 : ℕ) : ZMod n) + ((b + 1 : ℕ) : ZMod n) = i := by
    rw [add_assoc, ← Nat.cast_add, hn, ZMod.natCast_self, add_zero]
  have succ (j : ZMod n) (k : ℕ) : j + ((k + 1 : ℕ) : ZMod n) = j + k + 1 := by
    rw [Nat.cast_add_one, add_assoc]
  have e1 : (fun x : ZMod n → V ↦ g (x i) (x (i + (a + 1 : ℕ))) * ∏ j, F j (x j) (x (j + 1))) =
      fun x ↦ (g (x i) (x (i + (a + 1 : ℕ))) * ∏ k ∈ range (b + 1), F (i + (a + 1 : ℕ) + k)
        (x (i + (a + 1 : ℕ) + k)) (x (i + (a + 1 : ℕ) + (k + 1 : ℕ)))) *
          ∏ k ∈ range (a + 1), F (i + k) (x (i + k)) (x (i + (k + 1 : ℕ))) := by
    funext x
    rw [prod_ring (fun j ↦ F j (x j) (x (j + 1))) i hn, mul_assoc,
      mul_comm (∏ k ∈ range (b + 1), _)]
    simp only [succ]
  have h0 : i ≠ i + ((a + 1 : ℕ) : ZMod n) := by
    simpa using ne (a := 0) (b := a + 1) (by omega) (by omega)
  rw [e1, mean_arc h i (by omega)]
  · have e2 (x : ZMod n → V) : (g (x i) (x (i + (a + 1 : ℕ))) * ∏ k ∈ range (b + 1),
        F (i + (a + 1 : ℕ) + k) (x (i + (a + 1 : ℕ) + k)) (x (i + (a + 1 : ℕ) + (k + 1 : ℕ)))) *
          arc q F i a (x i) (x (i + (a + 1 : ℕ))) =
        (g (x i) (x (i + (a + 1 : ℕ))) * arc q F i a (x i) (x (i + (a + 1 : ℕ)))) *
          ∏ k ∈ range (b + 1), F (i + (a + 1 : ℕ) + k) (x (i + (a + 1 : ℕ) + k))
            (x (i + (a + 1 : ℕ) + (k + 1 : ℕ))) := by ring
    simp only [e2]
    rw [mean_arc h (i + (a + 1 : ℕ)) (by omega)]
    · simp only [e0]
      rw [mean_pair h h0 fun u v ↦ g u v * arc q F i a u v * arc q F (i + (a + 1 : ℕ)) b v u]
      exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
    · intro x u k hk hk'
      rw [add_assoc, ← Nat.cast_add]
      have h1 : i ≠ i + ((a + 1 + k : ℕ) : ZMod n) := by
        simpa using ne (a := 0) (b := a + 1 + k) (by omega) (by omega)
      rw [update_of_ne h1, update_of_ne (ne (by omega) (by omega))]
  · intro x u k hk hk'
    have h1 : i ≠ i + (k : ZMod n) := by
      simpa using ne (a := 0) (b := k) (by omega) (by omega)
    rw [update_of_ne h1, update_of_ne (ne (by omega) (by omega)).symm]
    refine congrArg _ (prod_congr rfl fun l hl ↦ ?_)
    rw [mem_range] at hl
    rw [add_assoc i, ← Nat.cast_add, add_assoc i, ← Nat.cast_add,
      update_of_ne (ne (by omega) (by omega)).symm, update_of_ne (ne (by omega) (by omega)).symm]

end ClearRows.NearRing
