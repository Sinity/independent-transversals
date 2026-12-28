import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sets without neighbours on a path and on a cycle

`path m` holds the subsets of `0, …, m - 1` without two consecutive numbers. In `cycle m` the
numbers `0` and `m - 1` are neighbours as well.
-/

open Finset

namespace Ring

def path (m : ℕ) : Finset (Finset ℕ) := (range m).powerset.filter fun s ↦ ∀ i ∈ s, i + 1 ∉ s

def cycle (m : ℕ) : Finset (Finset ℕ) := (path m).filter fun s ↦ ¬(0 ∈ s ∧ m - 1 ∈ s)

lemma mem_path {m : ℕ} {s : Finset ℕ} : s ∈ path m ↔ (∀ i ∈ s, i < m) ∧ ∀ i ∈ s, i + 1 ∉ s := by
  simp [path, subset_iff]

lemma mem_cycle {m : ℕ} {s : Finset ℕ} :
    s ∈ cycle m ↔ s ∈ path m ∧ ¬(0 ∈ s ∧ m - 1 ∈ s) := by simp [cycle]

variable {M : Type*} [AddCommMonoid M]

lemma path_step (m : ℕ) (f : Finset ℕ → M) :
    ∑ s ∈ path (m + 2), f s = ∑ s ∈ path (m + 1), f s + ∑ s ∈ path m, f (insert (m + 1) s) := by
  rw [← sum_filter_not_add_sum_filter _ (fun s ↦ m + 1 ∈ s)]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp only [mem_filter, mem_path]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun i hi ↦ ?_, h2⟩
      have := h1 i hi
      have : i ≠ m + 1 := fun h ↦ h3 (h ▸ hi)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i hi ↦ (h1 i hi).trans (by omega), h2⟩, fun h ↦ absurd (h1 _ h) (by omega)⟩
  · refine sum_bij' (fun s _ ↦ s.erase (m + 1)) (fun s _ ↦ insert (m + 1) s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_path] at hs
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      rw [mem_path]
      refine ⟨fun i hi ↦ ?_, fun i hi h ↦ h2 i (mem_of_mem_erase hi) (mem_of_mem_erase h)⟩
      have h4 := h1 i (mem_of_mem_erase hi)
      have h5 := ne_of_mem_erase hi
      have h6 : i ≠ m := fun h ↦ h2 i (mem_of_mem_erase hi) (h ▸ h3)
      omega
    · intro s hs
      rw [mem_path] at hs
      simp only [mem_filter, mem_path, mem_insert]
      refine ⟨⟨?_, ?_⟩, .inl trivial⟩
      · rintro i (rfl | hi)
        · omega
        · exact (hs.1 i hi).trans (by omega)
      · rintro i (rfl | hi) (h | h)
        · omega
        · exact absurd (hs.1 _ h) (by omega)
        · exact absurd (hs.1 _ hi) (by omega)
        · exact hs.2 i hi h
    · intro s hs
      exact insert_erase (mem_filter.mp hs).2
    · intro s hs
      exact erase_insert fun h ↦ absurd ((mem_path.mp hs).1 _ h) (by omega)
    · intro s hs
      rw [insert_erase (mem_filter.mp hs).2]

lemma cycle_step (m : ℕ) (f : Finset ℕ → M) :
    ∑ s ∈ cycle (m + 3), f s =
      ∑ s ∈ path (m + 2), f s + ∑ s ∈ path m, f (insert (m + 2) (s.image (· + 1))) := by
  rw [← sum_filter_not_add_sum_filter _ (fun s ↦ m + 2 ∈ s)]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp only [mem_filter, mem_cycle, mem_path, show m + 3 - 1 = m + 2 by omega]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3⟩
      refine ⟨fun i hi ↦ ?_, h2⟩
      have := h1 i hi
      have : i ≠ m + 2 := fun h ↦ h3 (h ▸ hi)
      omega
    · rintro ⟨h1, h2⟩
      have h3 : m + 2 ∉ s := fun h ↦ absurd (h1 _ h) (by omega)
      exact ⟨⟨⟨fun i hi ↦ (h1 i hi).trans (by omega), h2⟩, fun h ↦ h3 h.2⟩, h3⟩
  · symm
    refine sum_bij (fun s _ ↦ insert (m + 2) (s.image (· + 1))) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro s hs
      rw [mem_path] at hs
      simp only [mem_filter, mem_cycle, mem_path, mem_insert, mem_image]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, .inl trivial⟩
      · rintro i (rfl | ⟨j, hj, rfl⟩)
        · omega
        · have := hs.1 j hj
          omega
      · rintro i (rfl | ⟨j, hj, rfl⟩) (h | ⟨k, hk, h⟩)
        · omega
        · have := hs.1 k hk
          omega
        · have := hs.1 j hj
          omega
        · exact hs.2 j hj (by rwa [show j + 1 = k by omega])
      · rintro ⟨h | ⟨k, -, h⟩, -⟩ <;> omega
    · intro s hs s' hs' h
      rw [mem_path] at hs hs'
      ext i
      have h' := Finset.ext_iff.mp h (i + 1)
      simp only [mem_insert, mem_image, Nat.add_right_cancel_iff, exists_eq_right] at h'
      constructor <;> intro hi
      · have := hs.1 i hi
        exact (h'.mp (.inr hi)).resolve_left (by omega)
      · have := hs'.1 i hi
        exact (h'.mpr (.inr hi)).resolve_left (by omega)
    · intro s hs
      simp only [mem_filter, mem_cycle, mem_path, show m + 3 - 1 = m + 2 by omega] at hs
      obtain ⟨⟨⟨h1, h2⟩, h0⟩, h3⟩ := hs
      have h0 : 0 ∉ s := fun h ↦ h0 ⟨h, h3⟩
      refine ⟨(range m).filter (· + 1 ∈ s), ?_, ?_⟩
      · simp only [mem_path, mem_filter, mem_range]
        exact ⟨fun i h ↦ h.1, fun i h h' ↦ h2 _ h.2 h'.2⟩
      · ext i
        simp only [mem_insert, mem_image, mem_filter, mem_range]
        constructor
        · rintro (rfl | ⟨j, ⟨-, h⟩, rfl⟩) <;> assumption
        · intro h
          by_cases hi : i = m + 2
          · exact .inl hi
          · have h4 := h1 i h
            have h5 : i ≠ 0 := fun e ↦ h0 (e ▸ h)
            have h6 : i ≠ m + 1 := fun e ↦ h2 i h (e ▸ h3)
            exact .inr ⟨i - 1, ⟨by omega, by rwa [show i - 1 + 1 = i by omega]⟩, by omega⟩

/-- Removing two neighbouring places from a cycle leaves a path. -/
lemma cycle_empty (m : ℕ) (f : Finset ℕ → M) :
    ∑ s ∈ (cycle (m + 2)).filter (fun s ↦ 0 ∉ s ∧ 1 ∉ s), f s =
      ∑ s ∈ path m, f (s.image (· + 2)) := by
  symm
  refine sum_bij (fun s _ ↦ s.image (· + 2)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro s hs
    rw [mem_path] at hs
    simp only [mem_filter, mem_cycle, mem_path, mem_image]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨j, hj, rfl⟩
      have := hs.1 j hj
      omega
    · rintro _ ⟨j, hj, rfl⟩ ⟨k, hk, h⟩
      exact hs.2 j hj (by rwa [show j + 1 = k by omega])
    · rintro ⟨⟨k, -, h⟩, -⟩
      omega
    · rintro ⟨k, -, h⟩
      omega
    · rintro ⟨k, -, h⟩
      omega
  · exact fun s _ s' _ h ↦ image_injective (add_left_injective 2) h
  · intro s hs
    simp only [mem_filter, mem_cycle, mem_path] at hs
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := hs
    refine ⟨(range m).filter (· + 2 ∈ s), ?_, ?_⟩
    · simp only [mem_path, mem_filter, mem_range]
      exact ⟨fun i h ↦ h.1, fun i h h' ↦ h2 _ h.2 h'.2⟩
    · ext i
      simp only [mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨j, ⟨-, h⟩, rfl⟩
        assumption
      · intro h
        have h5 := h1 i h
        have h6 : i ≠ 0 := fun e ↦ h3 (e ▸ h)
        have h7 : i ≠ 1 := fun e ↦ h4 (e ▸ h)
        exact ⟨i - 2, ⟨by omega, by rwa [show i - 2 + 2 = i by omega]⟩, by omega⟩

lemma path_zero (f : Finset ℕ → M) : ∑ s ∈ path 0, f s = f ∅ := by
  rw [show path 0 = {∅} by decide, sum_singleton]

lemma path_one (f : Finset ℕ → M) : ∑ s ∈ path 1, f s = f ∅ + f {0} := by
  rw [show path 1 = {∅, {0}} by decide, sum_pair (by decide)]

lemma top_notMem {m : ℕ} {s : Finset ℕ} (hs : s ∈ path m) : m + 1 ∉ s :=
  fun h ↦ absurd ((mem_path.mp hs).1 _ h) (by omega)

lemma top_notMem' {m : ℕ} {s : Finset ℕ} (hs : s ∈ path m) : m + 2 ∉ s.image (· + 1) := by
  simp only [mem_image, not_exists, not_and]
  intro i hi
  have := (mem_path.mp hs).1 _ hi
  omega

/-- The sizes. -/
lemma card_path (m k : ℕ) : #((path m).filter (#· = k)) = (m + 1 - k).choose k := by
  simp only [card_filter]
  induction m using Nat.twoStepInduction generalizing k with
  | zero => rw [path_zero]; rcases k with _ | _ | k <;> simp
  | one => rw [path_one]; rcases k with _ | _ | k <;> simp
  | more m h1 h2 =>
    rw [path_step, h2]
    rw [sum_congr rfl fun s hs ↦ by rw [card_insert_of_notMem (top_notMem hs)]]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_right_cancel_iff]
      rw [h1]
      by_cases hk : k ≤ m + 1
      · rw [show m + 2 + 1 - (k + 1) = (m + 1 - k) + 1 by omega,
          show m + 1 + 1 - (k + 1) = m + 1 - k by omega, Nat.choose_succ_succ, add_comm]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
          Nat.choose_eq_zero_of_lt (by omega)]

/-- Sets of `k + 1` numbers without neighbours on a cycle. -/
lemma card_cycle (m k : ℕ) : #((cycle (m + 3)).filter (#· = k + 1)) =
    (m + 2 - k).choose (k + 1) + (m + 1 - k).choose k := by
  have h1 := card_path (m + 2) (k + 1)
  have h2 := card_path m k
  simp only [card_filter] at *
  rw [cycle_step, h1, ← h2, show m + 2 + 1 - (k + 1) = m + 2 - k by omega]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [card_insert_of_notMem (top_notMem' hs), card_image_of_injective _ (add_left_injective 1)]
  simp

lemma card_cycle_zero (m : ℕ) : #((cycle (m + 3)).filter (#· = 0)) = 1 := by
  have h1 := card_path (m + 2) 0
  simp only [card_filter] at *
  rw [cycle_step, h1, sum_eq_zero fun s _ ↦ by simp, Nat.choose_zero_right, add_zero]

/-- The weight of a path or a cycle. -/
lemma pow_path (t : ℝ) (m : ℕ) :
    ∑ s ∈ path (m + 2), t ^ #s = ∑ s ∈ path (m + 1), t ^ #s + t * ∑ s ∈ path m, t ^ #s := by
  rw [path_step, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [card_insert_of_notMem (top_notMem hs), pow_succ, mul_comm]

lemma pow_cycle (t : ℝ) (m : ℕ) :
    ∑ s ∈ cycle (m + 3), t ^ #s = ∑ s ∈ path (m + 2), t ^ #s + t * ∑ s ∈ path m, t ^ #s := by
  rw [cycle_step, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [card_insert_of_notMem (top_notMem' hs), card_image_of_injective _ (add_left_injective 1),
    pow_succ, mul_comm]

variable {a b t : ℝ}

/-- The weighted count for a path. -/
lemma weight_path (ha : a ^ 2 = a + t) (hb : b ^ 2 = b + t) (hab : a + b = 1) (m : ℕ) :
    (a - b) * ∑ s ∈ path m, t ^ #s = a ^ (m + 2) - b ^ (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [path_zero, card_empty]; linear_combination hb - ha
  | one =>
    obtain rfl : b = 1 - a := by linarith
    obtain rfl : t = a ^ 2 - a := by linarith
    rw [path_one, card_empty, card_singleton]
    ring
  | more m h1 h2 =>
    rw [pow_path]
    linear_combination h2 + t * h1 - a ^ (m + 2) * ha + b ^ (m + 2) * hb

/-- The weighted count for a cycle. -/
lemma weight_cycle (ha : a ^ 2 = a + t) (hb : b ^ 2 = b + t) (hab : a + b = 1) (m : ℕ) :
    ∑ s ∈ cycle (m + 3), t ^ #s = a ^ (m + 3) + b ^ (m + 3) := by
  rw [pow_cycle]
  induction m using Nat.twoStepInduction with
  | zero =>
    obtain rfl : b = 1 - a := by linarith
    obtain rfl : t = a ^ 2 - a := by linarith
    rw [pow_path, path_zero, path_one, card_empty, card_singleton]
    ring
  | one =>
    obtain rfl : b = 1 - a := by linarith
    obtain rfl : t = a ^ 2 - a := by linarith
    rw [pow_path, pow_path, path_zero, path_one, card_empty, card_singleton]
    ring
  | more m h1 h2 =>
    rw [pow_path (m := m + 2)]
    linear_combination h2 + t * h1 + t * pow_path t m - a ^ (m + 3) * ha - b ^ (m + 3) * hb

end Ring
