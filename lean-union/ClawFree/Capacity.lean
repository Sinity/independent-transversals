module

public import ClawFree.Mixed
public import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound of van der Waerden type

Let `a₁, ..., aₙ` be positive vectors, and suppose that `c * ∏ xᵢ ≤ mixed b [X, ..., X]` for all
positive `x`, with `n` copies of `X = ∑ xᵢ aᵢ`. Then `c / n ^ n ≤ mixed b [a₁, ..., aₙ]`.

As in Gurvits's proof for permanents, one vector is separated at a time. Let `X = Y + t a`. The
numbers `mixed b [X, ..., X, Y, ..., Y]` are log-concave in the number of copies of `X`, by
`mixed_mul_le_sq`. So `mixed b [X, ..., X] ≤ b₀ (1 + t b₁ / b₀) ^ (m + 1)` for `m + 1` copies, with
`b₀ = mixed b [Y, ..., Y]` and `b₁ = mixed b [a, Y, ..., Y]`. Now choose `t = b₀ / (m b₁)`.
-/

public section

namespace ClawFree

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι] {b : ι → ℕ → ℝ} {X Y a : ι → ℝ}
  {R : List (ι → ℝ)}

/-- `i` copies of `X`, then `k` copies of `Y`, then `R`. -/
private noncomputable def copies (b : ι → ℕ → ℝ) (X Y : ι → ℝ) (R : List (ι → ℝ)) (i k : ℕ) : ℝ :=
  mixed b (List.replicate i X ++ (List.replicate k Y ++ R))

omit [Nonempty ι] in
private theorem copies_cons (i k : ℕ) :
    copies b X Y R i (k + 1) = mixed b (Y :: (List.replicate i X ++ (List.replicate k Y ++ R))) :=
  mixed_perm List.perm_middle b

omit [DecidableEq ι] [Fintype ι] [Nonempty ι] in
private theorem forall_mem_copies (hX : ∀ r, 0 < X r) (hY : ∀ r, 0 < Y r)
    (hR : ∀ u ∈ R, ∀ r, 0 < u r) (i k : ℕ) :
    ∀ u ∈ List.replicate i X ++ (List.replicate k Y ++ R), ∀ r, 0 < u r := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact List.eq_of_mem_replicate hu ▸ hX
  rcases List.mem_append.mp hu with hu | hu
  · exact List.eq_of_mem_replicate hu ▸ hY
  · exact hR u hu

/-- Log-concavity, compared with the first quotient. -/
private theorem copies_mul_le (hb : Good b) (hX : ∀ r, 0 < X r) (hY : ∀ r, 0 < Y r)
    (hR : ∀ u ∈ R, ∀ r, 0 < u r) (i : ℕ) : ∀ k, copies b X Y R (i + 1) k *
      copies b X Y R 0 (i + k + 1) ≤ copies b X Y R 1 (i + k) * copies b X Y R i (k + 1) := by
  have hpos : ∀ i k, 0 < copies b X Y R i k := fun i k ↦
    mixed_pos (forall_mem_copies hX hY hR i k) hb
  induction i with
  | zero =>
    intro k
    rw [zero_add, zero_add]
  | succ i ih =>
    intro k
    have h1 : copies b X Y R (i + 2) k * copies b X Y R i (k + 2) ≤
        copies b X Y R (i + 1) (k + 1) ^ 2 := by
      have h := mixed_mul_le_sq (forall_mem_copies hX hY hR i k) hb X hY
      have h2 : copies b X Y R i (k + 2) =
          mixed b (Y :: Y :: (List.replicate i X ++ (List.replicate k Y ++ R))) := by
        rw [copies_cons]
        exact mixed_perm (.cons Y List.perm_middle) b
      have h3 : copies b X Y R (i + 1) (k + 1) =
          mixed b (X :: Y :: (List.replicate i X ++ (List.replicate k Y ++ R))) := by
        rw [copies_cons]
        exact mixed_perm (.swap _ _ _) b
      rw [h2, h3]
      exact h
    have h2 := ih (k + 1)
    rw [show i + (k + 1) = i + 1 + k by lia] at h2
    refine le_of_mul_le_mul_right ?_ (hpos i (k + 2))
    nlinarith [mul_le_mul_of_nonneg_right h1 (hpos 0 (i + 1 + k + 1)).le,
      mul_le_mul_of_nonneg_left h2 (hpos (i + 1) (k + 1)).le]

private theorem copies_le (hb : Good b) (hX : ∀ r, 0 < X r) (hY : ∀ r, 0 < Y r)
    (hR : ∀ u ∈ R, ∀ r, 0 < u r) (m : ℕ) : ∀ i k, i + k = m + 1 → copies b X Y R i k ≤
      (copies b X Y R 1 m / copies b X Y R 0 (m + 1)) ^ i * copies b X Y R 0 (m + 1) := by
  have hpos : ∀ i k, 0 < copies b X Y R i k := fun i k ↦
    mixed_pos (forall_mem_copies hX hY hR i k) hb
  intro i
  induction i with
  | zero =>
    intro k hk
    rw [show k = m + 1 by lia, pow_zero, one_mul]
  | succ i ih =>
    intro k hk
    have h1 := copies_mul_le hb hX hY hR i k
    rw [show i + k = m by lia, ← le_div_iff₀ (hpos _ _)] at h1
    refine h1.trans ?_
    rw [mul_div_right_comm, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (k + 1) (by lia)) (div_pos (hpos _ _) (hpos _ _)).le

/-- One vector is separated. -/
private theorem step (hb : Good b) (ha : ∀ r, 0 < a r) (hY : ∀ r, 0 < Y r)
    (hR : ∀ u ∈ R, ∀ r, 0 < u r) {m : ℕ} (hm : 0 < m) {c : ℝ}
    (h : ∀ t, 0 < t → c * t ≤ mixed b (List.replicate (m + 1) (Y + t • a) ++ R)) :
    c * (m ^ m / (m + 1) ^ (m + 1)) ≤ mixed b (List.replicate m Y ++ a :: R) := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = mixed b (List.replicate (m + 1) Y ++ R) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = mixed b (List.replicate m Y ++ a :: R) := ⟨_, rfl⟩
  have h₀ : 0 < b₀ := hb₀ ▸ mixed_pos (forall_mem_copies hY hY hR 0 (m + 1)) hb
  have h₁ : 0 < b₁ := hb₁ ▸
    mixed_pos (forall_mem_copies hY hY (List.forall_mem_cons.mpr ⟨ha, hR⟩) 0 m) hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 < b₀ / (m * b₁) := by positivity
  have h1 := copies_le (X := Y + (b₀ / (m * b₁)) • a) hb
    (fun r ↦ add_pos (hY r) (mul_pos ht (ha r))) hY hR m (m + 1) 0 rfl
  have h2 : copies b (Y + (b₀ / (m * b₁)) • a) Y R 1 m = b₀ * ((m + 1) / m) := by
    have h3 : copies b (Y + (b₀ / (m * b₁)) • a) Y R 1 m = b₀ + b₀ / (m * b₁) * b₁ := by
      rw [hb₁, mixed_perm List.perm_middle b, hb₀]
      exact mixed_add_smul b Y a _ (List.replicate m Y ++ R)
    rw [h3]
    field_simp
  have h3 : copies b (Y + (b₀ / (m * b₁)) • a) Y R 0 (m + 1) = b₀ := hb₀.symm
  rw [h2, h3, mul_div_cancel_left₀ _ h₀.ne'] at h1
  have h4 := (h _ ht).trans h1
  rw [← hb₁, mul_div_assoc', div_le_iff₀ (by positivity)]
  rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    at h4
  refine le_of_mul_le_mul_right ?_ (mul_pos h₀ hm')
  calc c * m ^ m * (b₀ * m) = c * b₀ * m ^ (m + 1) := by ring
    _ ≤ (m + 1) ^ (m + 1) * b₀ * (m * b₁) := h4
    _ = b₁ * (m + 1) ^ (m + 1) * (b₀ * m) := by ring

/-- **The bound of van der Waerden type.** -/
theorem div_pow_le_mixed (hb : Good b) {n : ℕ} : ∀ {a : Fin n → ι → ℝ} {R : List (ι → ℝ)} {c : ℝ},
    (∀ i r, 0 < a i r) → (∀ u ∈ R, ∀ r, 0 < u r) →
    (∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      c * ∏ i, x i ≤ mixed b (List.replicate n (∑ i, x i • a i) ++ R)) →
    c / n ^ n ≤ mixed b (List.ofFn a ++ R) := by
  induction n with
  | zero =>
    intro a R c _ _ h
    simpa using h 0 fun i ↦ i.elim0
  | succ n ih =>
    intro a R c ha hR h
    have hR' : ∀ u ∈ a 0 :: R, ∀ r, 0 < u r := List.forall_mem_cons.mpr ⟨ha 0, hR⟩
    have h1 := ih (a := fun i ↦ a i.succ) (R := a 0 :: R)
      (c := c * (n ^ n / (n + 1) ^ (n + 1))) (fun i ↦ ha i.succ) hR' fun x hx ↦ ?_
    · rw [mixed_perm List.perm_middle b] at h1
      rw [List.ofFn_succ, List.cons_append]
      refine le_trans (le_of_eq ?_) h1
      have h2 : (n : ℝ) ^ n ≠ 0 := by
        rcases n.eq_zero_or_pos with rfl | hn
        · simp
        · positivity
      push_cast
      field_simp
    · have h2 : ∀ t, 0 < t → c * (∏ i, x i) * t ≤
          mixed b (List.replicate (n + 1) (∑ i, x i • a i.succ + t • a 0) ++ R) := by
        intro t ht
        have h3 := h (Fin.cons t x) (Fin.cases ht hx)
        simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h3
        rwa [add_comm (t • a 0), mul_comm t, ← mul_assoc] at h3
      rcases n.eq_zero_or_pos with rfl | hn
      · have h3 := h2 1 one_pos
        simpa using h3
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have h3 := step hb (ha 0) (fun r ↦ ?_) hR hn h2
        · linarith
        · rw [Finset.sum_apply]
          exact sum_pos (fun i _ ↦ mul_pos (hx i) (ha i.succ r)) univ_nonempty

end ClawFree
