module

public import ThreeRows.Basic
public import ThreeRows.Classes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When three rows attain the bound

If the probability of no conflict is exactly `2 / 9`, then every label of positive weight is in
conflict with mass `1 / 3` in each of the two other rows, and conflict is transitive between labels
of positive weight. So the labels form three classes of mass `1 / 3` in every row.

* `eq_two_ninths_iff`, `count_eq_iff`: the bound is attained exactly for such classes.
-/

public section

namespace ThreeRows

open Finset

theorem eq_third {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (h : f + g ≤ 1) (h0 : loss f g = 0) :
    f = 1 / 3 ∧ g = 1 / 3 := by
  have ha : 0 ≤ 1 - f - g := by linarith
  have h6 : 0 ≤ f * (f - 1 / 3) ^ 2 := by positivity
  have h7 : 0 ≤ g * (g - 1 / 3) ^ 2 := by positivity
  unfold loss at h0
  rcases le_total (1 / 2) (f + g) with h2 | h2
  · have key : (1 - f - g) * (f + g - 2 / 3) ^ 2 + f * (f - 1 / 3) ^ 2 + g * (g - 1 / 3) ^ 2
        = (f - g) ^ 2 * (f + g) ^ 2 / 4 + (1 - f - g) * f * (1 - f - g - f) ^ 2
          + (1 - f - g) * g * (1 - f - g - g) ^ 2
          + 3 / 2 * (f + g - 2 / 3) ^ 2 * (3 / 2 * (f + g - 2 / 3) ^ 2 + (f - g) ^ 2) := by ring
    have h3 : (1 / 2 : ℝ) ^ 2 ≤ (f + g) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (f - g))
    have h5 : 0 ≤ (1 - f - g) * f * (1 - f - g - f) ^ 2 := by positivity
    have h8 : 0 ≤ (1 - f - g) * g * (1 - f - g - g) ^ 2 := by positivity
    have h9 : 0 ≤ (f + g - 2 / 3) ^ 2 * (f - g) ^ 2 := by positivity
    have d0 : (f - g) ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      rw [key] at h0
      nlinarith [sq_nonneg ((f + g - 2 / 3) ^ 2)]
    have d1 : f = g := by linarith [(pow_eq_zero_iff two_ne_zero).mp d0]
    subst d1
    have e : (f - 1 / 3) ^ 2 * (4 - 6 * f) = 0 := by linarith
    have e1 : f - 1 / 3 = 0 := by
      rcases mul_eq_zero.mp e with e | e
      · exact (pow_eq_zero_iff two_ne_zero).mp e
      · linarith
    constructor <;> linarith
  · exfalso
    have h3 : (1 / 6 : ℝ) ^ 2 ≤ (2 / 3 - (f + g)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h4 : (1 / 2 : ℝ) * (1 / 6) ^ 2 ≤ (1 - f - g) * (2 / 3 - (f + g)) ^ 2 :=
      mul_le_mul (by linarith) h3 (by positivity) ha
    have h5 : (f + g) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h8 : (f + g - 2 / 3) ^ 2 = (2 / 3 - (f + g)) ^ 2 := by ring
    rw [h8] at h0
    nlinarith [mul_nonneg hf hg]

section Weights

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  {α : A → ℝ} {β : B → ℝ} {γ : C → ℝ} {p : A → B → ℝ} {s : A → C → ℝ} {q : B → C → ℝ}

theorem mean_eq (hα : ∀ a, 0 ≤ α a) (h1 : ∑ a, α a = 1) {F : A → ℝ} {k : ℝ}
    (h : ∀ a, 0 < α a → F a = k) : ∑ a, α a * F a = k := by
  calc _ = ∑ a, α a * k := sum_congr rfl fun a _ ↦ by
        rcases (hα a).eq_or_lt with h0 | h0
        · simp [← h0]
        · rw [h a h0]
    _ = k := by rw [← sum_mul, h1, one_mul]

/-- If no two conflicts at a label of `A` occur without the third, then conflict is transitive
there. -/
theorem closes (hα : ∀ a, 0 ≤ α a) (hβ : ∀ b, 0 ≤ β b) (hγ : ∀ c, 0 ≤ γ c)
    (hp : ∀ a b, p a b = 0 ∨ p a b = 1) (hs : ∀ a c, s a c = 0 ∨ s a c = 1)
    (hq : ∀ b c, q b c = 0 ∨ q b c = 1)
    (h : ∑ a, α a * (deg β p a * deg γ s a) = tri α β γ p s q) {a : A} {b : B} {c : C}
    (ha : 0 < α a) (hb : 0 < β b) (hc : 0 < γ c) (h1 : p a b = 1) (h2 : s a c = 1) :
    q b c = 1 := by
  have e : ∑ a, α a * (deg β p a * deg γ s a)
      = ∑ a, ∑ b, ∑ c, α a * β b * γ c * (p a b * s a c) := by
    simp only [deg]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  have z : ∑ a, ∑ b, ∑ c, α a * β b * γ c * (p a b * s a c * (1 - q b c)) = 0 := by
    rw [e, ← sub_eq_zero, tri] at h
    rw [← h]
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring
  have pos : ∀ a b c, 0 ≤ α a * β b * γ c * (p a b * s a c * (1 - q b c)) := fun a b c ↦ by
    refine mul_nonneg (mul_nonneg (mul_nonneg (hα a) (hβ b)) (hγ c)) ?_
    rcases hp a b with h | h <;> rcases hs a c with h' | h' <;> rcases hq b c with h'' | h'' <;>
      simp [h, h', h'']
  have z1 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦
    pos a b c).mp z a (mem_univ a)
  have z2 := (sum_eq_zero_iff_of_nonneg fun b _ ↦ sum_nonneg fun c _ ↦
    pos a b c).mp z1 b (mem_univ b)
  have z3 := (sum_eq_zero_iff_of_nonneg fun c _ ↦ pos a b c).mp z2 c (mem_univ c)
  rw [h1, h2, one_mul, one_mul] at z3
  have := (mul_eq_zero.mp z3).resolve_left (by positivity)
  linarith

end Weights

variable {L : Fin 3 → Type*} {G : SimpleGraph (Σ i, L i)} [∀ i, Fintype (L i)]
  {w : (Σ i, L i) → ℝ}

theorem third_of_sum_eq_zero (nonneg : ∀ v, 0 ≤ w v) {i j k : Fin 3}
    (h : ∀ a, deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a
      + deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a ≤ 1)
    (h0 : ∑ a, w ⟨i, a⟩ * loss (deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a)
      (deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a) = 0) (a : L i) (ha : 0 < w ⟨i, a⟩) :
    deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a = 1 / 3 ∧
      deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a = 1 / 3 := by
  have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ mean_loss_nonneg nonneg h a).mp h0 a (mem_univ a)
  exact eq_third (deg_nonneg (fun _ ↦ nonneg _) (conflict_eq i j) a)
    (deg_nonneg (fun _ ↦ nonneg _) (conflict_eq i k) a) (h a)
    ((mul_eq_zero.mp this).resolve_left ha.ne')

open scoped Classical in
/-- **Equality.** -/
theorem of_eq_two_ninths (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1)
    (eq : ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 9) :
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 3) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  obtain ⟨hA, hB, hC, h⟩ := graph_loss_le nonneg total union
  rw [eq] at h
  have n0 := sum_nonneg fun a (_ : a ∈ univ) ↦ mean_loss_nonneg nonneg hA a
  have n1 := sum_nonneg fun a (_ : a ∈ univ) ↦ mean_loss_nonneg nonneg hB a
  have n2 := sum_nonneg fun a (_ : a ∈ univ) ↦ mean_loss_nonneg nonneg hC a
  have d0 := third_of_sum_eq_zero nonneg hA (by linarith)
  have d1 := third_of_sum_eq_zero nonneg hB (by linarith)
  have d2 := third_of_sum_eq_zero nonneg hC (by linarith)
  constructor
  · intro i j hij a ha
    have e : ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩
        = deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a := by
      rw [sum_filter]
      exact sum_congr rfl fun b _ ↦ by simp [conflict]
    rw [e]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact (d0 a ha).1
      | exact (d0 a ha).2
      | exact (d1 a ha).1
      | exact (d1 a ha).2
      | exact (d2 a ha).1
      | exact (d2 a ha).2
  have ps := (sum_independent (G := G) (w := w)).trans
    (sum_no_conflict (total 0) (total 1) (total 2))
  rw [eq] at ps
  simp only [flip_conflict] at ps
  have t0 := mean_eq (α := fun l ↦ w ⟨0, l⟩) (fun _ ↦ nonneg _) (total 0)
    (k := 1 / 3 * (1 / 3)) fun a ha ↦
    congrArg₂ (· * ·) (d0 a ha).1 (d0 a ha).2
  have t1 := mean_eq (α := fun l ↦ w ⟨1, l⟩) (fun _ ↦ nonneg _) (total 1)
    (k := 1 / 3 * (1 / 3)) fun a ha ↦
    congrArg₂ (· * ·) (d1 a ha).1 (d1 a ha).2
  have t2 := mean_eq (α := fun l ↦ w ⟨2, l⟩) (fun _ ↦ nonneg _) (total 2)
    (k := 1 / 3 * (1 / 3)) fun a ha ↦
    congrArg₂ (· * ·) (d2 a ha).1 (d2 a ha).2
  have m0 := mean_eq (α := fun l ↦ w ⟨0, l⟩) (fun _ ↦ nonneg _) (total 0) fun a ha ↦ (d0 a ha).1
  have m1 := mean_eq (α := fun l ↦ w ⟨0, l⟩) (fun _ ↦ nonneg _) (total 0) fun a ha ↦ (d0 a ha).2
  have m2 := mean_eq (α := fun l ↦ w ⟨1, l⟩) (fun _ ↦ nonneg _) (total 1) fun a ha ↦ (d1 a ha).2
  have T : tri (fun a ↦ w ⟨0, a⟩) (fun b ↦ w ⟨1, b⟩) (fun c ↦ w ⟨2, c⟩) (conflict G 0 1)
      (conflict G 0 2) (conflict G 1 2) = 1 / 9 := by linarith
  have T1 := T
  have T2 := T
  rw [← tri_swap, flip_conflict] at T1
  rw [← tri_rotate, flip_conflict, flip_conflict] at T2
  intro x hx
  have c0 := closes (α := fun l ↦ w ⟨0, l⟩) (β := fun l ↦ w ⟨1, l⟩) (γ := fun l ↦ w ⟨2, l⟩)
    (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (conflict_eq 0 1)
    (conflict_eq 0 2) (conflict_eq 1 2) (by linarith) (hx 0) (hx 1) (hx 2)
  have c1 := closes (α := fun l ↦ w ⟨1, l⟩) (β := fun l ↦ w ⟨0, l⟩) (γ := fun l ↦ w ⟨2, l⟩)
    (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (conflict_eq 1 0)
    (conflict_eq 1 2) (conflict_eq 0 2) (by linarith) (hx 1) (hx 0) (hx 2)
  have c2 := closes (α := fun l ↦ w ⟨2, l⟩) (β := fun l ↦ w ⟨0, l⟩) (γ := fun l ↦ w ⟨1, l⟩)
    (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (conflict_eq 2 0)
    (conflict_eq 2 1) (conflict_eq 0 1) (by linarith) (hx 2) (hx 0) (hx 1)
  simp only [conflict_eq_one] at c0 c1 c2
  intro i j k hij hik hjk h1 h2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | exact c0 h1 h2
    | exact (c0 h2 h1).symm
    | exact c1 h1 h2
    | exact (c1 h2 h1).symm
    | exact c2 h1 h2
    | exact (c2 h2 h1).symm

open scoped Classical in
/-- **The bound is attained exactly for three equal classes.** -/
theorem eq_two_ninths_iff (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    {H : SimpleGraph (Σ i, L i)} (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 9 ↔
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 3) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  refine ⟨of_eq_two_ninths nonneg total union, fun h ↦ ?_⟩
  rw [sum_eq_prod_of_classes nonneg total h.1 h.2]
  norm_num [prod_range_succ]

omit [∀ i, Fintype (L i)] in
/-- **The case of equality for counts.** -/
theorem count_eq_iff [∀ i, Finite (L i)] {r : ℕ} (hr : 0 < r) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    9 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 2 * r ^ 3 ↔
    (∀ i j, i ≠ j → ∀ a, 3 * {b | H.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
    ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  classical
  have (i : Fin 3) : Fintype (L i) := Fintype.ofFinite _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'' : (0 : ℝ) < 1 / r := by positivity
  have main := eq_two_ninths_iff (w := fun _ : Σ i, L i ↦ (1 / r : ℝ)) (fun _ ↦ hr''.le)
    (fun i ↦ by
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul]
      field_simp) (H := H) fun u v huv h ↦ by
      have := union u v huv h
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hr']
      exact_mod_cast this
  have hm := mass_uniform_iff (L := L) hr (n := 3) (by norm_num) H
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hm
  rw [sum_uniform, hm, div_eq_div_iff (by positivity) (by norm_num)] at main
  simp only [hr'', forall_const] at main
  rw [← main]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    linarith
  · have : (9 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard : ℝ) =
        2 * r ^ 3 := by linarith
    exact_mod_cast this

end ThreeRows
