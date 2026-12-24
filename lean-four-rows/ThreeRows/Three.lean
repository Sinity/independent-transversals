module

public import ThreeRows.Links

@[expose] public section

/-!
# Three rows

A choice with `k` conflicts satisfies `1 - k + max (k - 1) 0 = 1` if `k = 0`, and `= 0` otherwise.
The sum over all choices, weighted, gives `Z = m_0 m_1 m_2 - ∑ e_jk m_i + X`, which is the identity.
-/

namespace ThreeRows

open Finset
open scoped Classical

universe u

/-- A choice from three rows as a triple. -/
def tripleEquiv (V : Fin 3 → Type u) : (V 0 × V 1 × V 2) ≃ ∀ i, V i where
  toFun t i := match i with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

lemma sum_choices {V : Fin 3 → Type u} [∀ i, Fintype (V i)] (f : (∀ i, V i) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, f (tripleEquiv V (a, b, c)) := by
  rw [← (tripleEquiv V).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

lemma isFree_iff_conflicts {n : ℕ} {V : Fin n → Type u} (G : SimpleGraph (Σ i, V i))
    (x : ∀ i, V i) : IsFree G x ↔ conflicts G x = 0 := by
  simp only [IsFree, conflicts, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies,
    Prod.forall, not_and]
  refine ⟨fun h i j hij => h i j hij.ne, fun h i j hij => ?_⟩
  rcases hij.lt_or_gt with hij | hij
  · exact h i j hij
  · exact fun e => h j i hij e.symm

variable {V : Fin 3 → Type u} [∀ i, Fintype (V i)]
  (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ)

/-- The first two terms of inclusion and exclusion, and what is left. -/
lemma freeWeight_add : freeWeight G μ + ∑ x : ∀ i, V i, (∏ i, μ ⟨i, x i⟩) * conflicts G x =
    ∑ x : ∀ i, V i, ∏ i, μ ⟨i, x i⟩ + excess G μ := by
  rw [freeWeight, excess, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [isFree_iff_conflicts]
  rcases Nat.eq_zero_or_pos (conflicts G x) with h | h
  · simp [h]
  · rw [ite_eq_right h.ne', Nat.cast_sub h]
    push_cast
    ring

lemma sum_weight : ∑ x : ∀ i, V i, ∏ i, μ ⟨i, x i⟩ =
    rowWeight μ 0 * rowWeight μ 1 * rowWeight μ 2 := by
  have h := Finset.prod_univ_sum (fun i => (univ : Finset (V i))) fun i v => μ ⟨i, v⟩
  rw [Fintype.piFinset_univ, Fin.prod_univ_three] at h
  exact h.symm

lemma sum_weight_mul_conflicts : ∑ x : ∀ i, V i, (∏ i, μ ⟨i, x i⟩) * conflicts G x =
    link G μ 0 1 * rowWeight μ 2 + link G μ 0 2 * rowWeight μ 1 + link G μ 1 2 * rowWeight μ 0 := by
  have count (a : V 0) (b : V 1) (c : V 2) :
      (conflicts G (tripleEquiv V (a, b, c)) : ℝ) = (if G.Adj ⟨0, a⟩ ⟨1, b⟩ then 1 else 0)
        + (if G.Adj ⟨0, a⟩ ⟨2, c⟩ then 1 else 0) + if G.Adj ⟨1, b⟩ ⟨2, c⟩ then 1 else 0 := by
    rw [conflicts, card_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, tripleEquiv]
  have h01 : link G μ 0 1 * rowWeight μ 2 = ∑ a, ∑ b, ∑ c,
      μ ⟨0, a⟩ * μ ⟨1, b⟩ * μ ⟨2, c⟩ * if G.Adj ⟨0, a⟩ ⟨1, b⟩ then 1 else 0 := by
    simp only [link, rowWeight, sum_mul, Fin.reduceEq, ite_false]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have h02 : link G μ 0 2 * rowWeight μ 1 = ∑ a, ∑ b, ∑ c,
      μ ⟨0, a⟩ * μ ⟨1, b⟩ * μ ⟨2, c⟩ * if G.Adj ⟨0, a⟩ ⟨2, c⟩ then 1 else 0 := by
    simp only [link, rowWeight, sum_mul, Fin.reduceEq, ite_false]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have h12 : link G μ 1 2 * rowWeight μ 0 = ∑ a, ∑ b, ∑ c,
      μ ⟨0, a⟩ * μ ⟨1, b⟩ * μ ⟨2, c⟩ * if G.Adj ⟨1, b⟩ ⟨2, c⟩ then 1 else 0 := by
    rw [mul_comm]
    simp only [link, rowWeight, sum_mul, Fin.reduceEq, ite_false]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [sum_choices, h01, h02, h12]
  simp only [count, Fin.prod_univ_three, mul_add, sum_add_distrib]
  rfl

lemma threeRowIdentity : ThreeRowIdentity.{u} := by
  intro V _ G μ
  constructor
  · have h := freeWeight_add G μ
    have e := two_mul_conflictWeight G μ
    rw [sum_weight, sum_weight_mul_conflicts] at h
    simp only [Fin.sum_univ_three, link_self, link_comm G μ 1 0, link_comm G μ 2 0,
      link_comm G μ 2 1] at e
    simp only [totalDeficit, Fin.sum_univ_three, Fin.prod_univ_three, unused, rowConflict_eq,
      link_self, link_comm G μ 1 0, link_comm G μ 2 0, link_comm G μ 2 1, deficit]
    have e' : conflictWeight G μ = link G μ 0 1 + link G μ 0 2 + link G μ 1 2 := by linarith
    rw [e']
    linear_combination h
  · exact fun h => sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun i _ => h _) (Nat.cast_nonneg _)

lemma threeRowBound : ThreeRowBound.{u} := by
  intro V _ G μ h he
  obtain ⟨identity, excess_nonneg⟩ := threeRowIdentity V G μ
  have hX := excess_nonneg h.nonneg
  have hC : totalDeficit μ ≤ ∑ i, unused G μ i := (surplusCondition 3 V G μ).1 (mod_cast he)
  have hA := h.totalDeficit_le
  have hA' : totalDeficit μ = deficit μ 0 + deficit μ 1 + deficit μ 2 := Fin.sum_univ_three _
  set m := min (deficit μ 0) (min (deficit μ 1) (deficit μ 2)) with hm
  have m0 : m ≤ deficit μ 0 := min_le_left _ _
  have m1 : m ≤ deficit μ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : m ≤ deficit μ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have a0 := h.deficit_nonneg 0
  have a1 := h.deficit_nonneg 1
  have a2 := h.deficit_nonneg 2
  have hm0 : 0 ≤ m := le_min a0 (le_min a1 a2)
  have sum_ge : m * totalDeficit μ ≤ ∑ i, deficit μ i * unused G μ i := by
    refine (mul_le_mul_of_nonneg_left hC hm0).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (h.unused_nonneg i)
    fin_cases i <;> assumption
  have pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ totalDeficit μ) :
      x * y ≤ totalDeficit μ / 2 := by
    nlinarith [sq_nonneg (x - y)]
  have prod_le : ∏ i, deficit μ i ≤ m * (totalDeficit μ / 2) := by
    rw [Fin.prod_univ_three]
    rcases min_choice (deficit μ 0) (min (deficit μ 1) (deficit μ 2)) with e | e
    · rw [mul_assoc, hm, e]
      exact mul_le_mul_of_nonneg_left (pair a1 a2 (by linarith)) a0
    · rcases min_choice (deficit μ 1) (deficit μ 2) with e' | e'
      · rw [mul_right_comm, mul_comm, hm, e, e']
        exact mul_le_mul_of_nonneg_left (pair a0 a2 (by linarith)) a1
      · rw [mul_comm, hm, e, e']
        exact mul_le_mul_of_nonneg_left (pair a0 a1 (by linarith)) a2
  linarith

lemma uPlus_three : UPlus.{u} 3 2 := by
  intro V _ G μ h _ he
  have bound := threeRowBound V G μ h (mod_cast he)
  have : 0 ≤ min (deficit μ 0) (min (deficit μ 1) (deficit μ 2)) * totalDeficit μ :=
    mul_nonneg (le_min (h.deficit_nonneg 0) (le_min (h.deficit_nonneg 1) (h.deficit_nonneg 2)))
      (sum_nonneg fun i _ => h.deficit_nonneg i)
  push_cast
  linarith

lemma threeRowU : ThreeRowU.{u} := by
  intro V _ G μ h he
  have bound := uPlus_three V G μ h h.totalDeficit_le (mod_cast he)
  push_cast at bound
  nlinarith [mul_nonneg (sub_nonneg.2 h.totalDeficit_le) (sub_nonneg.2 he)]

end ThreeRows
