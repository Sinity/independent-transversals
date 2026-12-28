import Ring.FourBound

/-! # The bound for four rows and its cases of equality -/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} {G : System V n}

/-- Squared conflict masses of the rows. -/
noncomputable def rowSq (G : System V n) : ℝ :=
  quad G fun x y z u ↦ adj G x u * adj G y z * same G x y

/-- Squared conflict masses of the ordered pairs of rows. -/
noncomputable def pairSq (G : System V n) : ℝ :=
  quad G fun x y z u ↦ adj G x u * adj G y z * same G x y * same G z u

lemma Mt_eq : Mt G = G.E ^ 2 - 4 * rowSq G + 2 * pairSq G := by
  have h0 : quad G (fun x y z u ↦ adj G x u * adj G y z) = G.E ^ 2 := by
    rw [quad_congr (g := fun x y z u ↦ adj G y z * adj G x u) fun x y z u ↦ mul_comm _ _, quad_last]
    simp only [sum_adj, tri]
    rw [sq, ← sum_load, sum_mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [← sum_adj y, mul_sum, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  have h1 : quad G (fun x y z u ↦ adj G x u * adj G y z * same G x z) = rowSq G := by
    rw [rowSq, ← quad_23]
    exact quad_congr fun x y z u ↦ by rw [adj_symm z y]
  have h2 : quad G (fun x y z u ↦ adj G x u * adj G y z * same G y u) = rowSq G := by
    rw [rowSq, ← quad_14]
    exact quad_congr fun x y z u ↦ by rw [adj_symm u x, same_symm y x]
  have h3 : quad G (fun x y z u ↦ adj G x u * adj G y z * same G z u) = rowSq G := by
    rw [← h1, ← quad_14]
    exact quad_congr fun x y z u ↦ by rw [adj_symm u x, same_symm z x]
  have h4 : quad G (fun x y z u ↦ adj G x u * adj G y z * same G x z * same G y u) =
      pairSq G := by
    rw [pairSq, ← quad_23]
    exact quad_congr fun x y z u ↦ by rw [adj_symm z y]
  have key : Mt G = quad G fun x y z u ↦ adj G x u * adj G y z - adj G x u * adj G y z * same G x y
      - adj G x u * adj G y z * same G x z - adj G x u * adj G y z * same G y u
      - adj G x u * adj G y z * same G z u + adj G x u * adj G y z * same G x y * same G z u
      + adj G x u * adj G y z * same G x z * same G y u := by
    refine quad_congr fun x y z u ↦ ?_
    classical
    by_cases e : G.edge x u
    swap
    · simp [adj, e]
    by_cases f : G.edge y z
    swap
    · simp [adj, f]
    have e' := G.cross e
    have f' := G.cross f
    by_cases a : G.row x = G.row y <;> by_cases b : G.row x = G.row z <;>
      by_cases c : G.row y = G.row u <;> by_cases d : G.row z = G.row u <;>
      simp_all [adj, dif, same] <;> norm_num
  rw [key]
  simp only [quad_add, quad_sub]
  rw [h0, h1, h2, h3, h4, rowSq, pairSq]
  ring

lemma load_nonneg (x : V) : 0 ≤ G.load x := by
  rw [← sum_adj]
  exact sum_nonneg fun y _ ↦ mul_nonneg (G.pos y) (adj_nonneg x y)

lemma rowSq_eq : rowSq G = ∑ x, G.w x * G.load x * ∑ y, G.w y * same G x y * G.load y := by
  rw [rowSq, quad_congr (g := fun x y z u ↦ (adj G y z * same G x y) * adj G x u)
    fun x y z u ↦ by ring, quad_last]
  simp only [sum_adj, tri]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_adj y, mul_sum, mul_sum]
  exact sum_congr rfl fun z _ ↦ by ring

lemma same_nonneg (x y : V) : 0 ≤ same G x y := by unfold same; split_ifs <;> norm_num

lemma rowSq_le (hd : ∀ x, G.load x ≤ 1) : rowSq G ≤ 2 * G.E := by
  rw [rowSq_eq, ← sum_load, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have : ∑ y, G.w y * same G x y * G.load y ≤ 2 := by
    rw [← sum_same x]
    exact sum_le_sum fun y _ ↦ mul_le_of_le_one_right (mul_nonneg (G.pos y) (same_nonneg _ _)) (hd y)
  have := mul_le_mul_of_nonneg_left this (mul_nonneg (G.pos x) (load_nonneg (G := G) x))
  linarith

/-- The mass of walks with three conflicts. -/
lemma walk_ge (hd : ∀ x, G.load x ≤ 1) :
    3 * G.E - 4 * n ≤ quad G fun x y z u ↦ adj G x z * adj G y z * adj G x u := by
  have e : quad G (fun x y z u ↦ adj G x z * adj G y z * adj G x u) =
      ∑ x, ∑ z, G.w x * (G.w z * adj G x z) * (G.load x * G.load z) := by
    rw [quad_last]
    simp only [sum_adj]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← sum_adj z, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ ↦ by rw [adj_symm z y]; ring
  have h1 (x : V) : ∑ z, G.w x * (G.w z * adj G x z) * G.load x = G.w x * G.load x ^ 2 := by
    rw [← sum_mul, ← mul_sum, sum_adj]; ring
  have h2 : ∑ x, ∑ z, G.w x * (G.w z * adj G x z) * G.load z = ∑ x, G.w x * G.load x ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← h1]
    exact sum_congr rfl fun z _ ↦ by rw [adj_symm]; ring
  have h3 : ∑ x, ∑ z, G.w x * (G.w z * adj G x z) = G.E := by
    rw [← sum_load]
    exact sum_congr rfl fun x _ ↦ by rw [← mul_sum, sum_adj]
  have h4 : 2 * G.E - 2 * n ≤ ∑ x, G.w x * G.load x ^ 2 := by
    rw [← sum_load, ← G.total, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    linear_combination mul_nonneg (G.pos x) (sq_nonneg (G.load x - 1))
  have h5 : ∑ x, ∑ z, (G.w x * (G.w z * adj G x z) * G.load x +
      G.w x * (G.w z * adj G x z) * G.load z - G.w x * (G.w z * adj G x z)) ≤
      ∑ x, ∑ z, G.w x * (G.w z * adj G x z) * (G.load x * G.load z) := by
    refine sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ ?_
    have := mul_nonneg (mul_nonneg (G.pos x) (mul_nonneg (G.pos z) (adj_nonneg (G := G) x z)))
      (mul_nonneg (sub_nonneg.mpr (hd x)) (sub_nonneg.mpr (hd z)))
    linear_combination this
  simp only [sum_sub_distrib, sum_add_distrib, h1, h2, h3] at h5
  rw [e]
  linarith

lemma pairSq_ge (hd : ∀ x, G.load x ≤ 1) : 3 * G.E - 4 * n - 2 * S G ≤ pairSq G := by
  have h1 : quad G (fun x y z u ↦ adj G x z * adj G y z * dif G x y * adj G x u) ≤ S G := by
    have h := S_mul_le hd fun _ y _ ↦ y
    rw [← quad_12, ← quad_23] at h
    refine le_of_eq_of_le (quad_congr fun x y z u ↦ ?_) h
    rw [adj_symm z x, adj_symm z y]
  have h2 : quad G (fun x y z u ↦ adj G x z * adj G x u * dif G z u * adj G y z) ≤ S G := by
    rw [← quad_23, ← quad_34]
    refine le_trans (quad_mono fun x y z u ↦ ?_) (S_mul_le hd fun _ y _ ↦ y)
    rw [adj_symm u y]
  have h3 : quad G (fun x y z u ↦ adj G x z * adj G y z * adj G x u
      - adj G x z * adj G y z * dif G x y * adj G x u
      - adj G x z * adj G x u * dif G z u * adj G y z) ≤ pairSq G := by
    refine quad_mono fun x y z u ↦ ?_
    have hs : 1 - dif G x y - dif G z u ≤ same G x y * same G z u := by
      unfold dif same; split_ifs <;> norm_num
    have h4 := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (mul_nonneg (adj_nonneg (G := G) x z) (adj_nonneg (G := G) y z)) (adj_nonneg (G := G) x u))
    have h5 : adj G x z ≤ 1 := by rcases adj_cases (G := G) x z with h | h <;> rw [h] <;> norm_num
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg
      (mul_nonneg (adj_nonneg (G := G) y z) (adj_nonneg (G := G) x u))
      (mul_nonneg (same_nonneg (G := G) x y) (same_nonneg (G := G) z u)))
    linear_combination h4 + h6
  simp only [quad_sub] at h3
  linarith [walk_ge hd]

lemma value_four (hn : 4 ≤ n) :
    24 * ringValue n 4 = 2 * n * (2 * n - 5) * (2 * n - 6) * (2 * n - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h3 := value_three (n := m + 4) (by omega)
  have h := ratio (n := m + 4) (k := 3) (by omega)
  push_cast at h h3 ⊢
  have h0 : (2 * ((m : ℝ) + 4) - 3 - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro e; linarith
  apply mul_left_cancel₀ h0
  linear_combination 6 * h + (2 * ((m : ℝ) + 4) - 6) * (2 * (m + 4) - 7) * h3

/-- **Four rows**, with the gain from defects and from labels that meet several rows. -/
theorem four_gain [DecidableEq V] (hn : 5 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    ringValue n 4 + (2 * n - G.E) * ((n - 2) * (n - 3) - n / 2 + 1 / 4)
      + (16 * n - 69) / 24 * S G ≤ G.T 4 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := four_low (G := G)
  have h2 := L_high hd
  have h3 := Mt_eq (G := G)
  have h4 := rowSq_le hd
  have h5 := pairSq_ge hd
  have h6 := T_three (G := G)
  have h7 := triangles_le (G := G)
  have h8 := value_four (n := n) (by omega)
  have h9 := E_le hd
  have h10 : (2 * (n : ℝ) - 6) * triangles G ≤ (2 * n - 6) * S G :=
    mul_le_mul_of_nonneg_left h7 (by linarith)
  have h11 : 0 ≤ (2 * (n : ℝ) - G.E) ^ 2 := sq_nonneg _
  rw [h6] at h1
  nlinarith

theorem four [DecidableEq V] (hn : 5 ≤ n) (hd : ∀ x, G.load x ≤ 1) : ringValue n 4 ≤ G.T 4 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := four_gain hn hd
  have h2 : 0 ≤ (2 * n - G.E) * (((n : ℝ) - 2) * (n - 3) - n / 2 + 1 / 4) :=
    mul_nonneg (by linarith [E_le hd]) (by nlinarith)
  have h3 : 0 ≤ (16 * (n : ℝ) - 69) / 24 * S G :=
    mul_nonneg (by linarith) (triangles_nonneg.trans triangles_le)
  linarith

end Ring
