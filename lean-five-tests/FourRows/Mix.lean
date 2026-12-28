import FourRows.WeightedIdentity

/-! A half-unit graph beside `r` disjoint four-cliques of labels of mass one third. -/

namespace FourRows

open Finset

variable {n r : ℕ}

/-- `H` on the half-unit labels, `r` disjoint four-cliques on the others, nothing between. -/
def joined (H : SimpleGraph (Fin 4 × Fin n)) (r : ℕ) : SimpleGraph (Fin 4 × (Fin n ⊕ Fin r)) where
  Adj u v := match u.2, v.2 with
    | .inl a, .inl b => H.Adj (u.1, a) (v.1, b)
    | .inr a, .inr b => u.1 ≠ v.1 ∧ a = b
    | _, _ => False
  symm := ⟨by
    rintro ⟨i, a | a⟩ ⟨j, b | b⟩ h
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, a | a⟩ h
    · exact H.loopless.irrefl _ h
    · exact h.1 rfl⟩

variable (H : SimpleGraph (Fin 4 × Fin n)) [DecidableRel H.Adj]

instance : DecidableRel (joined H r).Adj := by
  rintro ⟨i, a | a⟩ ⟨j, b | b⟩
  · exact inferInstanceAs (Decidable (H.Adj (i, a) (j, b)))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (i ≠ j ∧ a = b))

/-- Label masses. -/
noncomputable def mass : Fin n ⊕ Fin r → ℝ
  | .inl _ => 1 / 2
  | .inr _ => 1 / 3

theorem x_ll (i j : Fin 4) (a b : Fin n) :
    x (joined H r) i j (.inl a) (.inl b) = (e H i j a b : ℝ) := by
  rw [← x_eq]; rfl

theorem x_lr (i j : Fin 4) (a : Fin n) (b : Fin r) :
    x (joined H r) i j (.inl a) (.inr b) = 0 := ite_eq_right (fun h => h)

theorem x_rl (i j : Fin 4) (a : Fin r) (b : Fin n) :
    x (joined H r) i j (.inr a) (.inl b) = 0 := ite_eq_right (fun h => h)

theorem x_rr {i j : Fin 4} (h : i ≠ j) (a b : Fin r) :
    x (joined H r) i j (.inr a) (.inr b) = if a = b then 1 else 0 := by
  unfold x
  exact if_congr (and_iff_right h) rfl rfl

theorem joined_rows (hr : Rows H) : Rows (joined H r) := by
  rintro ⟨i, a | a⟩ ⟨j, b | b⟩ h
  · exact hr _ _ h
  · exact h.elim
  · exact h.elim
  · exact h.1

theorem xE_mix {i j : Fin 4} (h : i ≠ j) :
    xE (joined H r) mass i j = links H i j / 4 + r / 9 := by
  have e1 : (links H i j : ℝ) = ∑ a, ∑ b, (e H i j a b : ℝ) := by
    have := links_eq H i j
    have h2 : ((links H i j : ℤ) : ℝ) = (FourRows.n H i j : ℝ) := by rw [this]
    rw [FourRows.n] at h2
    simp only [d] at h2
    push_cast at h2
    exact h2
  simp only [xE, Fintype.sum_sum_type, x_ll, x_lr, x_rl, x_rr H h, mass, mul_zero, sum_const_zero,
    add_zero, zero_add, mul_ite, mul_one, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [e1]; ring

theorem xW_mix {i j k : Fin 4} (h1 : i ≠ j) (h2 : i ≠ k) :
    xW (joined H r) mass i j k = w H i j k / 8 + r / 27 := by
  have e1 : (w H i j k : ℝ) = ∑ a, ∑ b, ∑ c, ((e H i j a b : ℝ) * e H i k a c) := by
    rw [w_eq]; push_cast; rfl
  simp only [xW, Fintype.sum_sum_type, x_ll, x_lr, x_rl, x_rr H h1, x_rr H h2, mass, mul_zero,
    zero_mul, sum_const_zero, add_zero, zero_add, mul_ite, ite_mul, one_mul, mul_one, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [e1]
  simp only [mul_sum, sum_div]
  ring_nf

theorem xT_mix {i j k : Fin 4} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    xT (joined H r) mass i j k = T H i j k / 8 + r / 27 := by
  have e1 : (T H i j k : ℝ) = ∑ a, ∑ b, ∑ c, ((e H i j a b : ℝ) * e H i k a c * e H j k b c) := by
    rw [T]; push_cast; rfl
  simp only [xT, Fintype.sum_sum_type, x_ll, x_lr, x_rl, x_rr H h1, x_rr H h2, x_rr H h3, mass,
    mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, mul_ite, ite_mul, one_mul, mul_one,
    sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [e1]; ring

theorem xH_mix {i j k l : Fin 4} (h : Distinct i j k l) :
    xH (joined H r) mass i j k l = p H i j k l / 16 + r / 81 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : (p H i j k l : ℝ)
      = ∑ a, ∑ b, ∑ c, ∑ g, ((e H i j a b : ℝ) * e H j k b c * e H k l c g) := by
    rw [p_eq]; push_cast; rfl
  simp only [← mul_sum] at e1
  simp only [xH, Fintype.sum_sum_type, x_ll, x_lr, x_rl, x_rr H h1, x_rr H h4, x_rr H h6, mass,
    mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, mul_ite, ite_mul, one_mul, mul_one,
    sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [e1]; ring

theorem xZ_mix {i j k l : Fin 4} (h : Distinct i j k l) :
    xZ (joined H r) mass i j k l = q H i j k l / 16 + r / 81 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : (q H i j k l : ℝ) = ∑ a, ∑ b, ∑ c, ∑ g,
      ((e H i j a b : ℝ) * e H j k b c * e H k l c g * e H l i g a) := by
    rw [q]; push_cast; rfl
  simp only [xZ, Fintype.sum_sum_type, x_ll, x_lr, x_rl, x_rr H h1, x_rr H h4, x_rr H h6,
    x_rr H h3.symm, mass,
    mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, mul_ite, ite_mul, one_mul, mul_one,
    sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have dd : (∑ a : Fin r, ∑ b, if b = a then (if a = b then (1 : ℝ) else 0) else 0) = r := by
    simp
  rw [e1]; ring_nf; rw [dd]

end FourRows
