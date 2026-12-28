import Ring.Four

/-! # The terms of the four-row sum -/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} {G : System V n}

lemma quad_14 (f : V → V → V → V → ℝ) : quad G (fun x y z u ↦ f u y z x) = quad G f := by
  rw [← quad_12 f, ← quad_23 fun x y z u ↦ f y x z u, ← quad_34 fun x y z u ↦ f z x y u,
    ← quad_23 fun x y z u ↦ f u x y z, ← quad_12 fun x y z u ↦ f u x z y]

/-- Compatible triples and a neighbour of the first label in a fourth row. -/
noncomputable def L (G : System V n) : ℝ := quad G fun x y z u ↦
  com G x y * com G x z * com G y z * (adj G x u * (dif G y u * dif G z u))

/-- Two conflicts on four different rows. -/
noncomputable def Mt (G : System V n) : ℝ := quad G fun x y z u ↦
  dif G x y * dif G x z * dif G y z * (adj G y z * (adj G x u * (dif G y u * dif G z u)))

lemma com3_dif (x y z : V) : com G x y * com G x z * com G y z =
    dif G x y * dif G x z * dif G y z *
      ((1 - adj G x y) * (1 - adj G x z) * (1 - adj G y z)) := by
  simp only [com_eq]; ring

lemma com3_nonneg (x y z : V) : 0 ≤ com G x y * com G x z * com G y z :=
  mul_nonneg (mul_nonneg (com_nonneg _ _) (com_nonneg _ _)) (com_nonneg _ _)

lemma dif3_nonneg (x y z : V) : 0 ≤ dif G x y * dif G x z * dif G y z :=
  mul_nonneg (mul_nonneg (dif_nonneg (G := G) _ _) (dif_nonneg (G := G) _ _)) (dif_nonneg (G := G) _ _)

lemma quad_free [DecidableEq V] : quad G (fun x y z u ↦ com G x y * com G x z * com G y z *
    (dif G x u * dif G y u * dif G z u)) = (2 * n - 6) * (6 * G.T 3) := by
  rw [quad_last, ordered, tri_congr (g := fun x y z ↦ (2 * n - 6) *
    (com G x y * com G x z * com G y z)) fun x y z ↦ ?_]
  · simp only [tri, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    simp only [com]
    ring
  · rw [com3_dif]
    linear_combination ((1 - adj G x y) * (1 - adj G x z) * (1 - adj G y z)) * fill (G := G) x y z

lemma L_y : quad G (fun x y z u ↦ com G x y * com G x z * com G y z *
    (adj G y u * (dif G x u * dif G z u))) = L G := by
  rw [L, ← quad_12]
  exact quad_congr fun x y z u ↦ by rw [com_symm y x]; ring

lemma L_z : quad G (fun x y z u ↦ com G x y * com G x z * com G y z *
    (adj G z u * (dif G x u * dif G y u))) = L G := by
  rw [← L_y, ← quad_23]
  exact quad_congr fun x y z u ↦ by rw [com_symm z y]; ring

lemma four_low [DecidableEq V] : (2 * n - 6) * (6 * G.T 3) - 3 * L G ≤ 24 * G.T 4 := by
  rw [ordered_four, ← quad_free]
  have : quad G (fun x y z u ↦ com G x y * com G x z * com G y z *
      (dif G x u * dif G y u * dif G z u)) - 3 * L G = quad G fun x y z u ↦
      com G x y * com G x z * com G y z * (dif G x u * dif G y u * dif G z u)
      - com G x y * com G x z * com G y z * (adj G x u * (dif G y u * dif G z u))
      - com G x y * com G x z * com G y z * (adj G y u * (dif G x u * dif G z u))
      - com G x y * com G x z * com G y z * (adj G z u * (dif G x u * dif G y u)) := by
    simp only [quad_sub]
    rw [L_y, L_z, L]
    ring
  rw [this]
  refine quad_mono fun x y z u ↦ ?_
  rw [← mul_sub, ← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (com3_nonneg x y z)
  have h := mul_le_mul_of_nonneg_left (three_low (adj_cases (G := G) x u) (adj_cases (G := G) y u)
    (adj_cases (G := G) z u))
    (mul_nonneg (mul_nonneg (dif_nonneg (G := G) x u) (dif_nonneg (G := G) y u)) (dif_nonneg (G := G) z u))
  rw [com_eq, com_eq, com_eq]
  linear_combination h + dif G y u * dif G z u * adj_dif (G := G) x u +
    dif G x u * dif G z u * adj_dif (G := G) y u + dif G x u * dif G y u * adj_dif (G := G) z u

lemma dif4_le (a b c d e f g h : V) :
    dif G a b * dif G c d * (dif G e f * dif G g h) ≤ 1 :=
  by unfold dif same; split_ifs <;> norm_num

/-- The paths `y - x - z` with a further factor that sums to at most one. -/
lemma S_mul_le (hd : ∀ x, G.load x ≤ 1) (v : V → V → V → V) :
    quad G (fun x y z u ↦ adj G x y * adj G x z * dif G y z * adj G (v x y z) u) ≤ S G := by
  rw [quad_last, S]
  refine tri_mono fun x y z ↦ ?_
  rw [sum_adj]
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (adj_nonneg (G := G) _ _) (adj_nonneg (G := G) _ _))
    (dif_nonneg (G := G) _ _)) (hd _)

lemma one_term : quad G (fun x y z u ↦ dif G x y * dif G x z * dif G y z *
    (adj G x u * (dif G y u * dif G z u))) = (2 * n - 6) * ((2 * n - 4) * G.E) := by
  rw [← quad_34, quad_congr (g := fun x y z u ↦ adj G x z * (dif G x y * dif G x z * dif G y z) *
    (dif G x u * dif G y u * dif G z u)) fun x y z u ↦ ?_, quad_last,
    tri_congr (g := fun x y z ↦ (2 * n - 6) * (adj G x z * (dif G x y * dif G y z)))
    fun x y z ↦ ?_]
  · have : tri G (fun x y z ↦ (2 * n - 6) * (adj G x y * (dif G x z * dif G y z))) =
        (2 * n - 6) * ((2 * n - 4) * G.E) := by
      rw [← sum_load, tri, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_adj, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      have h := fill_two (G := G) x y
      rw [mul_sum] at h
      calc _ = (2 * (n : ℝ) - 6) * (G.w x * (G.w y *
          ∑ u, adj G x y * (G.w u * (dif G x u * dif G y u)))) := by
            simp only [mul_sum]
            exact sum_congr rfl fun z _ ↦ by ring
        _ = _ := by rw [h]; ring
    rw [← this, ← tri_swap']
    exact tri_congr fun x y z ↦ by rw [dif_symm z y]
  · linear_combination adj G x z * fill (G := G) x y z +
      (2 * (n : ℝ) - 6) * dif G x y * dif G y z * adj_dif (G := G) x z
  · rw [dif_symm u z]
    linear_combination (-(dif G x y * dif G y z * dif G x u * dif G y u * dif G z u)) *
      adj_dif (G := G) x z

lemma wedge_term : quad G (fun x y z u ↦ dif G x y * dif G x z * dif G y z *
    (adj G x y * (adj G x u * (dif G y u * dif G z u)))) = (2 * n - 6) * S G := by
  rw [← quad_34, quad_congr (g := fun x y z u ↦ adj G x y * adj G x z *
    (dif G x y * dif G x z * dif G y z) *
    (dif G x u * dif G y u * dif G z u)) fun x y z u ↦ ?_, quad_last, S,
    tri_congr (g := fun x y z ↦ (2 * n - 6) * (adj G x y * adj G x z * (1 - same G y z)))
    fun x y z ↦ ?_]
  · simp only [tri, mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring
  · have h := fill (G := G) x y z
    rw [show 1 - same G y z = dif G y z from rfl]
    linear_combination adj G x y * adj G x z * h +
      (2 * (n : ℝ) - 6) * adj G x y * dif G x y * dif G y z * adj_dif (G := G) x z +
      (2 * (n : ℝ) - 6) * adj G x z * dif G y z * adj_dif (G := G) x y
  · rw [dif_symm u z]
    linear_combination (-(adj G x y * dif G x y * dif G y z * dif G x u * dif G y u * dif G z u)) *
      adj_dif (G := G) x z

lemma wedge_term' : quad G (fun x y z u ↦ dif G x y * dif G x z * dif G y z *
    (adj G x z * (adj G x u * (dif G y u * dif G z u)))) = (2 * n - 6) * S G := by
  rw [← wedge_term, ← quad_23]
  exact quad_congr fun x y z u ↦ by rw [dif_symm z y]; ring

lemma L_low : (2 * n - 6) * ((2 * n - 4) * G.E) - 2 * ((2 * n - 6) * S G) - Mt G ≤ L G := by
  rw [two_mul ((2 * (n : ℝ) - 6) * S G), ← sub_sub]
  nth_rw 1 [← wedge_term]
  rw [← wedge_term', ← one_term, Mt, L, ← quad_sub, ← quad_sub, ← quad_sub]
  refine quad_mono fun x y z u ↦ ?_
  have h := mul_le_mul_of_nonneg_left (three_low (adj_cases (G := G) x y) (adj_cases (G := G) x z)
    (adj_cases (G := G) y z)) (mul_nonneg (dif3_nonneg (G := G) x y z)
    (mul_nonneg (adj_nonneg (G := G) x u) (mul_nonneg (dif_nonneg (G := G) y u) (dif_nonneg (G := G) z u))))
  rw [com3_dif]
  linear_combination h

lemma L_high (hd : ∀ x, G.load x ≤ 1) :
    L G ≤ (2 * n - 6) * ((2 * n - 4) * G.E) - 2 * ((2 * n - 6) * S G) - Mt G + 3 * S G := by
  have p1 := S_mul_le hd fun x _ _ ↦ x
  have p2 := S_mul_le hd fun _ y _ ↦ y
  rw [← quad_34] at p2
  have p3 := p2
  rw [← quad_23] at p3
  have key : L G ≤ quad G fun x y z u ↦
      dif G x y * dif G x z * dif G y z * (adj G x u * (dif G y u * dif G z u))
      - dif G x y * dif G x z * dif G y z * (adj G x y * (adj G x u * (dif G y u * dif G z u)))
      - dif G x y * dif G x z * dif G y z * (adj G x z * (adj G x u * (dif G y u * dif G z u)))
      - dif G x y * dif G x z * dif G y z * (adj G y z * (adj G x u * (dif G y u * dif G z u)))
      + adj G x y * adj G x z * dif G y z * adj G x u
      + adj G x y * adj G x u * dif G y u * adj G y z
      + adj G x z * adj G x u * dif G z u * adj G z y := by
    refine quad_mono fun x y z u ↦ ?_
    set D := dif G x y * dif G x z * dif G y z * (adj G x u * (dif G y u * dif G z u)) with hD
    have h := mul_le_mul_of_nonneg_left (three_high (adj_cases (G := G) x y) (adj_cases (G := G) x z)
      (adj_cases (G := G) y z)) (show 0 ≤ D from mul_nonneg (dif3_nonneg (G := G) x y z)
      (mul_nonneg (adj_nonneg (G := G) x u) (mul_nonneg (dif_nonneg (G := G) y u) (dif_nonneg (G := G) z u))))
    have b1 : D ≤ dif G y z * adj G x u := by
      have : dif G x y * dif G x z * (dif G y u * dif G z u) ≤ 1 :=
        dif4_le _ _ _ _ _ _ _ _
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (dif_nonneg (G := G) y z) (adj_nonneg (G := G) x u))
      rw [hD]; linear_combination this
    have b2 : D ≤ dif G y u * adj G x u := by
      have : dif G x y * dif G x z * (dif G y z * dif G z u) ≤ 1 :=
        dif4_le _ _ _ _ _ _ _ _
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (dif_nonneg (G := G) y u) (adj_nonneg (G := G) x u))
      rw [hD]; linear_combination this
    have b3 : D ≤ dif G z u * adj G x u := by
      have : dif G x y * dif G x z * (dif G y z * dif G y u) ≤ 1 :=
        dif4_le _ _ _ _ _ _ _ _
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (dif_nonneg (G := G) z u) (adj_nonneg (G := G) x u))
      rw [hD]; linear_combination this
    have c1 := mul_le_mul_of_nonneg_left b1 (mul_nonneg (adj_nonneg (G := G) x y) (adj_nonneg (G := G) x z))
    have c2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg (adj_nonneg (G := G) x y) (adj_nonneg (G := G) y z))
    have c3 := mul_le_mul_of_nonneg_left b3 (mul_nonneg (adj_nonneg (G := G) x z) (adj_nonneg (G := G) y z))
    rw [com3_dif, adj_symm z y]
    linear_combination h + c1 + c2 + c3
  simp only [quad_add, quad_sub] at key
  rw [one_term, wedge_term, wedge_term'] at key
  rw [← Mt] at key
  linarith

end Ring
