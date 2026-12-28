import FourRows.Bound

/-! The marks added over all six links, and the bound for rows of four. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

theorem D_le (i j : Fin 4) : D G i j ≤ links G i j :=
  card_le_card fun x hx => by simp only [mem_filter] at *; tauto

variable {G}

theorem link_pack (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) {i j k l : Fin 4}
    (h : Distinct i j k l) {A B : ℕ} (hA : (A : ℤ) = T G i j k) (hB : (B : ℤ) = T G i j l) :
    A + B ≤ links G i j ∧
      (f (links G i j - (A + B)) : ℤ) + A + B + X G i j k l ≤ M G i j + M G j i := by
  have h1 := X_le_D hr hd h
  have h2 := p_nonneg G k i j l
  have h3 := p_nonneg G l i j k
  have h4 : A + B ≤ D G i j := by
    zify
    unfold X at h1
    linarith
  have h5 := link_le hr hd h (A + B) h4
  push_cast at h5
  exact ⟨h4.trans (D_le G i j), by linarith⟩

/-- Everything the arithmetic needs, for rows of any finite size `N`. Here `a, b, c, g` count
triangles missing rows 0, 1, 2, 3. -/
theorem core (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) : ∃ a b c g : ℕ,
    a + b + c + g = triangles G ∧
    g + c ≤ links G 0 1 ∧ b + a ≤ links G 2 3 ∧ g + b ≤ links G 0 2 ∧ c + a ≤ links G 1 3 ∧
    c + b ≤ links G 0 3 ∧ g + a ≤ links G 1 2 ∧
    paths G + 3 * (a + b + c + g) ≤ mixed G ∧
    f (links G 0 1 - (g + c)) + f (links G 2 3 - (b + a)) + f (links G 0 2 - (g + b))
      + f (links G 1 3 - (c + a)) + f (links G 0 3 - (c + b)) + f (links G 1 2 - (g + a))
      + 6 * (a + b + c + g) + paths G + 2 * edges G ≤ 2 * mixed G + 8 * Fintype.card α := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (T_nonneg G 1 2 3)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (T_nonneg G 0 2 3)
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (T_nonneg G 0 1 3)
  obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (T_nonneg G 0 1 2)
  have t021 : T G 0 2 1 = g := by rw [T_swap, hg]
  have t031 : T G 0 3 1 = c := by rw [T_swap, hc]
  have t032 : T G 0 3 2 = b := by rw [T_swap, hb]
  have t120 : T G 1 2 0 = g := by rw [T_swap, T_flip, hg]
  have t130 : T G 1 3 0 = c := by rw [T_swap, T_flip, hc]
  have t132 : T G 1 3 2 = a := by rw [T_swap, ha]
  have t230 : T G 2 3 0 = b := by rw [T_swap, T_flip, hb]
  have t231 : T G 2 3 1 = a := by rw [T_swap, T_flip, ha]
  have d01 : Distinct 0 1 2 3 := by decide
  have d02 : Distinct 0 2 1 3 := by decide
  have d03 : Distinct 0 3 1 2 := by decide
  have d12 : Distinct 1 2 0 3 := by decide
  have d13 : Distinct 1 3 0 2 := by decide
  have d23 : Distinct 2 3 0 1 := by decide
  obtain ⟨l1, m1⟩ := link_pack hr hd d01 hg.symm hc.symm
  obtain ⟨l2, m2⟩ := link_pack hr hd d02 t021.symm hb.symm
  obtain ⟨l3, m3⟩ := link_pack hr hd d03 t031.symm t032.symm
  obtain ⟨l4, m4⟩ := link_pack hr hd d12 t120.symm ha.symm
  obtain ⟨l5, m5⟩ := link_pack hr hd d13 t130.symm t132.symm
  obtain ⟨l6, m6⟩ := link_pack hr hd d23 t230.symm t231.symm
  have w1 := X_le_w hr hd d01
  have w2 := X_le_w hr hd d02
  have w3 := X_le_w hr hd d03
  have w4 := X_le_w hr hd d12
  have w5 := X_le_w hr hd d13
  have w6 := X_le_w hr hd d23
  have v0 := marks_le hr hd (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have v1 := marks_le hr hd (i := 1) (j := 0) (k := 2) (l := 3) (by decide)
  have v2 := marks_le hr hd (i := 2) (j := 0) (k := 1) (l := 3) (by decide)
  have v3 := marks_le hr hd (i := 3) (j := 0) (k := 1) (l := 2) (by decide)
  have wc : ∀ i j k, w G i j k = w G i k j := fun i j k =>
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [wc 0 2 1] at w2
  rw [wc 0 3 1, wc 0 3 2] at w3
  rw [wc 1 2 0, wc 2 1 0] at w4
  rw [wc 1 3 0, wc 1 3 2, wc 3 1 0] at w5
  rw [wc 2 3 0, wc 2 3 1, wc 3 2 0, wc 3 2 1] at w6
  rw [n_symm G 1 0] at v1
  rw [n_symm G 2 0, n_symm G 2 1] at v2
  rw [n_symm G 3 0, n_symm G 3 1, n_symm G 3 2] at v3
  have et := triangles_eq G hr
  have es := edges_eq hr
  have ek := mixed_eq hr hd
  have ep := paths_eq G
  unfold X at m1 m2 m3 m4 m5 m6 w1 w2 w3 w4 w5 w6
  rw [t021] at m2 w2
  rw [t031, t032] at m3 w3
  rw [t120] at m4 w4
  rw [t130, t132] at m5 w5
  rw [t230, t231] at m6 w6
  rw [ha, hb, hc, hg] at et
  rw [hg, hc] at m1 w1
  rw [hb] at m2 w2
  rw [ha] at m4 w4
  refine ⟨a, b, c, g, ?_, l1, l6, l2, l5, l3, l4, ?_, ?_⟩ <;> zify <;> linarith

/-- **Counting bound.** With four vertices per row, maximum degree two and no edge inside a row,
`I - 160 + 8 s - 2 (k - t) ≥ 2 t + z`. -/
theorem bound (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) (hc : Fintype.card α = 4) :
    2 * (triangles G : ℤ) + squares G ≤
      choices G - 160 + 8 * edges G - 2 * (mixed G - triangles G) := by
  obtain ⟨a, b, c, g, e0, l1, l6, l2, l5, l3, l4, e1, e2⟩ := core hr hd
  have hI := choices_eq G hr hd
  have es := edges_eq hr
  have r0 := row_le hr hd (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have r1 := row_le hr hd (i := 1) (j := 0) (k := 3) (l := 2) (by decide)
  have r2 := row_le hr hd (i := 2) (j := 0) (k := 1) (l := 3) (by decide)
  have r3 := row_le hr hd (i := 3) (j := 0) (k := 1) (l := 2) (by decide)
  rw [n_symm G 1 0] at r1
  rw [n_symm G 2 0, n_symm G 2 1] at r2
  rw [n_symm G 3 0, n_symm G 3 1, n_symm G 3 2] at r3
  simp only [← links_eq, hc] at es r0 r1 r2 r3
  rw [hc] at hI e2
  norm_cast at es r0 r1 r2 r3
  have key := arith (links G 0 1) (links G 2 3) (links G 0 2) (links G 1 3) (links G 0 3)
    (links G 1 2) a b c g (mixed G) (paths G) r0 r1 r2 r3
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) e1
    (by rw [add_comm c g, add_comm a b, add_comm b g, add_comm a c, add_comm b c, add_comm a g]
        linarith)
  rw [opposites] at hI
  zify at key es e0
  push_cast at hI
  linarith

end FourRows
