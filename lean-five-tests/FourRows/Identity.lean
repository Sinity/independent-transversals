import FourRows.Count

/-! Edges, mixed vertices, triangles and the inclusion-exclusion identity. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

theorem cover : ∀ {i j k l : Fin 4}, Distinct i j k l → ∀ x, x = i ∨ x = j ∨ x = k ∨ x = l := by
  decide

theorem univ_eq : ∀ {i j k l : Fin 4}, Distinct i j k l →
    (univ : Finset (Fin 4)) = {i, j, k, l} := by
  decide

variable {G} in
theorem e_self (hr : Rows G) (i : Fin 4) (a b : α) : e G i i a b = 0 := by
  unfold e
  rw [ite_eq_right]
  intro h
  exact hr _ _ h rfl

variable {G} in
theorem d_self (hr : Rows G) (i : Fin 4) (a : α) : d G i i a = 0 :=
  sum_eq_zero fun b _ => e_self hr i a b

theorem degree_eq (i : Fin 4) (a : α) : (G.degree (i, a) : ℤ) = ∑ j, d G i j a := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  rfl

variable {G} in
theorem edges_eq (hr : Rows G) : (edges G : ℤ) =
    n G 0 1 + n G 0 2 + n G 0 3 + n G 1 2 + n G 1 3 + n G 2 3 := by
  have h : (2 * edges G : ℤ) = ∑ i, ∑ j, n G i j := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [edges]
    zify at this
    rw [← this, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [degree_eq]
    rw [sum_comm]; rfl
  have hs : ∀ i, n G i i = 0 := fun i => sum_eq_zero fun a _ => d_self hr i a
  simp only [Fin.sum_univ_four, hs] at h
  rw [n_symm G 1 0, n_symm G 2 0, n_symm G 3 0, n_symm G 2 1, n_symm G 3 1, n_symm G 3 2] at h
  linarith

variable {G} in
/-- The degree bound at one vertex, seen from its row. -/
theorem deg_le (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) {i j k l : Fin 4} (h : Distinct i j k l)
    (a : α) : d G i j a + d G i k a + d G i l a ≤ 2 := by
  have h1 := degree_eq G i a
  have h2 : (G.degree (i, a) : ℤ) ≤ 2 := by exact_mod_cast hd (i, a)
  have h3 : ∑ x, d G i x a = d G i i a + d G i j a + d G i k a + d G i l a := by
    have := univ_eq h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [this, sum_insert (by simp [*]), sum_insert (by simp [*]), sum_insert (by simp [*]),
      sum_singleton]
    ring
  rw [d_self hr] at h3
  linarith

theorem d_pos_iff (i j : Fin 4) (a : α) : 0 < d G i j a ↔ ∃ b, G.Adj (i, a) (j, b) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h.ne' (sum_eq_zero fun b _ => by simp [e, hn b])
  · rintro ⟨b, hb⟩
    have := e_le_d G i j a b
    simp only [e, hb, ite_true] at this
    omega

variable {G} in
theorem mixed_point (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) {i j k l : Fin 4}
    (h : Distinct i j k l) (a : α) :
    (if ∃ u w, G.Adj (i, a) u ∧ G.Adj (i, a) w ∧ u.1 ≠ w.1 then (1 : ℤ) else 0)
      = d G i j a * d G i k a + d G i j a * d G i l a + d G i k a * d G i l a := by
  have hs := deg_le hr hd h a
  have pj := d_nonneg G i j a
  have pk := d_nonneg G i k a
  have pl := d_nonneg G i l a
  have hc := cover h
  have key : (∃ u w, G.Adj (i, a) u ∧ G.Adj (i, a) w ∧ u.1 ≠ w.1) ↔
      (0 < d G i j a ∧ 0 < d G i k a) ∨ (0 < d G i j a ∧ 0 < d G i l a) ∨
        (0 < d G i k a ∧ 0 < d G i l a) := by
    simp only [d_pos_iff]
    constructor
    · rintro ⟨⟨x, b⟩, ⟨y, c⟩, h1, h2, h3⟩
      have hx := hr _ _ h1
      have hy := hr _ _ h2
      simp only at hx hy h3
      rcases hc x with rfl | rfl | rfl | rfl <;> rcases hc y with rfl | rfl | rfl | rfl <;>
        first | (exact absurd rfl hx) | (exact absurd rfl hy) | (exact absurd rfl h3) | skip
      · exact Or.inl ⟨⟨b, h1⟩, ⟨c, h2⟩⟩
      · exact Or.inr (Or.inl ⟨⟨b, h1⟩, ⟨c, h2⟩⟩)
      · exact Or.inl ⟨⟨c, h2⟩, ⟨b, h1⟩⟩
      · exact Or.inr (Or.inr ⟨⟨b, h1⟩, ⟨c, h2⟩⟩)
      · exact Or.inr (Or.inl ⟨⟨c, h2⟩, ⟨b, h1⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨c, h2⟩, ⟨b, h1⟩⟩)
    · obtain ⟨-, -, -, h4, h5, h6⟩ := h
      rintro (⟨⟨b, hb⟩, ⟨c, hc⟩⟩ | ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ | ⟨⟨b, hb⟩, ⟨c, hc⟩⟩)
      · exact ⟨_, _, hb, hc, h4⟩
      · exact ⟨_, _, hb, hc, h5⟩
      · exact ⟨_, _, hb, hc, h6⟩
  rw [if_congr key rfl rfl]
  generalize d G i j a = x at *
  generalize d G i k a = y at *
  generalize d G i l a = z at *
  have hx : x ≤ 2 := by omega
  have hy : y ≤ 2 := by omega
  have hz : z ≤ 2 := by omega
  clear key hc
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega

variable {G} in
theorem mixed_eq (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) : (mixed G : ℤ) =
    (w G 0 1 2 + w G 0 1 3 + w G 0 2 3) + (w G 1 0 2 + w G 1 0 3 + w G 1 2 3)
    + (w G 2 0 1 + w G 2 0 3 + w G 2 1 3) + (w G 3 0 1 + w G 3 0 2 + w G 3 1 2) := by
  rw [mixed, card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [w, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mixed_point hr hd (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    mixed_point hr hd (i := 1) (j := 0) (k := 2) (l := 3) (by decide),
    mixed_point hr hd (i := 2) (j := 0) (k := 1) (l := 3) (by decide),
    mixed_point hr hd (i := 3) (j := 0) (k := 1) (l := 2) (by decide)]

/-- Triangles listed with increasing rows. -/
theorem triangles_sorted (hr : Rows G) : triangles G =
    #{x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) | (x.1.1 < x.2.1.1 ∧ x.2.1.1 < x.2.2.1) ∧
      G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2} := by
  symm
  refine card_bij (fun x _ => {x.1, x.2.1, x.2.2}) ?_ ?_ ?_
  · rintro ⟨u, v, w⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    rw [G.mem_cliqueFinset_iff, G.is3Clique_triple_iff]
    exact h.2
  · rintro ⟨u, v, w⟩ h ⟨u', v', w'⟩ h' heq
    simp only [mem_filter, mem_univ, true_and] at h h' heq
    have a1 : u ∈ ({u', v', w'} : Finset _) := by rw [← heq]; simp
    have a2 : v ∈ ({u', v', w'} : Finset _) := by rw [← heq]; simp
    have a3 : w ∈ ({u', v', w'} : Finset _) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at a1 a2 a3
    obtain ⟨⟨l1, l2⟩, -⟩ := h
    obtain ⟨⟨m1, m2⟩, -⟩ := h'
    rcases a1 with rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl <;>
      rcases a3 with rfl | rfl | rfl <;> first | rfl | (exfalso; omega)
  · intro S hS
    rw [G.mem_cliqueFinset_iff, G.is3Clique_iff] at hS
    obtain ⟨x, y, z, h1, h2, h3, rfl⟩ := hS
    have n1 := hr _ _ h1
    have n2 := hr _ _ h2
    have n3 := hr _ _ h3
    rcases lt_or_gt_of_ne n1 with o1 | o1 <;> rcases lt_or_gt_of_ne n2 with o2 | o2 <;>
      rcases lt_or_gt_of_ne n3 with o3 | o3
    · exact ⟨(x, y, z), by simp [*], rfl⟩
    · exact ⟨(x, z, y), by simp [*, h3.symm], by ext; simp; tauto⟩
    · omega
    · exact ⟨(z, x, y), by simp [*, h2.symm, h3.symm], by ext; simp; tauto⟩
    · exact ⟨(y, x, z), by simp [*, h1.symm], by ext; simp; tauto⟩
    · omega
    · exact ⟨(y, z, x), by simp [*, h1.symm, h2.symm], by ext; simp; tauto⟩
    · exact ⟨(z, y, x), by simp [*, h1.symm, h2.symm, h3.symm], by ext; simp; tauto⟩

theorem triangles_eq (hr : Rows G) :
    (triangles G : ℤ) = T G 0 1 2 + T G 0 1 3 + T G 0 2 3 + T G 1 2 3 := by
  have h : (triangles G : ℤ) = ∑ r : Fin 4 × Fin 4 × Fin 4,
      if r.1 < r.2.1 ∧ r.2.1 < r.2.2 then T G r.1 r.2.1 r.2.2 else 0 := by
    rw [triangles_sorted G hr, card_filter]
    push_cast
    let φ : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) ≃ (Fin 4 × Fin 4 × Fin 4) × (α × α × α) :=
      { toFun := fun x => ((x.1.1, x.2.1.1, x.2.2.1), (x.1.2, x.2.1.2, x.2.2.2))
        invFun := fun y => ((y.1.1, y.2.1), (y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Fintype.sum_equiv φ _ (fun y => if (y.1.1 < y.1.2.1 ∧ y.1.2.1 < y.1.2.2) ∧
      G.Adj (y.1.1, y.2.1) (y.1.2.1, y.2.2.1) ∧ G.Adj (y.1.1, y.2.1) (y.1.2.2, y.2.2.2) ∧
      G.Adj (y.1.2.1, y.2.2.1) (y.1.2.2, y.2.2.2) then (1 : ℤ) else 0) (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    simp only [Fintype.sum_prod_type]
    split_ifs with h
    · simp only [and_iff_right h, T, e]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      split_ifs <;> first | rfl | (exfalso; tauto)
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h, ← sum_filter, show (univ.filter fun r : Fin 4 × Fin 4 × Fin 4 =>
      r.1 < r.2.1 ∧ r.2.1 < r.2.2) = {(0,1,2), (0,1,3), (0,2,3), (1,2,3)} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

end FourRows
