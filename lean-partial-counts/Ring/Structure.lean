import Ring.Three

/-!
# The systems with equality for three rows

They are the disjoint unions of saturated pairs of rows and of split rings.
-/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} (G : System V n)

/-- Two rows whose labels meet conflict mass one, only from each other. -/
def Full (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ x, 0 < G.w x → (G.row x = i ∨ G.row x = j) → G.load x = 1 ∧
    ∀ y, 0 < G.w y → G.edge x y → (G.row y = i ∨ G.row y = j)

/-- A part of mass one in row `i` and a part of mass one in row `j` in complete conflict. -/
def Half (i j : Fin n) : Prop :=
  ∃ A B : Finset V, (∀ x ∈ A, G.row x = i) ∧ (∀ y ∈ B, G.row y = j) ∧
    ∑ x ∈ A, G.w x = 1 ∧ ∑ y ∈ B, G.w y = 1 ∧ ∀ x ∈ A, ∀ y ∈ B, G.edge x y

variable {G}

lemma Full.symm {i j : Fin n} (h : Full G i j) : Full G j i :=
  ⟨h.1.symm, fun x hx hr ↦ (h.2 x hx hr.symm).imp id fun h y hy e ↦ (h y hy e).symm⟩

lemma Half.symm {i j : Fin n} (h : Half G i j) : Half G j i := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  exact ⟨B, A, h2, h1, h4, h3, fun x hx y hy ↦ G.sym (h5 y hy x hx)⟩

/-- Saturated, with all conflicts of a label in one row. -/
def Tight (G : System V n) : Prop := (∀ x, 0 < G.w x → G.load x = 1) ∧
  ∀ x y z, 0 < G.w x → 0 < G.w y → 0 < G.w z → G.edge x y → G.edge x z → G.row y = G.row z

open scoped Classical in
/-- The labels of row `i` with a conflict in row `j`. -/
noncomputable def U (G : System V n) (i j : Fin n) : Finset V :=
  univ.filter fun x ↦ G.row x = i ∧ 0 < G.w x ∧ ∃ y, 0 < G.w y ∧ G.row y = j ∧ G.edge x y

lemma mem_U {i j : Fin n} {x : V} : x ∈ U G i j ↔
    G.row x = i ∧ 0 < G.w x ∧ ∃ y, 0 < G.w y ∧ G.row y = j ∧ G.edge x y := by simp [U]

section
open scoped Classical

/-- A label of `U i j` sees exactly mass one of `U j i`. -/
lemma sum_U (h : Tight G) {i j : Fin n} {x : V} (hx : x ∈ U G i j) :
    ∑ y ∈ U G j i, (if G.edge x y then G.w y else 0) = 1 := by
  obtain ⟨h1, h2, z, hz, h3, h4⟩ := mem_U.mp hx
  rw [← h.1 x h2, System.load]
  refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
  rw [ite_eq_right_iff]
  intro e
  by_contra h0
  have hy0 := (G.pos y).lt_of_ne' h0
  exact hy (mem_U.mpr ⟨(h.2 x y z h2 hy0 hz e h4).trans h3, hy0, x, h2, h1, G.sym e⟩)

lemma mass_symm (h : Tight G) (i j : Fin n) :
    ∑ x ∈ U G i j, G.w x = ∑ x ∈ U G j i, G.w x := by
  have key (i j : Fin n) : ∑ x ∈ U G i j, G.w x =
      ∑ x ∈ U G i j, ∑ y ∈ U G j i, if G.edge x y then G.w x * G.w y else 0 := by
    refine sum_congr rfl fun x hx ↦ ?_
    simp only [← mul_ite_zero, ← mul_sum, sum_U h hx, mul_one]
  rw [key i j, key j i, sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, if_congr ⟨G.sym, G.sym⟩ rfl rfl]

lemma one_le (h : Tight G) {i j : Fin n} (hU : (U G i j).Nonempty) :
    1 ≤ ∑ x ∈ U G i j, G.w x := by
  obtain ⟨x, hx⟩ := hU
  rw [mass_symm h, ← sum_U h hx]
  refine sum_le_sum fun y _ ↦ ?_
  split_ifs
  exacts [le_rfl, G.pos y]

lemma sum_row (i : Fin n) : ∑ x with G.row x = i, G.w x = 2 := by
  rw [sum_filter, ← G.mass i]

lemma exists_partner (h : Tight G) {x : V} (hx : 0 < G.w x) : ∃ j, x ∈ U G (G.row x) j := by
  by_contra! hj
  have := h.1 x hx
  rw [System.load, sum_eq_zero fun y _ ↦ ?_] at this
  · norm_num at this
  · rw [ite_eq_right_iff]
    intro e
    by_contra h0
    exact hj (G.row y) (mem_U.mpr ⟨rfl, hx, y, (G.pos y).lt_of_ne' h0, rfl, e⟩)

lemma half_of (h : Tight G) {i j : Fin n} (h1 : ∑ x ∈ U G i j, G.w x = 1) : Half G i j := by
  refine ⟨U G i j, U G j i, fun x hx ↦ (mem_U.mp hx).1, fun x hx ↦ (mem_U.mp hx).1, h1,
    by rw [mass_symm h, h1], fun x hx y hy ↦ ?_⟩
  by_contra e
  have h2 := sum_U h hx
  have h3 : ∑ y ∈ U G j i, (if G.edge x y then G.w y else 0) < ∑ y ∈ U G j i, G.w y := by
    refine sum_lt_sum (fun y _ ↦ ?_) ⟨y, hy, ?_⟩
    · split_ifs
      exacts [le_rfl, G.pos y]
    · rw [ite_eq_right e]
      exact (mem_U.mp hy).2.1
  rw [h2, mass_symm h, h1] at h3
  exact lt_irrefl _ h3

/-- Every row belongs to a saturated pair or has two complete halves. -/
theorem Tight.split (h : Tight G) (i : Fin n) :
    (∃ j, Full G i j) ∨ ∃ j k, j ≠ k ∧ Half G i j ∧ Half G i k := by
  have hU (i j : Fin n) : U G i j ⊆ univ.filter (G.row · = i) := fun x hx ↦ by
    simpa using (mem_U.mp hx).1
  obtain ⟨x, hx, hr⟩ : ∃ x, 0 < G.w x ∧ G.row x = i := by
    by_contra! hx
    have := sum_row (G := G) i
    rw [sum_eq_zero fun x h ↦ ?_] at this
    · norm_num at this
    · by_contra h0
      exact hx x ((G.pos x).lt_of_ne' h0) (mem_filter.mp h).2
  obtain ⟨j, hj⟩ := exists_partner h hx
  rw [hr] at hj
  have m1 := one_le h ⟨x, hj⟩
  by_cases hk : ∃ k, j ≠ k ∧ (U G i k).Nonempty
  · obtain ⟨k, hjk, hk⟩ := hk
    have m2 := one_le h hk
    have hd : Disjoint (U G i j) (U G i k) := by
      rw [disjoint_left]
      intro y h1 h2
      obtain ⟨-, h3, z, hz, h4, h5⟩ := mem_U.mp h1
      obtain ⟨-, -, z', hz', h4', h5'⟩ := mem_U.mp h2
      exact hjk (by rw [← h4, ← h4', h.2 y z z' h3 hz hz' h5 h5'])
    have m3 : ∑ x ∈ U G i j, G.w x + ∑ x ∈ U G i k, G.w x ≤ 2 := by
      rw [← sum_union hd, ← sum_row (G := G) i]
      exact sum_le_sum_of_subset_of_nonneg (union_subset (hU i j) (hU i k)) fun x _ _ ↦ G.pos x
    exact .inr ⟨j, k, hjk, half_of h (by linarith), half_of h (by linarith)⟩
  · push Not at hk
    have hall (y : V) (hy : 0 < G.w y) (hyi : G.row y = i) : y ∈ U G i j := by
      obtain ⟨k, hyk⟩ := exists_partner h hy
      rw [hyi] at hyk
      by_cases hjk : j = k
      · rwa [hjk]
      · rw [hk k hjk] at hyk
        exact absurd hyk (notMem_empty y)
    have m2 : ∑ x ∈ U G j i, G.w x = 2 := by
      rw [← mass_symm h, ← sum_row (G := G) i]
      refine sum_subset (hU i j) fun y hy hy' ↦ ?_
      by_contra h0
      exact hy' (hall y ((G.pos y).lt_of_ne' h0) (mem_filter.mp hy).2)
    have hall' (y : V) (hy : 0 < G.w y) (hyj : G.row y = j) : y ∈ U G j i := by
      by_contra h0
      have := sum_lt_sum_of_subset (hU j i) (by simpa using hyj) h0 hy fun x _ _ ↦ G.pos x
      rw [m2, sum_row] at this
      exact lt_irrefl _ this
    have hij : i ≠ j := by
      obtain ⟨h1, -, z, -, h2, h3⟩ := mem_U.mp hj
      rw [← h1, ← h2]
      exact G.cross h3
    refine .inl ⟨j, hij, fun y hy hr ↦ ⟨h.1 y hy, fun z hz e ↦ ?_⟩⟩
    rcases hr with hr | hr
    · obtain ⟨-, -, z', hz', h2, h3⟩ := mem_U.mp (hall y hy hr)
      exact .inr ((h.2 y z z' hy hz hz' e h3).trans h2)
    · obtain ⟨-, -, z', hz', h2, h3⟩ := mem_U.mp (hall' y hy hr)
      exact .inl ((h.2 y z z' hy hz hz' e h3).trans h2)

/-- A label of a complete half has all its conflicts in the opposite half. -/
lemma half_load (hd : ∀ x, G.load x ≤ 1) {B : Finset V} (hB : ∑ y ∈ B, G.w y = 1) {x : V}
    (hx : ∀ y ∈ B, G.edge x y) : G.load x = 1 ∧ ∀ y, 0 < G.w y → G.edge x y → y ∈ B := by
  have h1 : ∑ y ∈ B, (if G.edge x y then G.w y else 0) = 1 := by
    rw [← hB]
    exact sum_congr rfl fun y hy ↦ ite_eq_left (hx y hy)
  have nn (y : V) : 0 ≤ if G.edge x y then G.w y else 0 := by
    split_ifs
    exacts [G.pos y, le_rfl]
  constructor
  · refine le_antisymm (hd x) ?_
    rw [← h1, System.load]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ nn y
  · intro y hy e
    by_contra h0
    have := sum_lt_sum_of_subset (f := fun y ↦ if G.edge x y then G.w y else 0) (subset_univ B)
      (mem_univ y) h0 (by simpa [e] using hy) fun y _ _ ↦ nn y
    rw [h1] at this
    exact absurd (hd x) (not_le.mpr this)

theorem tight_of_split (hd : ∀ x, G.load x ≤ 1)
    (h : ∀ i, (∃ j, Full G i j) ∨ ∃ j k, j ≠ k ∧ Half G i j ∧ Half G i k) : Tight G := by
  have key (x : V) (hx : 0 < G.w x) : G.load x = 1 ∧
      ∃ j, ∀ y, 0 < G.w y → G.edge x y → G.row y = j := by
    rcases h (G.row x) with ⟨j, h1, h2⟩ | ⟨j, k, hjk, h1, h2⟩
    · obtain ⟨h3, h4⟩ := h2 x hx (.inl rfl)
      exact ⟨h3, j, fun y hy e ↦ (h4 y hy e).resolve_left fun h ↦ G.cross e h.symm⟩
    · obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := h1
      obtain ⟨A', B', b1, b2, b3, b4, b5⟩ := h2
      have hxA : x ∈ A ∨ x ∈ A' := by
        by_contra! h0
        have hsub : A ∪ A' ⊆ univ.filter (G.row · = G.row x) := by
          intro y hy
          rcases mem_union.mp hy with hy | hy
          · simpa using a1 y hy
          · simpa using b1 y hy
        have h3 := sum_lt_sum_of_subset hsub (by simp) (by simpa using h0) hx fun y _ _ ↦ G.pos y
        have h4 := sum_union_inter (s₁ := A) (s₂ := A') (f := G.w)
        have h5 : ∑ y ∈ A ∩ A', G.w y = 0 := by
          refine sum_eq_zero fun y hy ↦ ?_
          obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
          exfalso
          obtain ⟨z, hz, hz0⟩ : ∃ z ∈ B, 0 < G.w z := by
            by_contra! h0
            rw [sum_eq_zero fun z hz ↦ le_antisymm (h0 z hz) (G.pos z)] at a4
            norm_num at a4
          have h6 := (half_load hd b4 (b5 y hy2)).2 z hz0 (a5 y hy1 z hz)
          exact hjk (by rw [← a2 z hz, b2 z h6])
        rw [sum_row] at h3
        linarith
      rcases hxA with hxA | hxA
      · obtain ⟨h3, h4⟩ := half_load hd a4 (a5 x hxA)
        exact ⟨h3, j, fun y hy e ↦ a2 y (h4 y hy e)⟩
      · obtain ⟨h3, h4⟩ := half_load hd b4 (b5 x hxA)
        exact ⟨h3, k, fun y hy e ↦ b2 y (h4 y hy e)⟩
  refine ⟨fun x hx ↦ (key x hx).1, fun x y z hx hy hz e f ↦ ?_⟩
  obtain ⟨-, j, hj⟩ := key x hx
  rw [hj y hy e, hj z hz f]

end

/-- **Equality for three rows, structure.** Each row belongs to a saturated pair of rows, or consists
of two halves that are in complete conflict with halves of two other rows. -/
theorem three_eq_iff_split [DecidableEq V] (hn : 3 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    G.T 3 = ringValue n 3 ↔
      ∀ i, (∃ j, Full G i j) ∨ ∃ j k, j ≠ k ∧ Half G i j ∧ Half G i k :=
  (three_eq_iff hn hd).trans ⟨Tight.split, tight_of_split hd⟩

end Ring
