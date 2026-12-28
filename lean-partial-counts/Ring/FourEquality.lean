import Ring.FourRows

/-! # Equality for four rows -/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} {G : System V n}

/-! ### An upper bound without error if `S = 0` -/

lemma common_term : quad G (fun x y _ u ↦ adj G x u * adj G y u * dif G x y) = 2 * n * S G := by
  rw [← quad_34, quad_congr (g := fun x y z _ ↦ (adj G x z * adj G y z * dif G x y) * 1)
    fun x y z u ↦ (mul_one _).symm, quad_last]
  have h : tri G (fun x y z ↦ adj G x z * adj G y z * dif G x y) = S G := by
    refine (tri_congr fun x y z ↦ ?_).trans
      (tri_z fun x y z ↦ adj G x y * adj G x z * (1 - same G y z))
    rw [adj_symm z x, adj_symm z y, dif]
  simp only [mul_one, G.total]
  rw [← h, tri, tri]
  simp only [mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring

lemma com3_le (x y z : V) : com G x y * com G x z * com G y z ≤ dif G x y ∧
    com G x y * com G x z * com G y z ≤ dif G x z ∧
    com G x y * com G x z * com G y z ≤ dif G y z := by
  classical
  have h1 := fun h : G.edge x y ↦ G.cross h
  have h2 := fun h : G.edge x z ↦ G.cross h
  have h3 := fun h : G.edge y z ↦ G.cross h
  by_cases a : G.row x = G.row y <;> by_cases b : G.row x = G.row z <;>
    by_cases c : G.row y = G.row z <;> by_cases d : G.edge x y <;> by_cases e : G.edge x z <;>
    by_cases f : G.edge y z <;> simp_all [com, dif, same, adj]

lemma four_high [DecidableEq V] :
    24 * G.T 4 ≤ (2 * n - 6) * (6 * G.T 3) - 3 * L G + 6 * n * S G := by
  have c2 : quad G (fun x _ z u ↦ adj G x u * adj G z u * dif G x z) = 2 * n * S G := by
    rw [← common_term, ← quad_23]
  have c3 : quad G (fun _ y z u ↦ adj G y u * adj G z u * dif G y z) = 2 * n * S G := by
    rw [← c2, ← quad_12]
  have key : 24 * G.T 4 ≤ quad G fun x y z u ↦
      com G x y * com G x z * com G y z * (dif G x u * dif G y u * dif G z u)
      - com G x y * com G x z * com G y z * (adj G x u * (dif G y u * dif G z u))
      - com G x y * com G x z * com G y z * (adj G y u * (dif G x u * dif G z u))
      - com G x y * com G x z * com G y z * (adj G z u * (dif G x u * dif G y u))
      + adj G x u * adj G y u * dif G x y + adj G x u * adj G z u * dif G x z
      + adj G y u * adj G z u * dif G y z := by
    rw [ordered_four]
    refine quad_mono fun x y z u ↦ ?_
    have hD : 0 ≤ dif G x u * dif G y u * dif G z u :=
      mul_nonneg (mul_nonneg (dif_nonneg _ _) (dif_nonneg _ _)) (dif_nonneg _ _)
    have hD' : dif G x u * dif G y u * dif G z u ≤ 1 := by
      unfold dif same; split_ifs <;> norm_num
    have h := mul_le_mul_of_nonneg_left (three_high (adj_cases (G := G) x u)
      (adj_cases (G := G) y u) (adj_cases (G := G) z u))
      (mul_nonneg (com3_nonneg (G := G) x y z) hD)
    obtain ⟨k1, k2, k3⟩ := com3_le (G := G) x y z
    have b (a c e : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
        (he : com G x y * com G x z * com G y z ≤ e) :
        com G x y * com G x z * com G y z * (dif G x u * dif G y u * dif G z u) * (a * c) ≤
          a * c * e := by
      have h1 := mul_le_mul_of_nonneg_left hD' (com3_nonneg (G := G) x y z)
      have := mul_le_mul_of_nonneg_right ((h1.trans_eq (mul_one _)).trans he)
        (mul_nonneg ha hc)
      linarith
    have b1 := b _ _ _ (adj_nonneg (G := G) x u) (adj_nonneg (G := G) y u) k1
    have b2 := b _ _ _ (adj_nonneg (G := G) x u) (adj_nonneg (G := G) z u) k2
    have b3 := b _ _ _ (adj_nonneg (G := G) y u) (adj_nonneg (G := G) z u) k3
    rw [com_eq x u, com_eq y u, com_eq z u]
    linear_combination h + b1 + b2 + b3 - com G x y * com G x z * com G y z *
      (dif G y u * dif G z u * adj_dif (G := G) x u + dif G x u * dif G z u * adj_dif (G := G) y u +
        dif G x u * dif G y u * adj_dif (G := G) z u)
  simp only [quad_add, quad_sub] at key
  rw [quad_free, L_y, L_z, common_term, c2, c3, ← L] at key
  linarith

/-! ### Pairs of rows in a tight system -/

section
open scoped Classical

lemma pairSq_eq (h : Tight G) : pairSq G =
    ∑ x, ∑ u, G.w x * (G.w u * adj G x u) * ∑ y ∈ U G (G.row x) (G.row u), G.w y := by
  have e : pairSq G = ∑ x, ∑ u, G.w x * (G.w u * adj G x u) *
      ∑ y, G.w y * (same G x y * ∑ z, G.w z * (adj G y z * same G z u)) := by
    rw [pairSq, ← quad_34, ← quad_23]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ ?_
    simp only [mul_sum]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring
  rw [e]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [← sum_subset (subset_univ (U G (G.row x) (G.row u))) fun y _ hy ↦ ?_]
  · refine sum_congr rfl fun y hy ↦ ?_
    obtain ⟨h1, h2, t, ht, h3, h4⟩ := mem_U.mp hy
    have : ∑ z, G.w z * (adj G y z * same G z u) = 1 := by
      rw [← h.1 y h2, ← sum_adj]
      refine sum_congr rfl fun z _ ↦ ?_
      rcases (G.pos z).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      by_cases e : G.edge y z
      · simp [adj, same, e, (h.2 y z t h2 h0 ht e h4).trans h3]
      · simp [adj, e]
    rw [this, same, h1, ite_eq_left rfl]
    ring
  · rcases (G.pos y).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    by_cases hr : G.row x = G.row y
    swap
    · simp [same, hr]
    rw [sum_eq_zero, mul_zero, mul_zero]
    intro z _
    rcases (G.pos z).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
    by_cases e : G.edge y z
    swap
    · simp [adj, e]
    by_cases hr' : G.row z = G.row u
    · exact absurd (mem_U.mpr ⟨hr.symm, h0, z, h1, hr', e⟩) hy
    · simp [same, hr']

lemma mem_edge {x u : V} (hx : 0 < G.w x) (hu : 0 < G.w u) (e : G.edge x u) :
    x ∈ U G (G.row x) (G.row u) := mem_U.mpr ⟨rfl, hx, u, hu, rfl, e⟩

lemma sum_pairs : ∑ x, ∑ u, G.w x * (G.w u * adj G x u) = G.E := by
  rw [← sum_load]
  exact sum_congr rfl fun x _ ↦ by rw [← mul_sum, sum_adj]

lemma disjoint_U (h : Tight G) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (U G i j) (U G i k) := by
  rw [disjoint_left]
  intro y h1 h2
  obtain ⟨-, h3, z, hz, h4, h5⟩ := mem_U.mp h1
  obtain ⟨-, -, z', hz', h4', h5'⟩ := mem_U.mp h2
  exact hjk (by rw [← h4, ← h4', h.2 y z z' h3 hz hz' h5 h5'])

lemma two_U (h : Tight G) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    ∑ x ∈ U G i j, G.w x + ∑ x ∈ U G i k, G.w x ≤ 2 := by
  rw [← sum_union (disjoint_U h i hjk), ← sum_row (G := G) i]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ G.pos x
  rcases mem_union.mp hx with hx | hx <;> simpa using (mem_U.mp hx).1

lemma half_nonempty {i j : Fin n} (h : Half G i j) : (U G i j).Nonempty := by
  obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := h
  have ex {C : Finset V} (hC : ∑ x ∈ C, G.w x = 1) : ∃ x ∈ C, 0 < G.w x := by
    by_contra! h0
    rw [sum_eq_zero fun z hz ↦ le_antisymm (h0 z hz) (G.pos z)] at hC
    norm_num at hC
  obtain ⟨x, hx, hx0⟩ := ex a3
  obtain ⟨y, hy, hy0⟩ := ex a4
  exact ⟨x, mem_U.mpr ⟨a1 x hx, hx0, y, hy0, a2 y hy, a5 x hx y hy⟩⟩

/-- All pairs of rows have conflict mass zero or one. -/
lemma pairSq_split (h : Tight G) (hs : ∀ i, ∃ j k, j ≠ k ∧ Half G i j ∧ Half G i k) :
    pairSq G = G.E := by
  rw [pairSq_eq h, ← sum_pairs]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ ?_
  rcases (G.pos x).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  rcases (G.pos u).eq_or_lt with h1 | h1
  · rw [← h1]; ring
  by_cases e : G.edge x u
  swap
  · simp [adj, e]
  have m1 := one_le h ⟨x, mem_edge h0 h1 e⟩
  obtain ⟨j, k, hjk, h2, h3⟩ := hs (G.row x)
  have m2 : ∃ l, G.row u ≠ l ∧ 1 ≤ ∑ y ∈ U G (G.row x) l, G.w y := by
    by_cases hj : G.row u = j
    · exact ⟨k, by rwa [hj], one_le h (half_nonempty h3)⟩
    · exact ⟨j, hj, one_le h (half_nonempty h2)⟩
  obtain ⟨l, hl, m2⟩ := m2
  have m3 := two_U h (G.row x) hl
  rw [show ∑ y ∈ U G (G.row x) (G.row u), G.w y = 1 by linarith, mul_one]

/-- If all pairs of rows have conflict mass at most one then there is no saturated pair. -/
lemma split_of_pairSq (h : Tight G) (hp : pairSq G ≤ G.E) (i : Fin n) :
    ∃ j k, j ≠ k ∧ Half G i j ∧ Half G i k := by
  rcases h.split i with ⟨j, hj⟩ | h1
  swap
  · exact h1
  exfalso
  have nn (x u : V) : G.w x * (G.w u * adj G x u) ≤
      G.w x * (G.w u * adj G x u) * ∑ y ∈ U G (G.row x) (G.row u), G.w y := by
    have n0 : 0 ≤ G.w x * (G.w u * adj G x u) :=
      mul_nonneg (G.pos x) (mul_nonneg (G.pos u) (adj_nonneg _ _))
    rcases n0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    have hx : 0 < G.w x := (G.pos x).lt_of_ne' fun e ↦ by simp [e] at h0
    have hu : 0 < G.w u := (G.pos u).lt_of_ne' fun e ↦ by simp [e] at h0
    have e : G.edge x u := by
      by_contra e
      simp [adj, e] at h0
    exact le_mul_of_one_le_right n0 (one_le h ⟨x, mem_edge hx hu e⟩)
  obtain ⟨x, hx, hr⟩ : ∃ x, 0 < G.w x ∧ G.row x = i := by
    by_contra! hx
    have := sum_row (G := G) i
    rw [sum_eq_zero fun x h ↦ ?_] at this
    · norm_num at this
    · by_contra h0
      exact hx x ((G.pos x).lt_of_ne' h0) (mem_filter.mp h).2
  have all (y : V) (hy : 0 < G.w y) (hyi : G.row y = i) : y ∈ U G i j := by
    obtain ⟨k, hk⟩ := exists_partner h hy
    obtain ⟨-, -, u, hu, h2, e⟩ := mem_U.mp hk
    have := (hj.2 y hy (.inl hyi)).2 u hu e
    exact mem_U.mpr ⟨hyi, hy, u, hu,
      this.resolve_left fun h ↦ G.cross e (hyi.trans h.symm), e⟩
  have two : ∑ y ∈ U G i j, G.w y = 2 := by
    rw [← sum_row (G := G) i]
    refine sum_subset (fun y hy ↦ by simpa using (mem_U.mp hy).1) fun y hy hy' ↦ ?_
    by_contra h0
    exact hy' (all y ((G.pos y).lt_of_ne' h0) (mem_filter.mp hy).2)
  obtain ⟨-, -, u, hu, h2, e⟩ := mem_U.mp (all x hx hr)
  have lt : ∑ x, ∑ u, G.w x * (G.w u * adj G x u) < pairSq G := by
    rw [pairSq_eq h]
    refine sum_lt_sum (fun x _ ↦ sum_le_sum fun u _ ↦ nn x u) ⟨x, mem_univ x,
      sum_lt_sum (fun u _ ↦ nn x u) ⟨u, mem_univ u, ?_⟩⟩
    rw [hr, h2, two, adj, ite_eq_left e, mul_one]
    linarith [mul_pos hx hu]
  rw [sum_pairs] at lt
  exact lt_irrefl _ (lt.trans_le hp)

lemma E_tight (h : Tight G) : G.E = 2 * n := by
  rw [← G.total, ← sum_load]
  refine sum_congr rfl fun x _ ↦ ?_
  rcases (G.pos x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · rw [h.1 x h0, mul_one]

lemma rowSq_tight (h : Tight G) : rowSq G = 4 * n := by
  have e (x y : V) : G.w y * same G x y * G.load y = G.w y * same G x y := by
    rcases (G.pos y).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · rw [h.1 y h0, mul_one]
  rw [rowSq_eq]
  simp only [e, sum_same]
  rw [← sum_mul, sum_load, E_tight h]
  ring

end

/-- **Equality for four rows.** Every row consists of two halves in complete conflict with halves of two
different rows. So the system is a union of split rings with at least three rows each. -/
theorem four_eq_iff_split [DecidableEq V] (hn : 5 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    G.T 4 = ringValue n 4 ↔ ∀ i, ∃ j k, j ≠ k ∧ Half G i j ∧ Half G i k := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Mt_eq (G := G)
  have h3 := T_three (G := G)
  have h4 := value_four (n := n) (by omega)
  have h5 := triangles_le (G := G)
  have h6 := triangles_nonneg (G := G)
  constructor
  · intro h
    have g1 := four_gain hn hd
    have g2 : 0 ≤ (2 * n - G.E) * (((n : ℝ) - 2) * (n - 3) - n / 2 + 1 / 4) :=
      mul_nonneg (by linarith [E_le hd]) (by nlinarith)
    have g3 : 0 ≤ (16 * (n : ℝ) - 69) / 24 * S G := mul_nonneg (by linarith) (h6.trans h5)
    have hS : S G = 0 := by
      have : (16 * (n : ℝ) - 69) / 24 * S G = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by intro e; linarith)
    have hE : G.E = 2 * n := by
      have : (2 * n - G.E) * (((n : ℝ) - 2) * (n - 3) - n / 2 + 1 / 4) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right (by intro e; nlinarith)
      linarith
    have ht : Tight G := ⟨(E_eq_iff hd).mp hE, S_eq_zero_iff.mp hS⟩
    refine split_of_pairSq ht ?_
    have k1 := four_low (G := G)
    have k2 := L_high hd
    have k3 := rowSq_tight ht
    have hT : triangles G = 0 := by linarith
    rw [hT, hS, hE] at h3
    rw [h3, h] at k1
    rw [hS, hE] at k2
    rw [k3, hE] at h2
    rw [hE]
    linarith
  · intro hs
    have ht : Tight G := tight_of_split hd fun i ↦ .inr (hs i)
    have hS : S G = 0 := S_eq_zero_iff.mpr ht.2
    have hE := E_tight ht
    refine le_antisymm ?_ (four hn hd)
    have k1 := four_high (G := G)
    have k2 := L_low (G := G)
    have hT : triangles G = 0 := by linarith
    rw [hT, hS, hE] at h3
    rw [h3, hS] at k1
    rw [hS, hE] at k2
    rw [rowSq_tight ht, pairSq_split ht hs, hE] at h2
    linarith

/-- The same criterion without halves: loads are one, each label has all its conflicts in one row, and no
row has all its conflicts with a single row. -/
theorem four_eq_iff [DecidableEq V] (hn : 5 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    G.T 4 = ringValue n 4 ↔ Tight G ∧
      ∀ i j, ∃ x y, 0 < G.w x ∧ 0 < G.w y ∧ G.row x = i ∧ G.edge x y ∧ G.row y ≠ j := by
  rw [four_eq_iff_split hn hd]
  constructor
  · refine fun h ↦ ⟨tight_of_split hd fun i ↦ .inr (h i), fun i j ↦ ?_⟩
    obtain ⟨k, l, hkl, h1, h2⟩ := h i
    have : ∃ m, m ≠ j ∧ Half G i m := by
      by_cases e : k = j
      · exact ⟨l, fun e' ↦ hkl (e.trans e'.symm), h2⟩
      · exact ⟨k, e, h1⟩
    obtain ⟨m, hm, h3⟩ := this
    obtain ⟨x, hx⟩ := half_nonempty h3
    obtain ⟨a, b, y, hy, c, e⟩ := mem_U.mp hx
    exact ⟨x, y, b, hy, a, e, by rwa [c]⟩
  · rintro ⟨h1, h2⟩ i
    rcases h1.split i with ⟨j, hj⟩ | h3
    · obtain ⟨x, y, hx, hy, hr, e, hne⟩ := h2 i j
      rcases (hj.2 x hx (.inl hr)).2 y hy e with h | h
      · exact absurd (hr.trans h.symm) (G.cross e)
      · exact absurd h hne
    · exact h3

end Ring
