module

public import Definitions
public import TwoInequalities.Equality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The systems with equality for four rows

They are a ring of four rows, two pairs of rows with link mass `2`, and a ring of three rows with a
row without conflicts.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel Function
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-! ### From the link masses to a ring -/

omit [Fintype R] in
theorem link_ne_zero (hm : ∀ v, 0 ≤ m v) {u v : Σ r, L r} (hu : 0 < m u) (hv : 0 < m v)
    (hne : v.1 ≠ u.1) (hadj : G.Adj u v) : link G m u.1 v.1 ≠ 0 := by
  have h0 : ∀ a a', 0 ≤ m ⟨u.1, a⟩ * (conflict G ⟨u.1, a⟩ ⟨v.1, a'⟩ * m ⟨v.1, a'⟩) := fun a a' ↦
    mul_nonneg (hm _) (mul_nonneg (conflict_nonneg _ _) (hm _))
  have h1 : 0 < m u * (conflict G u v * m v) := by
    rw [conflict, ite_eq_left ⟨hne, hadj⟩, one_mul]
    exact mul_pos hu hv
  exact (h1.trans_le ((single_le_sum (fun a' _ ↦ h0 u.2 a') (mem_univ v.2)).trans
    (single_le_sum (fun a _ ↦ sum_nonneg fun a' _ ↦ h0 a a') (mem_univ u.2)))).ne'

/-- In a row whose link masses have sum `2`, every label of positive mass has partners of mass `1`. -/
theorem load_eq_one (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {v : Σ r, L r} (hb : ∑ c, link G m v.1 c = 2)
    (hv : 0 < m v) : ∑ u, conflict G v u * m u = 1 := by
  have h2 : ∑ a, m ⟨v.1, a⟩ * (1 - ∑ u, conflict G ⟨v.1, a⟩ u * m u) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, rows]
    rw [← hb]
    simp only [link]
    rw [sum_comm, sub_eq_zero]
    simp only [Fintype.sum_sigma, mul_sum]
  have h3 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hm _)
    (sub_nonneg.mpr (load ⟨v.1, a⟩))).mp h2 v.2 (mem_univ _)
  linarith [(mul_eq_zero.mp h3).resolve_left hv.ne']

theorem exists_partner (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {v : Σ r, L r} (hb : ∑ c, link G m v.1 c = 2)
    (hv : 0 < m v) : ∃ u, u.1 ≠ v.1 ∧ (support G m).Adj v u := by
  have h : ∑ u, conflict G v u * m u ≠ 0 := by
    rw [load_eq_one hm rows load hb hv]
    exact one_ne_zero
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := adj_of_conflict_ne_zero (left_ne_zero_of_mul hu)
  exact ⟨u, h1, h2, hv.ne', right_ne_zero_of_mul hu⟩

/-- Rows in a cycle with link masses `1` between neighbours are a ring. -/
theorem isRing_of_links (one : OnePartnerRow (support G m)) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (sums : ∀ b, ∑ c, link G m b c = 0 ∨ ∑ c, link G m b c = 2) {n : ℕ} {r : ZMod (n + 3) → R}
    (hr : Injective r) (next : ∀ k, link G m (r k) (r (k + 1)) = 1) : IsRing G m r := by
  have : Fact (1 < n + 3) := ⟨by lia⟩
  have h0 := link_nonneg (G := G) hm
  have two_ne : (2 : ZMod (n + 3)) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h
    rw [ZMod.val_zero, show (2 : ZMod (n + 3)) = ((2 : ℕ) : ZMod (n + 3)) by norm_cast,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by lia)] at this
    lia
  have prev : ∀ k, link G m (r k) (r (k - 1)) = 1 := fun k ↦ by
    rw [link_symm]
    simpa using next (k - 1)
  have hne : ∀ k, r (k + 1) ≠ r (k - 1) := fun k h ↦ two_ne (by linear_combination hr h)
  have hsum : ∀ k, ∑ c, link G m (r k) c = 2 := fun k ↦ (sums _).resolve_left fun h ↦ by
    have := (sum_eq_zero_iff_of_nonneg fun c _ ↦ h0 (r k) c).mp h _ (mem_univ (r (k + 1)))
    linarith [next k]
  -- A row of the ring has links to its two neighbours only.
  have far : ∀ k c, link G m (r k) c ≠ 0 → c = r (k + 1) ∨ c = r (k - 1) := by
    intro k c hc
    by_contra! h
    have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ {c, r (k + 1), r (k - 1)})
      fun d _ _ ↦ h0 (r k) d
    rw [sum_insert (by simp [h.1, h.2]), sum_pair (hne k), hsum k, next k, prev k] at h1
    exact hc (le_antisymm (by linarith) (h0 _ _))
  have adj : ∀ {u v : Σ r, L r}, 0 < m u → 0 < m v → G.Adj u v → (support G m).Adj u v :=
    fun hu hv h ↦ ⟨h, hu.ne', hv.ne'⟩
  have self_ne : ∀ k, r (k + 1) ≠ r k := fun k h ↦ one_ne_zero (by linear_combination hr h)
  have self_ne' : ∀ k, r (k - 1) ≠ r k := fun k h ↦ one_ne_zero (by linear_combination -hr h)
  -- The first half of a row has its partners in the row before.
  obtain ⟨first, hfirst⟩ : ∃ s : Set (Σ r, L r), s =
      {v | ∃ k, v.1 = r k ∧ ∃ a, (support G m).Adj v ⟨r (k - 1), a⟩} := ⟨_, rfl⟩
  have mem_first : ∀ k (v : Σ r, L r), v.1 = r k →
      (v ∈ first ↔ ∃ a, (support G m).Adj v ⟨r (k - 1), a⟩) := fun k v hv ↦ by
    rw [hfirst]
    exact ⟨fun ⟨j, hj, h⟩ ↦ hr (hj.symm.trans hv) ▸ h, fun h ↦ ⟨k, hv, h⟩⟩
  have not_both : ∀ k (u : Σ r, L r) a a', u.1 = r k → (support G m).Adj u ⟨r (k + 1), a⟩ →
      ¬ (support G m).Adj u ⟨r (k - 1), a'⟩ := fun k u a a' hu h h' ↦
    hne k (one u _ _ h h' (hu ▸ self_ne k) (hu ▸ self_ne' k))
  -- A label of the second half is in conflict with all of the first half of the next row.
  have complete : ∀ k (u v : Σ r, L r), u.1 = r k → v.1 = r (k + 1) → 0 < m u → u ∉ first →
      v ∈ first → G.Adj u v := by
    rintro k ⟨_, a⟩ ⟨_, a'⟩ rfl rfl hu hu1 hv1
    have hb := (mem_first (k + 1) _ rfl).mp hv1
    rw [add_sub_cancel_right] at hb
    obtain ⟨b, hb⟩ := hb
    have h1 : ∃ c, (support G m).Adj ⟨r k, a⟩ ⟨r (k + 1), c⟩ := by
      have h2 := exists_partner hm rows load (hsum k) hu
      obtain ⟨w, hw, hadj⟩ := h2
      obtain ⟨d, c⟩ := w
      have h3 := link_ne_zero hm hu ((hm _).lt_of_ne' hadj.2.2) hw hadj.1
      rcases far k d h3 with rfl | rfl
      · exact ⟨c, hadj⟩
      · exact absurd ((mem_first k _ rfl).mpr ⟨c, hadj⟩) hu1
    obtain ⟨c, hc⟩ := h1
    exact (links_of_equality one hm rows load sums (r k) (r (k + 1))).2 (next k) a a' b c hc hb.symm
  refine ⟨first, fun k ↦ ?_, fun k u v hu hvu hu0 hv0 ↦ ⟨fun hadj ↦ ?_, ?_⟩⟩
  · rw [← prev k, (parts_of_sum_eq_two one hm rows load (hsum k) (r (k - 1))).1, part, sum_filter]
    refine sum_congr rfl fun a _ ↦ if_congr ?_ rfl rfl
    rw [mem_first k _ rfl]
    simp [self_ne' k]
  · have h1 := adj hu0 hv0 hadj
    obtain ⟨b, a⟩ := u
    obtain ⟨c, a'⟩ := v
    obtain rfl : b = r k := hu
    rcases far k c (link_ne_zero hm hu0 hv0 hvu hadj) with rfl | rfl
    · refine Or.inl ⟨fun h ↦ ?_, rfl, (mem_first (k + 1) _ rfl).mpr ?_⟩
      · obtain ⟨d, hd⟩ := (mem_first k _ rfl).mp h
        exact not_both k _ _ _ rfl h1 hd
      · rw [add_sub_cancel_right]
        exact ⟨a, h1.symm⟩
    · refine Or.inr ⟨(mem_first k _ rfl).mpr ⟨a', h1⟩, rfl, fun h ↦ ?_⟩
      obtain ⟨d, hd⟩ := (mem_first (k - 1) _ rfl).mp h
      have h2 : ∃ a, (support G m).Adj ⟨r (k - 1), a'⟩ ⟨r (k - 1 + 1), a⟩ := by
        rw [sub_add_cancel]
        exact ⟨a, h1.symm⟩
      obtain ⟨a, h2⟩ := h2
      exact not_both (k - 1) _ _ _ rfl h2 hd
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact complete k u v hu h2 hu0 h1 h3
    · exact (complete (k - 1) v u h2 (by rw [hu, sub_add_cancel]) hv0 h3 h1).symm

/-! ### From a ring to equality -/

/-- The partners of a label in a ring are in one row and have mass `1`. -/
theorem partners_of_isRing (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (hm : ∀ v, 0 ≤ m v) {n : ℕ}
    {r : ZMod (n + 3) → R} (hr : Injective r) (ring : IsRing G m r) {u : Σ r, L r} {k : ZMod (n + 3)}
    (hu : u.1 = r k) (hu0 : 0 < m u) : ∃ c, (∀ v, (support G m).Adj u v → v.1 ≠ u.1 → v.1 = c) ∧
      ∑ v, conflict G u v * m v = 1 := by
  have : Fact (1 < n + 3) := ⟨by lia⟩
  obtain ⟨first, half, adj⟩ := ring
  have half' : ∀ k, ∑ a with ⟨r k, a⟩ ∉ first, m ⟨r k, a⟩ = 1 := fun k ↦ by
    have := sum_filter_add_sum_filter_not univ (fun a ↦ (⟨r k, a⟩ : Σ r, L r) ∈ first)
      fun a ↦ m ⟨r k, a⟩
    linarith [half k, rows (r k)]
  -- The partners are the labels of one row with the property `p`.
  have key : ∀ (c : R) (p : (Σ r, L r) → Prop), c ≠ u.1 →
      (∀ v, v.1 ≠ u.1 → 0 < m v → (G.Adj u v ↔ v.1 = c ∧ p v)) →
      ∑ a with p ⟨c, a⟩, m ⟨c, a⟩ = 1 → ∃ c, (∀ v, (support G m).Adj u v → v.1 ≠ u.1 → v.1 = c) ∧
        ∑ v, conflict G u v * m v = 1 := by
    intro c p hc h hp
    have h1 : ∀ v : Σ r, L r, conflict G u v * m v = if v.1 = c ∧ p v then m v else 0 := by
      intro v
      rcases (hm v).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [conflict, ite_mul, one_mul, zero_mul]
        refine if_congr ⟨fun h2 ↦ (h v h2.1 h0).mp h2.2, fun h2 ↦ ?_⟩ rfl rfl
        have h3 : v.1 ≠ u.1 := h2.1 ▸ hc
        exact ⟨h3, (h v h3 h0).mpr h2⟩
    refine ⟨c, fun v hv hvu ↦ ((h v hvu ((hm v).lt_of_ne' hv.2.2)).mp hv.1).1, ?_⟩
    simp only [h1]
    rw [Fintype.sum_sigma, sum_eq_single c (fun d _ hd ↦ by simp [hd]) (by simp), ← hp, sum_filter]
    simp
  by_cases h : u ∈ first
  · refine key (r (k - 1)) (· ∉ first) ?_ (fun v hv hv0 ↦ ?_) (by convert half' (k - 1))
    · exact fun h' ↦ one_ne_zero (by linear_combination -hr (h'.trans hu))
    · rw [adj k u v hu hv hu0 hv0]
      tauto
  · refine key (r (k + 1)) (· ∈ first) ?_ (fun v hv hv0 ↦ ?_) (half _)
    · exact fun h' ↦ one_ne_zero (by linear_combination hr (h'.trans hu))
    · rw [adj k u v hu hv hu0 hv0]
      tauto

theorem sum_link_of_isRing (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (hm : ∀ v, 0 ≤ m v) {n : ℕ}
    {r : ZMod (n + 3) → R} (hr : Injective r) (ring : IsRing G m r) (k : ZMod (n + 3)) :
    ∑ c, link G m (r k) c = 2 := by
  simp only [link]
  rw [sum_comm, ← rows (r k)]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [← mul_sum]
  rcases (hm ⟨r k, a⟩).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · obtain ⟨-, -, h1⟩ := partners_of_isRing rows hm hr ring rfl h
    rw [Fintype.sum_sigma] at h1
    rw [h1, mul_one]

/-! ### Four rows -/

/-- Two different link masses at a row that has a link of mass `2`. -/
theorem link_eq_zero_of_eq_two (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {a b c : R} (h : link G m a b = 2) (hbc : c ≠ b) :
    link G m a c = 0 := by
  have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ {c, b})
    fun d _ _ ↦ link_nonneg (G := G) hm a d
  rw [sum_pair hbc, h] at h1
  linarith [sum_link_le (G := G) hm rows load a, link_nonneg (G := G) hm a c]

theorem systems_of_equality (hR : Fintype.card R = 4) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (one : OnePartnerRow (support G m)) {a : R}
    (ha : ∑ c, link G m a c = 0 ∨ ∑ c, link G m a c = 2)
    (others : ∀ b, b ≠ a → ∑ c, link G m b c = 2) :
    (∃ r : ZMod 4 → R, Injective r ∧ IsRing G m r) ∨
      (∃ a b c d, [a, b, c, d].Nodup ∧ link G m a b = 2 ∧ link G m c d = 2) ∨
      ∃ r : ZMod 3 → R, Injective r ∧ IsRing G m r ∧ ∃ d, (∀ k, r k ≠ d) ∧
        ∀ u v, u.1 = d → v.1 ≠ d → 0 < m u → 0 < m v → ¬ G.Adj u v := by
  have sums : ∀ b, ∑ c, link G m b c = 0 ∨ ∑ c, link G m b c = 2 := fun b ↦ by
    by_cases h : b = a
    exacts [h ▸ ha, Or.inr (others b h)]
  have hcard : #(univ.erase a) = 3 := by rw [card_erase_of_mem (mem_univ a), card_univ, hR]
  obtain ⟨b, c, d, hbc, hbd, hcd, hu⟩ := card_eq_three.mp hcard
  have hne : ∀ r ∈ ({b, c, d} : Finset R), a ≠ r := fun r hr ↦ (ne_of_mem_erase (hu ▸ hr)).symm
  have hab := hne b (by simp)
  have hac := hne c (by simp)
  have had := hne d (by simp)
  have hsum : ∀ f : R → ℝ, ∑ r, f r = f a + (f b + (f c + f d)) := fun f ↦ by
    rw [← add_sum_erase _ _ (mem_univ a), hu, sum_insert (by simp [hbc, hbd]), sum_pair hcd]
  have hb := others b hab.symm
  have hc := others c hac.symm
  have hd := others d had.symm
  have val := fun x y ↦ (links_of_equality one hm rows load sums x y).1
  have vb := val a b
  have vc := val a c
  have vd := val a d
  have ring4 : ∀ {p q s t : R}, p ≠ q → p ≠ s → p ≠ t → q ≠ s → q ≠ t → s ≠ t →
      link G m p q = 1 → link G m q s = 1 → link G m s t = 1 → link G m t p = 1 →
        ∃ r : ZMod 4 → R, Injective r ∧ IsRing G m r := by
    intro p q s t h1 h2 h3 h4 h5 h6 l1 l2 l3 l4
    have hr : Injective (![p, q, s, t] : Fin 4 → R) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    refine ⟨(![p, q, s, t] : Fin 4 → R), hr, isRing_of_links (n := 1) one hm rows load sums hr
      fun k ↦ ?_⟩
    fin_cases k
    exacts [l1, l2, l3, l4]
  rw [hsum] at ha hb hc hd
  simp only [link_self, link_symm (G := G) b a, link_symm (G := G) c a, link_symm (G := G) d a,
    link_symm (G := G) c b, link_symm (G := G) d b, link_symm (G := G) d c] at ha hb hc hd
  rcases ha with ha | ha
  · -- The row `a` has no links.
    right; right
    have h0 := link_nonneg (G := G) hm a
    have hr : Injective (![b, c, d] : Fin 3 → R) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have h1 : link G m a b = 0 := by linarith [h0 b, h0 c, h0 d]
    have h2 : link G m a c = 0 := by linarith [h0 b, h0 c, h0 d]
    have h3 : link G m a d = 0 := by linarith [h0 b, h0 c, h0 d]
    refine ⟨(![b, c, d] : Fin 3 → R), hr, isRing_of_links (n := 0) one hm rows load sums hr
      fun k ↦ ?_, a, fun k ↦ ?_, fun u v hu hv hu0 hv0 hadj ↦ ?_⟩
    · fin_cases k
      · change link G m b c = 1
        linarith
      · change link G m c d = 1
        linarith
      · change link G m d b = 1
        rw [link_symm]
        linarith
    · fin_cases k
      exacts [hab.symm, hac.symm, had.symm]
    · have h4 := link_ne_zero hm hu0 hv0 (hu ▸ hv) hadj
      have h5 := (sum_eq_zero_iff_of_nonneg fun r (_ : r ∈ univ) ↦ h0 r).mp
        (by rw [hsum, link_self]; linarith) v.1 (mem_univ _)
      exact h4 (hu ▸ h5)
  · have nodup : ∀ {p q s t : R}, p ≠ q → p ≠ s → p ≠ t → q ≠ s → q ≠ t → s ≠ t →
        [p, q, s, t].Nodup := fun h1 h2 h3 h4 h5 h6 ↦ by simp [h1, h2, h3, h4, h5, h6]
    rcases vb with vb | vb | vb <;> rcases vc with vc | vc | vc <;> rcases vd with vd | vd | vd <;>
      try (exfalso; linarith)
    · exact Or.inr (Or.inl ⟨a, d, b, c, nodup had hab hac hbd.symm hcd.symm hbc, vd, by linarith⟩)
    · exact Or.inl (ring4 hac hab had hbc.symm hcd hbd vc (by rw [link_symm]; linarith)
        (by linarith) (by rw [link_symm]; exact vd))
    · exact Or.inr (Or.inl ⟨a, c, b, d, nodup hac hab had hbc.symm hcd hbd, vc, by linarith⟩)
    · exact Or.inl (ring4 hab hac had hbc hbd hcd vb (by linarith) (by linarith)
        (by rw [link_symm]; exact vd))
    · exact Or.inl (ring4 hab had hac hbd hbc hcd.symm vb (by linarith)
        (by rw [link_symm]; linarith) (by rw [link_symm]; exact vc))
    · exact Or.inr (Or.inl ⟨a, b, c, d, nodup hab hac had hbc hbd hcd, vb, by linarith⟩)

/-- **Four rows**: the systems with equality. -/
theorem sum_eq_one_iff_systems (hR : Fintype.card R = 4) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    ∑ r, 1 / FreeLabel.count G m 0 (univ.erase r) = 1 ↔
      (∃ r : ZMod 4 → R, Injective r ∧ IsRing G m r) ∨
      (∃ a b c d, [a, b, c, d].Nodup ∧ link G m a b = 2 ∧ link G m c d = 2) ∨
      ∃ r : ZMod 3 → R, Injective r ∧ IsRing G m r ∧ ∃ d, (∀ k, r k ≠ d) ∧
        ∀ u v, u.1 = d → v.1 ≠ d → 0 < m u → 0 < m v → ¬ G.Adj u v := by
  rw [sum_eq_one_iff_of_card_eq_four hR hm rows load]
  constructor
  · rintro ⟨one, a, ha, others⟩
    exact systems_of_equality hR hm rows load one ha others
  have pos : ∀ {u v : Σ r, L r}, (support G m).Adj u v → 0 < m u ∧ 0 < m v := fun h ↦
    ⟨(hm _).lt_of_ne' h.2.1, (hm _).lt_of_ne' h.2.2⟩
  rintro (⟨r, hr, ring⟩ | ⟨a, b, c, d, hnd, h1, h2⟩ | ⟨r, hr, ring, d, hrd, hd⟩)
  · have hsurj : Surjective r :=
      ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr, by rw [ZMod.card, hR]⟩).2
    refine ⟨fun u v w huv huw hv hw ↦ ?_, r 0, Or.inr (sum_link_of_isRing (n := 1) rows hm hr ring 0),
      fun b _ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hsurj u.1
      obtain ⟨c, hc, -⟩ := partners_of_isRing (n := 1) rows hm hr ring hk.symm (pos huv).1
      exact (hc v huv hv).trans (hc w huw hw).symm
    · obtain ⟨k, rfl⟩ := hsurj b
      exact sum_link_of_isRing (n := 1) rows hm hr ring k
  · have hu : ∀ r, r ∈ ({a, b, c, d} : Finset R) := by
      have h3 : #({a, b, c, d} : Finset R) = 4 := by
        simpa using List.toFinset_card_of_nodup hnd
      rw [eq_univ_of_card _ (h3.trans hR.symm)]
      exact mem_univ
    -- Every row has a partner row with link mass `2`.
    have h3 : ∀ r, ∃ s, link G m r s = 2 := by
      intro r
      have hr := hu r
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [⟨_, h1⟩, ⟨_, (link_symm _ _).trans h1⟩, ⟨_, h2⟩, ⟨_, (link_symm _ _).trans h2⟩]
    have h4 : ∀ r, ∑ c, link G m r c = 2 := fun r ↦ by
      obtain ⟨s, hs⟩ := h3 r
      exact le_antisymm (sum_link_le hm rows load r)
        (hs.symm.trans_le (single_le_sum (fun c _ ↦ link_nonneg hm r c) (mem_univ s)))
    refine ⟨fun u v w huv huw hv hw ↦ ?_, a, Or.inr (h4 a), fun r _ ↦ h4 r⟩
    obtain ⟨s, hs⟩ := h3 u.1
    have h5 : ∀ v : Σ r, L r, (support G m).Adj u v → v.1 ≠ u.1 → v.1 = s := fun v huv hv ↦ by
      by_contra h
      exact link_ne_zero hm (pos huv).1 (pos huv).2 hv huv.1
        (link_eq_zero_of_eq_two hm rows load hs h)
    exact (h5 v huv hv).trans (h5 w huw hw).symm
  · have hcover : ∀ s, s ≠ d → ∃ k, r k = s := by
      have h1 : #(univ.image r) = 3 := by rw [card_image_of_injective _ hr, card_univ, ZMod.card]
      have h2 : univ.image r = univ.erase d := eq_of_subset_of_card_le
        (fun s hs ↦ by
          obtain ⟨k, -, rfl⟩ := mem_image.mp hs
          exact mem_erase.mpr ⟨hrd k, mem_univ _⟩)
        (by rw [h1, card_erase_of_mem (mem_univ d), card_univ, hR])
      intro s hs
      have h3 : s ∈ univ.image r := h2 ▸ mem_erase.mpr ⟨hs, mem_univ s⟩
      simpa using h3
    refine ⟨fun u v w huv huw hv hw ↦ ?_, d, Or.inl (sum_eq_zero fun c _ ↦ ?_), fun b hb ↦ ?_⟩
    · by_cases hu : u.1 = d
      · exact absurd huv.1 (hd u v hu (hu ▸ hv) (pos huv).1 (pos huv).2)
      · obtain ⟨k, hk⟩ := hcover u.1 hu
        obtain ⟨c, hc, -⟩ := partners_of_isRing (n := 0) rows hm hr ring hk.symm (pos huv).1
        exact (hc v huv hv).trans (hc w huw hw).symm
    · refine sum_eq_zero fun a _ ↦ sum_eq_zero fun a' _ ↦ ?_
      by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
      obtain ⟨h3, h4⟩ := mul_ne_zero_iff.mp h2
      obtain ⟨h5, h6⟩ := adj_of_conflict_ne_zero h3
      exact hd ⟨d, a⟩ ⟨c, a'⟩ rfl h5 ((hm _).lt_of_ne' h1) ((hm _).lt_of_ne' h4) h6
    · obtain ⟨k, rfl⟩ := hcover b hb
      exact sum_link_of_isRing (n := 0) rows hm hr ring k

end TwoInequalities
