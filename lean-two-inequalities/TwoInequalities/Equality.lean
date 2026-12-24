module

public import TwoInequalities.SmallSets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Equality with at most four rows

Labels of mass `0` do not matter: `support G m` keeps only the edges between labels of other masses.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel Function
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

/-! ### Three rows, numbers -/

theorem sum_quotients_eq_one_iff_of_le {x y w : ℝ} (hw : 0 ≤ w) (hwy : w ≤ y) (hyx : y ≤ x)
    (hxy : x + y ≤ 2) : 1 / (4 - w) + (1 / (4 - y) + 1 / (4 - x)) = 1 ↔
      (x = 1 ∧ y = 1 ∧ w = 1) ∨ (x = 2 ∧ y = 0 ∧ w = 0) := by
  have hx4 : 4 - x ≠ 0 := by linarith
  have hy4 : 4 - y ≠ 0 := by linarith
  have hw4 : 4 - w ≠ 0 := by linarith
  -- The difference of numerator and denominator is a sum of three terms that are at least `0`.
  have key : (4 - x) * (4 - y) * (4 - w) -
      ((4 - y) * (4 - x) + (4 - w) * (4 - x) + (4 - w) * (4 - y)) =
      (8 - 3 * (y + w) + y * w) * (2 - x - y) + (2 + y * (2 - y)) * (y - w) +
        y * (1 - y) * (4 - y) := by ring
  have c1 : 0 < 8 - 3 * (y + w) + y * w := by nlinarith [mul_nonneg (hw.trans hwy) hw]
  have c2 : 0 < 2 + y * (2 - y) := by nlinarith
  have t1 : 0 ≤ (8 - 3 * (y + w) + y * w) * (2 - x - y) := mul_nonneg c1.le (by linarith)
  have t2 : 0 ≤ (2 + y * (2 - y)) * (y - w) := mul_nonneg c2.le (by linarith)
  have t3 : 0 ≤ y * (1 - y) * (4 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  constructor
  · intro h
    field_simp at h
    have h1 : (8 - 3 * (y + w) + y * w) * (2 - x - y) = 0 := by linarith
    have h2 : (2 + y * (2 - y)) * (y - w) = 0 := by linarith
    have h3 : y * (1 - y) * (4 - y) = 0 := by linarith
    have h1 := (mul_eq_zero.mp h1).resolve_left c1.ne'
    have h2 := (mul_eq_zero.mp h2).resolve_left c2.ne'
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hy4) with h3 | h3
    · exact Or.inr ⟨by linarith, h3, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

theorem sum_quotients_eq_one_iff {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hxy : x + y ≤ 2) (hxw : x + w ≤ 2) (hyw : y + w ≤ 2) :
    1 / (4 - w) + (1 / (4 - y) + 1 / (4 - x)) = 1 ↔ (x = 1 ∧ y = 1 ∧ w = 1) ∨
      (x = 2 ∧ y = 0 ∧ w = 0) ∨ (x = 0 ∧ y = 2 ∧ w = 0) ∨ (x = 0 ∧ y = 0 ∧ w = 2) := by
  constructor
  · intro h
    rcases le_total x y with h1 | h1 <;> rcases le_total y w with h2 | h2 <;>
      rcases le_total x w with h3 | h3
    · have := (sum_quotients_eq_one_iff_of_le hx h1 h2 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hx h1 h2 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hx h3 h2 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hw h3 h1 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hy h1 h3 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hy h2 h3 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hw h2 h1 (by linarith)).mp (by linarith)
      tauto
    · have := (sum_quotients_eq_one_iff_of_le hw h2 h1 (by linarith)).mp (by linarith)
      tauto
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R}

/-- One or two rows. -/
theorem sum_eq_one_of_card_le_two [Nonempty R] (hR : Fintype.card R ≤ 2)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 := by
  have hpos := Fintype.card_pos (α := R)
  have h : ∀ r : R, count G m 0 (univ.erase r) = Fintype.card R := by
    intro r
    have h1 : #(univ.erase r) = Fintype.card R - 1 := by
      rw [card_erase_of_mem (mem_univ r), card_univ]
    rw [count_eq_of_card_le rows (by lia)]
    obtain h2 | h2 : Fintype.card R = 1 ∨ Fintype.card R = 2 := by lia
    · rw [card_eq_zero.mp (h1.trans (by rw [h2])), matchingSum_empty, h2, Nat.cast_one]
    · obtain ⟨s, hs⟩ := card_eq_one.mp (h1.trans (by rw [h2]))
      rw [hs, matchingSum_singleton, h2, Nat.cast_ofNat]
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hR0

/-- Three rows. -/
theorem sum_eq_one_iff_of_card_eq_three (hR : Fintype.card R = 3) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔ (∀ b c, b ≠ c → link G m b c = 1) ∨
      ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ link G m a b = 2 ∧ link G m a c = 0 ∧ link G m b c = 0 := by
  have hZ : ∀ r, count G m 0 (univ.erase r) = μ (link G m) (univ.erase r) := fun r ↦
    count_eq_of_card_le rows (by rw [card_erase_of_mem (mem_univ r), card_univ]; lia)
  simp only [hZ]
  obtain ⟨a, b, c, hab, hac, hbc, hu⟩ := card_eq_three.mp (card_univ.trans hR)
  have e1 : ({a, b, c} : Finset R).erase a = {b, c} := by grind
  have e2 : ({a, b, c} : Finset R).erase b = {a, c} := by grind
  have e3 : ({a, b, c} : Finset R).erase c = {a, b} := by grind
  have hsum : ∀ f : R → ℝ, ∑ r, f r = f a + (f b + f c) := fun f ↦ by
    rw [hu, sum_insert (by simp [hab, hac]), sum_pair hbc]
  have hs := sum_link_le (G := G) hm rows load
  have ha := hs a
  have hb := hs b
  have hc := hs c
  simp only [hsum, link_self, link_symm (G := G) b a, link_symm (G := G) c a,
    link_symm (G := G) c b] at ha hb hc
  have h0 := link_nonneg (G := G) hm
  rw [hsum, hu, e1, e2, e3, matchingSum_pair link_symm hbc, matchingSum_pair link_symm hac,
    matchingSum_pair link_symm hab, show (2 : ℝ) * 2 = 4 by norm_num,
    sum_quotients_eq_one_iff (h0 a b) (h0 a c) (h0 b c) (by linarith) (by linarith) (by linarith)]
  have mem : ∀ r, r = a ∨ r = b ∨ r = c := fun r ↦ by
    simpa [hu] using mem_univ r
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left
      intro r s hrs
      rcases mem r with rfl | rfl | rfl <;> rcases mem s with rfl | rfl | rfl <;>
        first | exact absurd rfl hrs | assumption | rwa [link_symm]
    · exact Or.inr ⟨a, b, c, hab, hac, hbc, h1, h2, h3⟩
    · exact Or.inr ⟨a, c, b, hac, hab, hbc.symm, h2, h1, by rwa [link_symm]⟩
    · exact Or.inr ⟨b, c, a, hbc, hab.symm, hac.symm, h3, by rwa [link_symm], by rwa [link_symm]⟩
  · rintro (h | ⟨p, q, r, hpq, hpr, hqr, h1, h2, h3⟩)
    · exact Or.inl ⟨h a b hab, h a c hac, h b c hbc⟩
    · right
      have h1' := (link_symm (G := G) (m := m) q p).trans h1
      have h2' := (link_symm (G := G) (m := m) r p).trans h2
      have h3' := (link_symm (G := G) (m := m) r q).trans h3
      rcases mem p with rfl | rfl | rfl <;> rcases mem q with rfl | rfl | rfl <;>
        rcases mem r with rfl | rfl | rfl <;> first | contradiction | tauto

/-! ### Labels of mass 0 -/

/-- The edges between labels of masses other than `0`. -/
def support (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : SimpleGraph (Σ r, L r) where
  Adj u v := G.Adj u v ∧ m u ≠ 0 ∧ m v ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conflict_support {u v : Σ r, L r} (hu : m u ≠ 0) (hv : m v ≠ 0) :
    conflict (support G m) u v = conflict G u v := by
  simp [conflict, support, hu, hv]

omit [Fintype R] in
theorem link_support : link (support G m) m = link G m := by
  ext b c
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
  by_cases h1 : m ⟨b, a⟩ = 0
  · simp [h1]
  by_cases h2 : m ⟨c, a'⟩ = 0
  · simp [h2]
  rw [conflict_support h1 h2]

theorem count_support : count (support G m) m 0 A = count G m 0 A := by
  refine sum_congr rfl fun x _ ↦ ?_
  congr 1
  by_cases h : ∏ r, factor m 0 A r (x r) = 0
  · simp [h]
  have pos : ∀ r, ∀ a ∈ x r, m ⟨r, a⟩ ≠ 0 := by
    intro r a ha h0
    refine h (prod_eq_zero (mem_univ r) ?_)
    rw [Option.mem_def.mp ha, factor, h0, ite_self]
  refine if_congr ⟨fun hc r s hrs a ha b hb hadj ↦ hc r s hrs a ha b hb
    ⟨hadj, pos r a ha, pos s b hb⟩, fun hc r s hrs a ha b hb hadj ↦ hc r s hrs a ha b hb hadj.1⟩
    rfl rfl

theorem load_support (hm : ∀ v, 0 ≤ m v) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (v : Σ r, L r) : ∑ u, conflict (support G m) v u * m u ≤ 1 := by
  refine (sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (hm u)).trans (load v)
  unfold conflict
  split_ifs with h1 h2 h2
  exacts [le_rfl, absurd ⟨h1.1, h1.2.1⟩ h2, zero_le_one, le_rfl]

/-! ### Four rows -/

/-- A label with two partners is counted twice among the choices in conflict with it. -/
theorem blocked_add_le (hm : ∀ v, 0 ≤ m v) {u v w : Σ r, L r} (hv : v.1 ≠ u.1) (hw : w.1 ≠ u.1)
    (hvw : v.1 ≠ w.1) (huv : G.Adj u v) (huw : G.Adj u w) :
    blocked G m 0 {v.1, w.1} u + m v * m w ≤ ∑ c ∈ {v.1, w.1}, ∑ a, conflict G u ⟨c, a⟩ *
      (m ⟨c, a⟩ * count G m 0 (({v.1, w.1} : Finset R).erase c)) := by
  have hz : ∀ r, (0 : ℝ) ≤ (0 : R → ℝ) r := fun _ ↦ le_rfl
  have hvB : v.1 ∈ ({v.1, w.1} : Finset R) := mem_insert_self _ _
  have he : ({v.1, w.1} : Finset R).erase v.1 = {w.1} := by grind
  have cv : conflict G u v = 1 := ite_eq_left ⟨hv, huv⟩
  have cw : conflict G u w = 1 := ite_eq_left ⟨hw, huw⟩
  -- The choices with a label in conflict with `v` are left out in `hits`.
  have h1 : hits G m 0 {v.1, w.1} u + m v * blocked G m 0 {w.1} v ≤ ∑ c ∈ {v.1, w.1}, ∑ a,
      conflict G u ⟨c, a⟩ * (m ⟨c, a⟩ * count G m 0 (({v.1, w.1} : Finset R).erase c)) := by
    rw [← le_sub_iff_add_le', hits_eq, ← sum_sub_distrib]
    have h2 : ∀ c ∈ ({v.1, w.1} : Finset R), ∀ a, 0 ≤ conflict G u ⟨c, a⟩ *
        (m ⟨c, a⟩ * count G m 0 (({v.1, w.1} : Finset R).erase c)) -
          conflict G u ⟨c, a⟩ * total G m 0 {v.1, w.1} (chosen ⟨c, a⟩) := fun c hc a ↦ by
      rw [← mul_sub]
      exact mul_nonneg (conflict_nonneg _ _) (sub_nonneg.mpr (total_chosen_le hm hz hc))
    refine le_trans ?_ (single_le_sum (fun c hc ↦ ?_) hvB)
    · rw [← sum_sub_distrib]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun a _ ↦ h2 _ hvB a) (mem_univ v.2))
      change _ = conflict G u v * (m v * _) - conflict G u v * total G m 0 _ (chosen v)
      rw [cv, total_chosen hvB, he]
      ring
    · rw [← sum_sub_distrib]
      exact sum_nonneg fun a _ ↦ h2 c hc a
  -- The choice of `v` and `w` is counted twice in `hits`.
  have h3 : total G m 0 {v.1, w.1} (fun x ↦ chosen v x * chosen w x) ≤
      hits G m 0 {v.1, w.1} u - blocked G m 0 {v.1, w.1} u := by
    rw [hits_sub_blocked]
    refine total_mono hm hz fun x ↦ ?_
    by_cases h : x v.1 = some v.2 ∧ x w.1 = some w.2
    · have h4 : ∑ t ∈ {v, w}, conflict G u t * chosen t x ≤ ∑ t, conflict G u t * chosen t x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ ↦
          mul_nonneg (conflict_nonneg _ _) (by unfold chosen; split_ifs <;> norm_num)
      rw [sum_pair fun h ↦ hvw (congrArg _ h), cv, cw] at h4
      simp only [chosen, h.1, h.2, ite_true] at h4 ⊢
      split_ifs <;> linarith
    · refine le_trans (le_of_eq ?_) (repeated_nonneg x u)
      simp only [chosen]
      split_ifs <;> simp_all
  have h5 : m w ≤ total G m 0 {w.1}
      (fun x ↦ if Free G x v then chosen w (update x v.1 (some v.2)) else 0) +
        blocked G m 0 {w.1} v := by
    have h6 : total G m 0 {w.1} (chosen w) = m w := by
      rw [total_chosen (mem_singleton_self _), erase_singleton, count_empty,
        blocked_eq_zero fun _ _ _ ↦ notMem_empty _, sub_zero, mul_one]
    rw [← h6, blocked, ← total_add]
    refine total_mono hm hz fun x ↦ ?_
    simp only [chosen, update_of_ne hvw.symm]
    split_ifs <;> norm_num
  rw [total_chosen_mul hvB, he] at h3
  nlinarith [mul_le_mul_of_nonneg_left h5 (hm v)]

/-- Three rows with a label that has partners in two rows. -/
theorem matchingSum_add_le_count (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    {u v w : Σ r, L r} (hv : v.1 ≠ u.1) (hw : w.1 ≠ u.1) (hvw : v.1 ≠ w.1) (huv : G.Adj u v)
    (huw : G.Adj u w) :
    μ (link G m) {u.1, v.1, w.1} + m u * (m v * m w) ≤ count G m 0 {u.1, v.1, w.1} := by
  have hu : u.1 ∈ ({u.1, v.1, w.1} : Finset R) := mem_insert_self _ _
  have he : ({u.1, v.1, w.1} : Finset R).erase u.1 = {v.1, w.1} := by grind
  have h2 : ∀ c ∈ ({v.1, w.1} : Finset R), #(({v.1, w.1} : Finset R).erase c) ≤ 2 := fun c _ ↦
    card_erase_le.trans card_le_two
  rw [matchingSum_eq link_symm hu, expansion, he, count_eq_sub rows hu, he,
    count_eq_of_card_le rows card_le_two, Pi.zero_apply, zero_add]
  rw [sum_congr rfl fun c hc ↦ by rw [← count_eq_of_card_le (G := G) rows (h2 c hc)],
    ← sum_mul_link]
  have h : ∀ a, blocked G m 0 {v.1, w.1} (⟨u.1, a⟩ : Σ r, L r) ≤ ∑ c ∈ {v.1, w.1}, ∑ a',
      conflict G ⟨u.1, a⟩ ⟨c, a'⟩ * (m ⟨c, a'⟩ * count G m 0 (({v.1, w.1} : Finset R).erase c)) := by
    intro a
    refine (blocked_le_hits hm (fun _ ↦ le_rfl) _).trans ?_
    rw [hits_eq]
    exact sum_le_sum fun c hc ↦ sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
      (total_chosen_le hm (fun _ ↦ le_rfl) (u := ⟨c, a'⟩) hc) (conflict_nonneg _ _)
  have h3 := single_le_sum (fun a (_ : a ∈ univ) ↦
    mul_nonneg (hm ⟨u.1, a⟩) (sub_nonneg.mpr (h a))) (mem_univ u.2)
  have h4 := mul_le_mul_of_nonneg_left (blocked_add_le hm hv hw hvw huv huw) (hm u)
  simp only [mul_sub, sum_sub_distrib] at h3
  rw [mul_add] at h4
  change m u * _ - m u * _ ≤ _ at h3
  linarith

/-- **Four rows**, equality. -/
theorem sum_eq_one_iff_of_card_eq_four (hR : Fintype.card R = 4) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔ OnePartnerRow (support G m) ∧
      ∃ r, (∑ c, link G m r c = 0 ∨ ∑ c, link G m r c = 2) ∧
        ∀ b, b ≠ r → ∑ c, link G m b c = 2 := by
  obtain ⟨u, hu4, hu12, h2, hu, hsum⟩ := four_rows_bounds (G := G) hR hm rows load
  have hs := sum_link_le (G := G) hm rows load
  have hpos : ∀ r, 0 < μ (link G m) (univ.erase r) := fun r ↦ two_pos.trans_le (h2 r)
  have chord := sum_one_div_add_eq_one hR h2 hsum (by linarith)
  have h0 : ∀ r, 0 ≤ (μ (link G m) (univ.erase r) - 2) * (u - μ (link G m) (univ.erase r)) /
      (2 * u * μ (link G m) (univ.erase r)) := fun r ↦
    div_nonneg (mul_nonneg (by linarith [h2 r]) (by linarith [hu r, hs r]))
      (mul_nonneg (by linarith) (hpos r).le)
  constructor
  · intro h
    have hle : ∀ r, 1 / count G m 0 (univ.erase r) ≤ 1 / μ (link G m) (univ.erase r) := fun r ↦
      one_div_le_one_div_of_le (hpos r) (le_count_of_card_le hm rows
        (card_erase_le.trans (by rw [card_univ, hR])))
    have h3 := sum_le_sum fun r (_ : r ∈ univ) ↦ hle r
    have h4 := sum_nonneg fun r (_ : r ∈ univ) ↦ h0 r
    have heq := le_antisymm h3 (((le_add_of_nonneg_right h4).trans_eq chord).trans_eq h.symm)
    have h5 := (sum_eq_sum_iff_of_le fun r _ ↦ hle r).mp heq
    have h6 := (sum_eq_zero_iff_of_nonneg fun r _ ↦ h0 r).mp
      (add_eq_left.mp (chord.trans (h.symm.trans heq)))
    clear h h3 h4 heq chord
    constructor
    · -- A label with partners in two rows makes one of the counts larger.
      rintro x v w ⟨hv, hx0, hv0⟩ ⟨hw, -, hw0⟩ hvx hwx
      by_contra hvw
      have h7 : #({x.1, v.1, w.1} : Finset R) = 3 := by
        rw [card_insert_of_notMem (by simp [hvx.symm, hwx.symm]), card_pair hvw]
      obtain ⟨d, hd⟩ := card_eq_one.mp (show #({x.1, v.1, w.1} : Finset R)ᶜ = 1 by
        rw [card_compl, h7, hR])
      have h8 : univ.erase d = {x.1, v.1, w.1} := by
        rw [← compl_singleton, ← hd, compl_compl]
      have h9 := h5 d (mem_univ d)
      rw [one_div, one_div, inv_inj, h8] at h9
      have h10 := matchingSum_add_le_count hm rows hvx hwx hvw hv hw
      have h11 : 0 < m x * (m v * m w) := mul_pos ((hm x).lt_of_ne' hx0)
        (mul_pos ((hm v).lt_of_ne' hv0) ((hm w).lt_of_ne' hw0))
      linarith
    · have h7 : ∀ r, ∑ c, link G m r c ≠ 2 → μ (link G m) (univ.erase r) = 2 := by
        intro r hr
        have h8 := (div_eq_zero_iff.mp (h6 r (mem_univ r))).resolve_right
          (mul_pos (by linarith) (hpos r)).ne'
        rcases mul_eq_zero.mp h8 with h8 | h8
        · linarith
        · exact absurd (by linarith [hu r]) hr
      by_cases hall : ∀ r, ∑ c, link G m r c = 2
      · obtain ⟨r⟩ : Nonempty R := Fintype.card_pos_iff.mp (by lia)
        exact ⟨r, Or.inr (hall r), fun b _ ↦ hall b⟩
      push Not at hall
      obtain ⟨r, hr⟩ := hall
      have hr2 := h7 r hr
      have hru := hu r
      have hT := add_sum_erase univ (fun b ↦ ∑ c, link G m b c) (mem_univ r)
      have hcard : #(univ.erase r) = 3 := by rw [card_erase_of_mem (mem_univ r), card_univ, hR]
      have hothers : ∀ b, b ≠ r → ∑ c, link G m b c = 2 := by
        intro b hb
        by_contra hb2
        have h9 := h7 b hb2
        have h10 := hu b
        have hbm : b ∈ univ.erase r := mem_erase.mpr ⟨hb, mem_univ b⟩
        have hT' := add_sum_erase _ (fun b ↦ ∑ c, link G m b c) hbm
        have h11 : ∑ d ∈ (univ.erase r).erase b, ∑ c, link G m d c ≤ 4 := by
          refine (sum_le_sum fun d _ ↦ hs d).trans ?_
          rw [sum_const, card_erase_of_mem hbm, hcard]
          norm_num
        linarith
      refine ⟨r, Or.inl ?_, hothers⟩
      have h11 : ∑ b ∈ univ.erase r, ∑ c, link G m b c = 6 := by
        rw [sum_congr rfl fun b hb ↦ hothers b (ne_of_mem_erase hb), sum_const, hcard]
        norm_num
      linarith
  · rintro ⟨one, r, hr, hothers⟩
    have hZ : ∀ r, count G m 0 (univ.erase r) = μ (link G m) (univ.erase r) := fun r ↦ by
      rw [← count_support, count_eq_matchingSum (one.onePartnerIn _) rows, matchingSum_zero,
        link_support]
    simp only [hZ]
    refine (add_eq_left.mpr (sum_eq_zero fun b _ ↦ ?_)).symm.trans chord
    have hb2 : ∑ c, link G m b c = 2 → (μ (link G m) (univ.erase b) - 2) *
        (u - μ (link G m) (univ.erase b)) / (2 * u * μ (link G m) (univ.erase b)) = 0 := fun h ↦ by
      rw [hu b, h, sub_self, mul_zero, mul_zero, zero_div]
    by_cases hbr : b = r
    · subst hbr
      rcases hr with hr | hr
      · have hT := add_sum_erase univ (fun b ↦ ∑ c, link G m b c) (mem_univ b)
        have h11 : ∑ d ∈ univ.erase b, ∑ c, link G m d c = 6 := by
          rw [sum_congr rfl fun d hd ↦ hothers d (ne_of_mem_erase hd), sum_const,
            card_erase_of_mem (mem_univ b), card_univ, hR]
          norm_num
        have h12 := hu b
        rw [show μ (link G m) (univ.erase b) = 2 by linarith, sub_self, zero_mul, zero_div]
      · exact hb2 hr
    · exact hb2 (hothers b hbr)

/-! ### The systems with equality -/

/-- The parts of a row whose link masses have sum `2`. -/
theorem parts_of_sum_eq_two (one : OnePartnerRow (support G m)) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {b : R}
    (hb : ∑ c, link G m b c = 2) (c : R) :
    link G m b c = part (support G m) m b c ∧ ∀ a a', (support G m).Adj ⟨b, a⟩ ⟨c, a'⟩ → c ≠ b →
      ∑ a', conflict (support G m) ⟨b, a⟩ ⟨c, a'⟩ * m ⟨c, a'⟩ = 1 := by
  rw [← link_support] at hb ⊢
  have load := load_support hm load
  generalize hH : support G m = H at *
  -- Every label of positive mass has partners of mass `1`.
  have h1 : ∀ a, m ⟨b, a⟩ ≠ 0 → ∑ u, conflict H ⟨b, a⟩ u * m u = 1 := by
    have h2 : ∑ a, m ⟨b, a⟩ * (1 - ∑ u, conflict H ⟨b, a⟩ u * m u) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, rows]
      rw [← hb]
      simp only [link]
      rw [sum_comm, sub_eq_zero]
      simp only [Fintype.sum_sigma, mul_sum]
    intro a ha
    have h3 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hm _)
      (sub_nonneg.mpr (load ⟨b, a⟩))).mp h2 a (mem_univ a)
    linarith [(mul_eq_zero.mp h3).resolve_left ha]
  have h4 : ∀ a a', H.Adj ⟨b, a⟩ ⟨c, a'⟩ → c ≠ b →
      ∑ a', conflict H ⟨b, a⟩ ⟨c, a'⟩ * m ⟨c, a'⟩ = 1 := by
    intro a a' hadj hcb
    have h5 := hadj
    rw [← hH] at h5
    rw [← h1 a h5.2.1, Fintype.sum_sigma]
    refine (sum_eq_single (f := fun d ↦ ∑ a'', conflict H ⟨b, a⟩ ⟨d, a''⟩ * m ⟨d, a''⟩) c
      (fun d _ hd ↦ sum_eq_zero fun a'' _ ↦ ?_) fun h ↦ absurd (mem_univ c) h).symm
    by_contra h6
    obtain ⟨h7, h8⟩ := adj_of_conflict_ne_zero (left_ne_zero_of_mul h6)
    exact hd (one ⟨b, a⟩ ⟨d, a''⟩ ⟨c, a'⟩ h8 hadj h7 hcb)
  refine ⟨sum_congr rfl fun a _ ↦ ?_, h4⟩
  rw [← mul_sum]
  split_ifs with h5
  · obtain ⟨a', h6, h7⟩ := h5
    rw [h4 a a' h7 h6, mul_one]
  · rw [sum_eq_zero fun a' _ ↦ ?_, mul_zero]
    rw [conflict, ite_eq_right fun h6 ↦ h5 ⟨a', h6⟩, zero_mul]

/-- In the systems with equality for four rows every link mass is `0`, `1` or `2`, and two parts of
mass `1` that face each other are completely in conflict. -/
theorem links_of_equality (one : OnePartnerRow (support G m)) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (sums : ∀ b, ∑ c, link G m b c = 0 ∨ ∑ c, link G m b c = 2) (b c : R) :
    (link G m b c = 0 ∨ link G m b c = 1 ∨ link G m b c = 2) ∧
      (link G m b c = 1 → ∀ a a' a₁ a₁', (support G m).Adj ⟨b, a⟩ ⟨c, a₁'⟩ →
        (support G m).Adj ⟨b, a₁⟩ ⟨c, a'⟩ → G.Adj ⟨b, a⟩ ⟨c, a'⟩) := by
  have h0 := link_nonneg (G := G) hm
  have two : ∀ b c, link G m b c ≠ 0 → ∑ d, link G m b d = 2 := fun b c h ↦
    (sums b).resolve_left fun h1 ↦
      h ((sum_eq_zero_iff_of_nonneg fun d _ ↦ h0 b d).mp h1 c (mem_univ c))
  -- The partners of one label are in the part that faces it.
  have le_part : ∀ b c a, ∑ a', conflict (support G m) ⟨b, a⟩ ⟨c, a'⟩ * m ⟨c, a'⟩ ≤
      part (support G m) m c b := by
    intro b c a
    refine sum_le_sum fun a' _ ↦ ?_
    unfold conflict
    split_ifs with h1 h2 h2
    · rw [one_mul]
    · exact absurd ⟨a, h1.1.symm, h1.2.symm⟩ h2
    · rw [zero_mul]
      exact hm _
    · rw [zero_mul]
  have one_le : ∀ b c, link G m b c ≠ 0 → 1 ≤ link G m b c := by
    intro b c h
    have h1 := parts_of_sum_eq_two one hm rows load (two b c h) c
    have h2 := parts_of_sum_eq_two one hm rows load (two c b (by rwa [link_symm])) b
    have h3 := h
    rw [← link_support] at h3
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h3
    obtain ⟨a', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨h4, h5⟩ := adj_of_conflict_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul ha'))
    rw [link_symm, h2.1, ← h1.2 a a' h5 h4]
    exact le_part b c a
  constructor
  · by_cases h : link G m b c = 0
    · exact Or.inl h
    right
    have h1 := two b c h
    have h2 := add_sum_erase univ (fun d ↦ link G m b d) (mem_univ c)
    by_cases h3 : ∑ d ∈ univ.erase c, link G m b d = 0
    · right
      linarith
    · obtain ⟨d, hd, h4⟩ := exists_ne_zero_of_sum_ne_zero h3
      have h5 := single_le_sum (fun d _ ↦ h0 b d) hd
      left
      linarith [one_le b c h, one_le b d h4]
  · intro h a a' a₁ a₁' h1 h2
    have hne : link G m b c ≠ 0 := by rw [h]; exact one_ne_zero
    have hcb : c ≠ b := by
      rintro rfl
      exact hne (link_self c)
    have h3 := (parts_of_sum_eq_two one hm rows load (two b c hne) c).2 a a₁' h1 hcb
    have h4 := (parts_of_sum_eq_two one hm rows load (two c b (by rwa [link_symm])) b).1
    rw [link_symm, h] at h4
    by_contra hadj
    -- Otherwise the part of `c` has the mass of `a'` in addition to the partners of `a`.
    have h5 : ∑ a'', conflict (support G m) ⟨b, a⟩ ⟨c, a''⟩ * m ⟨c, a''⟩ <
        part (support G m) m c b := by
      refine sum_lt_sum (fun a'' _ ↦ ?_) ⟨a', mem_univ a', ?_⟩
      · unfold conflict
        split_ifs with h6 h7 h7
        · rw [one_mul]
        · exact absurd ⟨a, h6.1.symm, h6.2.symm⟩ h7
        · rw [zero_mul]
          exact hm _
        · rw [zero_mul]
      · rw [conflict, ite_eq_right fun h6 ↦ hadj h6.2.1, zero_mul,
          ite_eq_left ⟨a₁, hcb.symm, h2.symm⟩]
        exact (hm _).lt_of_ne' h2.2.2
    linarith

end TwoInequalities
