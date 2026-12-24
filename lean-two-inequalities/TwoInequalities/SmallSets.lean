module

public import TwoInequalities.First
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Few rows

The count of at most two rows is the matching sum, and the count of at most four rows is at least the
matching sum. With at most four rows this gives the second inequality, and with at most three rows the
first.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

section Arrays

variable {R : Type*} {e : R → R → ℝ} {A : Finset R} {a b c d : R}

theorem matchingSum_triple (symm : ∀ b c, e b c = e c b) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    μ e {a, b, c} = 8 - 2 * (e a b + e a c + e b c) := by
  have h1 : ({b, c} : Finset R).erase b = {c} := by grind
  have h2 : ({b, c} : Finset R).erase c = {b} := by grind
  rw [matchingSum_insert symm (by simp [hab, hac]), sum_pair hbc, h1, h2, matchingSum_pair symm hbc,
    matchingSum_singleton, matchingSum_singleton]
  ring

theorem matchingSum_quad (symm : ∀ b c, e b c = e c b) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : μ e {a, b, c, d} =
      16 - 4 * (e a b + e a c + e a d + e b c + e b d + e c d) +
        (e a b * e c d + e a c * e b d + e a d * e b c) := by
  have h1 : ({b, c, d} : Finset R).erase b = {c, d} := by grind
  have h2 : ({b, c, d} : Finset R).erase c = {b, d} := by grind
  have h3 : ({b, c, d} : Finset R).erase d = {b, c} := by grind
  rw [matchingSum_insert symm (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
    sum_pair hcd, h1, h2, h3, matchingSum_triple symm hbc hbd hcd, matchingSum_pair symm hcd,
    matchingSum_pair symm hbd, matchingSum_pair symm hbc]
  ring

/-- The matching sum of three rows, with every link counted twice. -/
theorem matchingSum_of_card_eq_three (symm : ∀ b c, e b c = e c b) (self : ∀ b, e b b = 0)
    (hA : #A = 3) : μ e A = 8 - ∑ b ∈ A, ∑ c ∈ A, e b c := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hA
  have h : ∀ f : R → ℝ, ∑ x ∈ {a, b, c}, f x = f a + (f b + f c) := fun f ↦ by
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc]
  rw [matchingSum_triple symm hab hac hbc]
  simp only [h, self, symm b a, symm c a, symm c b]
  ring

/-- The four matching sums of three rows, in terms of the link masses `s r` at the rows. -/
theorem four_rows [Fintype R] (hR : Fintype.card R = 4) (symm : ∀ b c, e b c = e c b)
    (self : ∀ b, e b b = 0) (r : R) :
    μ e (univ.erase r) = 8 - ∑ b, ∑ c, e b c + 2 * ∑ c, e r c := by
  rw [matchingSum_of_card_eq_three symm self (by rw [card_erase_of_mem (mem_univ r), card_univ, hR]),
    ← add_sum_erase _ _ (mem_univ r)]
  have h : ∀ b, ∑ c, e b c = e r b + ∑ c ∈ univ.erase r, e b c := fun b ↦ by
    rw [← add_sum_erase _ _ (mem_univ r), symm b r]
  have h1 : ∑ b ∈ univ.erase r, e r b = ∑ c, e r c := by
    rw [← add_sum_erase _ _ (mem_univ r), self, zero_add]
  rw [sum_congr rfl fun b (_ : b ∈ univ.erase r) ↦ h b, sum_add_distrib, h1]
  ring

/-- Four numbers with sum `2 * u + 8`: the chord of the reciprocal between `2` and `u`. -/
theorem sum_one_div_add_eq_one [Fintype R] (hR : Fintype.card R = 4) {g : R → ℝ} {u : ℝ}
    (h2 : ∀ r, 2 ≤ g r) (hsum : ∑ r, g r = 2 * u + 8) (hu0 : 0 < u) :
    ∑ r, 1 / g r + ∑ r, (g r - 2) * (u - g r) / (2 * u * g r) = 1 := by
  have h : ∀ r, 1 / g r + (g r - 2) * (u - g r) / (2 * u * g r) = (2 + u - g r) / (2 * u) := by
    intro r
    have : g r ≠ 0 := by linarith [h2 r]
    field_simp
    ring
  rw [← sum_add_distrib, sum_congr rfl fun r _ ↦ h r, ← sum_div, sum_sub_distrib, hsum, sum_const,
    card_univ, hR, nsmul_eq_mul, div_eq_one_iff_eq (by positivity)]
  push_cast
  ring

/-- By the tangent `1 / p ≥ (6 - p) / 9` of the reciprocal at `3`. -/
theorem two_le_quotients {p q r Z : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hs : 9 ≤ p + q + r) (hs' : p + q + r ≤ 12)
    (hZ : 2 * (p + q + r) - 16 ≤ Z) : 2 ≤ Z / p + (Z / q + Z / r) := by
  have tangent : ∀ x : ℝ, 2 ≤ x → (6 - x) / 9 ≤ 1 / x := fun x hx ↦ by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [sq_nonneg (x - 3)]
  have h1 := add_le_add (tangent p hp) (add_le_add (tangent q hq) (tangent r hr))
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Z by linarith)
  simp only [mul_add, mul_one_div] at h2
  nlinarith

end Arrays

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R}

omit [Fintype R] in
theorem link_self (b : R) : link G m b b = 0 := by
  simp [link, conflict]

theorem link_le (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (b c : R) : link G m b c ≤ 2 :=
  (single_le_sum (fun c _ ↦ link_nonneg hm b c) (mem_univ c)).trans (sum_link_le hm rows load b)

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem onePartnerIn_of_card_le (hA : #A ≤ 2) : OnePartnerIn G A := by
  intro u v w hu hv hw _ _ huv huw
  by_contra hne
  exact hA.not_gt (two_lt_card.mpr ⟨u.1, hu, v.1, hv, w.1, hw, huv.symm, huw.symm, hne⟩)

/-- At most two rows. -/
theorem count_eq_of_card_le (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (hA : #A ≤ 2) :
    count G m 0 A = μ (link G m) A := by
  rw [count_eq_matchingSum (onePartnerIn_of_card_le hA) rows, matchingSum_zero]

/-- At most four rows. -/
theorem le_count_of_card_le (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (hA : #A ≤ 4) :
    μ (link G m) A ≤ count G m 0 A := by
  have step : ∀ k, (∀ B : Finset R, #B ≤ k + 1 → μ (link G m) B ≤ count G m 0 B) → k ≤ 2 →
      ∀ B : Finset R, #B ≤ k + 2 → μ (link G m) B ≤ count G m 0 B := by
    intro k ih hk B hB
    obtain rfl | ⟨b, hb⟩ := B.eq_empty_or_nonempty
    · rw [matchingSum_empty, count_empty]
    have h1 := card_erase_of_mem hb
    refine le_trans ?_ (le_count (z := 0) hm (fun _ ↦ le_rfl) rows hb)
    rw [matchingSum_eq link_symm hb, expansion, Pi.zero_apply, zero_add]
    refine sub_le_sub (mul_le_mul_of_nonneg_left (ih _ (by lia)) zero_le_two)
      (sum_le_sum fun c hc ↦ ?_)
    rw [count_eq_of_card_le rows (by rw [card_erase_of_mem hc]; lia)]
  have h2 : ∀ B : Finset R, #B ≤ 1 + 1 → μ (link G m) B ≤ count G m 0 B := fun B hB ↦
    (count_eq_of_card_le rows hB).ge
  exact step 2 (step 1 h2 one_le_two) le_rfl A hA

/-- **At most three rows**: the second inequality. -/
theorem second_of_card_le_three (hR : Fintype.card R ≤ 3) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : Second G m := by
  refine second_of_two_rows hm rows load fun b ↦ ?_
  refine (card_le_card (t := univ.erase b) fun c hc ↦ mem_erase.mpr ⟨?_, mem_univ c⟩).trans ?_
  · rintro rfl
    exact (mem_filter.mp hc).2 (link_self c)
  · rw [card_erase_of_mem (mem_univ b), card_univ]
    lia

/-- The numbers for four rows. -/
theorem four_rows_bounds (hR : Fintype.card R = 4) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    ∃ u, 4 ≤ u ∧ u = 12 - ∑ b, ∑ c, link G m b c ∧ (∀ r, 2 ≤ μ (link G m) (univ.erase r)) ∧
      (∀ r, u - μ (link G m) (univ.erase r) = 2 * (2 - ∑ c, link G m r c)) ∧
      ∑ r, μ (link G m) (univ.erase r) = 2 * u + 8 := by
  have h := four_rows (e := link G m) hR link_symm link_self
  have hs := sum_link_le (G := G) hm rows load
  have hT : ∑ b, ∑ c, link G m b c ≤ 8 := by
    refine (sum_le_sum fun b _ ↦ hs b).trans ?_
    rw [sum_const, card_univ, hR]
    norm_num
  refine ⟨12 - ∑ b, ∑ c, link G m b c, by linarith, rfl, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · -- The other three rows have link masses of sum at most `6`.
    have h1 : ∑ b ∈ univ.erase r, ∑ c, link G m b c ≤ 6 := by
      refine (sum_le_sum fun b _ ↦ hs b).trans ?_
      rw [sum_const, card_erase_of_mem (mem_univ r), card_univ, hR]
      norm_num
    rw [h r, ← add_sum_erase _ _ (mem_univ r)]
    linarith [sum_nonneg fun c (_ : c ∈ univ) ↦ link_nonneg (G := G) hm r c]
  · rw [h r]
    ring
  · simp only [h, sum_add_distrib, sum_const, card_univ, hR, ← mul_sum]
    ring

/-- **Four rows**: the second inequality. -/
theorem second_of_card_eq_four (hR : Fintype.card R = 4) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : Second G m := by
  obtain ⟨u, hu4, -, h2, hu, hsum⟩ := four_rows_bounds (G := G) hR hm rows load
  have hle : ∀ r, μ (link G m) (univ.erase r) ≤ count G m 0 (univ.erase r) := fun r ↦
    le_count_of_card_le hm rows ((card_erase_le).trans (by rw [card_univ, hR]))
  have hpos : ∀ r, 0 < μ (link G m) (univ.erase r) := fun r ↦ two_pos.trans_le (h2 r)
  have hu' : ∀ r, μ (link G m) (univ.erase r) ≤ u := fun r ↦ by
    linarith [hu r, sum_link_le (G := G) hm rows load r]
  refine ⟨fun r ↦ (hpos r).trans_le (hle r), (sum_le_sum fun r _ ↦
    one_div_le_one_div_of_le (hpos r) (hle r)).trans ?_⟩
  have h := sum_one_div_add_eq_one hR h2 hsum (by linarith)
  refine (le_add_of_nonneg_right (sum_nonneg fun r _ ↦ ?_)).trans_eq h
  exact div_nonneg (mul_nonneg (by linarith [h2 r]) (by linarith [hu' r]))
    (mul_nonneg (by linarith) (hpos r).le)

/-- **At most three rows**: the first inequality. -/
theorem first_of_card_le_three [Nonempty R] (hR : Fintype.card R ≤ 3) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : First G m := by
  have hZ := le_count_of_card_le (G := G) (A := univ) hm rows (by rw [card_univ]; lia)
  have h2 : ∀ r, count G m 0 (univ.erase r) = μ (link G m) (univ.erase r) := fun r ↦
    count_eq_of_card_le rows (by rw [card_erase_of_mem (mem_univ r), card_univ]; lia)
  have hle := link_le (G := G) hm rows load
  have h0 := link_nonneg (G := G) hm
  rw [First]
  simp only [h2]
  have hcard := Fintype.card_pos (α := R)
  rw [← card_univ] at hR hcard
  obtain h | h | h : #(univ : Finset R) = 1 ∨ #(univ : Finset R) = 2 ∨ #(univ : Finset R) = 3 := by
    lia
  · obtain ⟨a, ha⟩ := card_eq_one.mp h
    rw [ha, matchingSum_singleton] at hZ
    simpa [ha, matchingSum_empty] using hZ
  · obtain ⟨a, b, hab, hu⟩ := card_eq_two.mp h
    have e1 : ({a, b} : Finset R).erase a = {b} := by grind
    have e2 : ({a, b} : Finset R).erase b = {a} := by grind
    rw [hu, matchingSum_pair link_symm hab] at hZ
    rw [hu, sum_pair hab, e1, e2, matchingSum_singleton, matchingSum_singleton]
    linarith [hle a b]
  · obtain ⟨a, b, c, hab, hac, hbc, hu⟩ := card_eq_three.mp h
    have e1 : ({a, b, c} : Finset R).erase a = {b, c} := by grind
    have e2 : ({a, b, c} : Finset R).erase b = {a, c} := by grind
    have e3 : ({a, b, c} : Finset R).erase c = {a, b} := by grind
    have hs := sum_link_le (G := G) hm rows load
    simp only [hu, sum_insert (show a ∉ ({b, c} : Finset R) by simp [hab, hac]), sum_pair hbc] at hs
    have ha := hs a
    have hb := hs b
    have hc := hs c
    rw [link_self, link_symm (G := G) b a, link_symm (G := G) c a, link_symm (G := G) c b] at *
    rw [hu, matchingSum_triple link_symm hab hac hbc] at hZ
    rw [hu, sum_insert (by simp [hab, hac]), sum_pair hbc, e1, e2, e3, matchingSum_pair link_symm hbc,
      matchingSum_pair link_symm hac, matchingSum_pair link_symm hab]
    have ha' := hle a b
    have hb' := hle a c
    have hc' := hle b c
    have ha0 := h0 a b
    have hb0 := h0 a c
    have hc0 := h0 b c
    exact two_le_quotients (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)

end TwoInequalities
