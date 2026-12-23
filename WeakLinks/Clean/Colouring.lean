module

public import WeakLinks.Clean.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced colourings

The blocks of a clean sample can be coloured such that every point has about the same number of
neighbours in blocks of each colour. The colours are random; Hoeffding's inequality bounds the
probability of one bad event, and `budget_avoid` treats all of them.
-/

public section

namespace WeakLinks.Sample

open Finset hiding expect
open Real ProductLaw Filter
open scoped Classical

/-- An exponential beats a polynomial. -/
theorem exists_large_m (k K : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → k * K * (m * (1 + m)) * exp (-(c * m)) ≤ r := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have hs : 0 < r * c ^ 2 / (2 * (k * K) + 1) := by positivity
  obtain ⟨m₁, h1⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hs))
  refine ⟨max m₁ 1, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have h2 : (c * m) ^ 2 * exp (-(c * m)) < r * c ^ 2 / (2 * (k * K) + 1) :=
    h1 m ((le_max_left _ _).trans hm)
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 : (m : ℝ) ^ 2 * (2 * (k * K) + 1) * exp (-(c * m)) ≤ r :=
    le_of_mul_le_mul_left (by linarith) (pow_pos hc 2)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) h3
  have h4 : (m : ℝ) * (1 + m) ≤ 2 * m ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ k * K by positivity)
  nlinarith [sq_nonneg (m : ℝ)]

/-- **Balanced colourings.** -/
theorem exists_balanced (k : ℕ) {K : ℕ} {η : ℝ} (hK : 0 < K) (hη : 0 < η) (hη' : η ≤ 1 / 18) :
    ∃ m₀, ∀ m, m₀ ≤ m → ∀ (B V : Type) [Fintype B] [Fintype V] (X : Sample B V m) (U : ℝ),
      X.Clean k U η → ∃ col : B → Fin K, ∀ (p : V) (l : Fin K),
        (#{z | X.graph.Adj p z ∧ col (X.home z).1 = l} : ℝ) ≤ (X.θ p + 2 * η) * m / (2 * K) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨c, hc⟩ : ∃ c, c = η ^ 2 / (32 * K ^ 2) := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ by positivity
  obtain ⟨m₀, h1, large⟩ := exists_large_m k K (half_pos c0)
    (sub_pos.mpr ((exp_lt_exp.mpr (show -(c / 4) < 0 by linarith)).trans_eq exp_zero))
  refine ⟨m₀, fun m hm B V _ _ X U hX ↦ ?_⟩
  have hm1 : 1 ≤ m := h1.trans hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hw : IsLaws (uniform B K) := ⟨fun _ _ ↦ by unfold uniform; positivity, fun _ ↦ by
    simp [uniform, hK'.ne']⟩
  let N (p : V) : Finset V := {z | X.graph.Adj p z}
  let W (e : V × Fin K) : Finset B := insert (X.home e.1).1 ((N e.1).image fun z ↦ (X.home z).1)
  let bad (e : V × Fin K) (col : B → Fin K) : Prop :=
    ¬(#{z | X.graph.Adj e.1 z ∧ col (X.home z).1 = e.2} : ℝ) ≤ (X.θ e.1 + 2 * η) * m / (2 * K)
  have card_N : ∀ p, #(N p) ≤ m := fun p ↦ by
    have h : (#(N p) : ℝ) ≤ m := by
      refine (hX.degree_le p).trans ?_
      nlinarith [hX.θ_le_one p]
    exact_mod_cast h
  -- one bad event
  have prob_bad : ∀ e, prob (uniform B K) (bad e) ≤ exp (-(c * m)) := by
    rintro ⟨p, l⟩
    have hE : ∀ z, expect (uniform B K) (fun col ↦ if col (X.home z).1 = l then 1 else 0) =
        1 / K := fun z ↦ (expect_apply hw (X.home z).1 fun a ↦ if a = l then 1 else 0).trans (by
      simp [uniform])
    have h := prob_sum_ge_le hw (N p) (fun z ↦ {(X.home z).1})
      (fun z hz z' hz' hne ↦ disjoint_singleton.mpr fun e ↦
        hne (hX.single p z p z' (mem_filter.mp hz).2 (mem_filter.mp hz').2 rfl e).2)
      (fun z (col : B → Fin K) ↦ if col (X.home z).1 = l then 1 else 0)
      (fun z _ x y hx ↦ by simp only [hx _ (mem_singleton_self _)]) (b := 1)
      (t := η * m / (2 * K)) one_pos (by positivity)
      (fun z _ col ↦ by split_ifs <;> norm_num) m (card_N p) hm1
    refine (prob_mono hw fun col hb ↦ ?_).trans (h.trans_eq (congrArg exp ?_))
    · have hb := not_le.mp hb
      simp only [hE]
      rw [sum_sub_distrib, sum_boole, filter_filter, sum_const, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_right (hX.degree_le p) (one_div_pos.mpr hK').le
      have h3 : (X.θ p + 2 * η) * m / (2 * K) =
          (X.θ p + η) * m / 2 * (1 / K) + η * m / (2 * K) := by
        field_simp
        ring
      dsimp only at hb
      linarith
    · rw [hc]
      field_simp
      ring
  -- the events that depend on the colour of one block
  have card_block : ∀ β, #({z | (X.home z).1 = β} : Finset V) ≤ m * k := fun β ↦ by
    refine (card_le_card (t := univ.biUnion fun t : Fin m ↦ X.points (β, t)) fun z hz ↦ ?_).trans
      ((card_biUnion_le_card_mul _ _ k fun t _ ↦ hX.card_points_le _).trans_eq (by simp))
    exact mem_biUnion.mpr ⟨(X.home z).2, mem_univ _, mem_filter.mpr ⟨mem_univ _,
      Prod.ext (mem_filter.mp hz).2 rfl⟩⟩
  have count : ∀ β, #({e | β ∈ W e} : Finset (V × Fin K)) ≤ (m * k + m * k * m) * K := fun β ↦ by
    let T : Finset V := {z | (X.home z).1 = β}
    refine (card_le_card (t := (T ∪ T.biUnion N) ×ˢ univ) fun e he ↦ ?_).trans ?_
    · refine mem_product.mpr ⟨mem_union.mpr ?_, mem_univ _⟩
      rcases mem_insert.mp (mem_filter.mp he).2 with h | h
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
      · obtain ⟨z, hz, h⟩ := mem_image.mp h
        exact Or.inr (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, h⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.symm⟩⟩)
    · rw [card_product, card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul_right K ((card_union_le _ _).trans (Nat.add_le_add (card_block β) ?_))
      exact (card_biUnion_le_card_mul _ _ m fun z _ ↦ card_N z).trans
        (Nat.mul_le_mul_right m (card_block β))
  have budget : ∀ β, ∑ e with β ∈ W e, exp (c / 4 * #(W e)) * prob (uniform B K) (bad e) ≤
      1 - exp (-(c / 4)) := fun β ↦ by
    have term : ∀ e ∈ ({e | β ∈ W e} : Finset (V × Fin K)),
        exp (c / 4 * #(W e)) * prob (uniform B K) (bad e) ≤ exp (-(c / 2 * m)) := fun e _ ↦ by
      refine (mul_le_mul_of_nonneg_left (prob_bad e) (exp_pos _).le).trans ?_
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have h : #(W e) ≤ m + 1 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (card_N e.1)))
      have h : (#(W e) : ℝ) ≤ 2 * m := by
        have : (#(W e) : ℝ) ≤ m + 1 := by exact_mod_cast h
        linarith
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ c / 4 by linarith)]
    refine (sum_le_card_nsmul _ _ _ term).trans (le_trans ?_ (large m hm))
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (count β)).trans_eq ?_) (exp_pos _).le
    push_cast
    ring
  obtain ⟨hered, hb⟩ := budget_avoid hw bad W (fun e ↦ insert_nonempty _ _) (fun e x y h ↦ by
    have : (univ.filter fun z ↦ X.graph.Adj e.1 z ∧ x (X.home z).1 = e.2) =
        univ.filter fun z ↦ X.graph.Adj e.1 z ∧ y (X.home z).1 = e.2 :=
      filter_congr fun z _ ↦ and_congr_right fun hz ↦ by
        rw [h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ z, hz⟩)))]
    simp only [bad, this]) budget
  have h := (exp_pos _).trans_le (exp_neg_le_prob hw hered (by linarith) hb)
  by_contra hno
  push Not at hno
  refine h.not_ge ((prob_mono hw (Q := fun _ ↦ False) fun col hcol ↦ ?_).trans_eq ?_)
  · obtain ⟨p, l, hl⟩ := hno col
    exact hcol (p, l) (subset_univ _) (not_le.mpr hl)
  · simp [prob, expect]

end WeakLinks.Sample
