module

public import Uncontract.Growth

/-! # The dyadic system of Theorem 2: the weight of its transversals, and `C = 2`

The rows are the `2 ^ (K + 1)` rows of a block of level `K + 1`. A label is a row and an element of
`Λ`, which has a kind. For `1 ≤ i ≤ K + 1` the kind `i` is the shores of the links of level `i`; kind
`0` is the labels that were there at the start, joined between the two halves of all rows. -/

@[expose] public section

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

/-- The number of labels of each kind in every row. -/
def cnt (K m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => m * 2 ^ (K - i)

/-- The level at which the labels of kind `i` have their conflicts. -/
def lvl (K i : ℕ) : ℕ := if i = 0 then K + 1 else i

theorem lvl_pos (K i : ℕ) : 0 < lvl K i := by unfold lvl; split_ifs <;> omega

/-- The kinds of the labels of a row of the dyadic system. -/
structure Kinds (K m : ℕ) {Λ : Type} [Fintype Λ] (kind : Λ → ℕ) : Prop where
  le : ∀ a, kind a ≤ K + 1
  card : ∀ i ≤ K + 1, #{a | kind a = i} = cnt K m i

variable {K m : ℕ} {Λ : Type} [Fintype Λ] {kind : Λ → ℕ}

theorem cnt_mul (i : ℕ) (hi : i ≤ K) : cnt K m (i + 1) * 2 ^ i = m * 2 ^ K := by
  rw [cnt, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

/-- Two labels are in conflict if they have the same kind and their rows are in different halves of a
block of the level of this kind. -/
def dyadic (K : ℕ) {Λ : Type} (kind : Λ → ℕ) : SimpleGraph (Row (K + 1) × Λ) where
  Adj x y := kind x.2 = kind y.2 ∧ sep (K + 1) x.1 y.1 = lvl K (kind x.2)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [sep_comm, h.2, h.1]⟩⟩
  loopless := ⟨fun x h => by have := lvl_pos K (kind x.2); rw [← h.2, sep_self] at this; omega⟩

theorem dyadic_adj (x y : Row (K + 1) × Λ) : (dyadic K kind).Adj x y ↔
    kind x.2 = kind y.2 ∧ sep (K + 1) x.1 y.1 = lvl K (kind x.2) := Iff.rfl

namespace Kinds

variable (hk : Kinds K m kind)
include hk

theorem card_labels : Fintype.card Λ = 2 * (m * 2 ^ K) := by
  have h1 : Fintype.card Λ = ∑ i ∈ range (K + 2), #{a | kind a = i} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun a _ => by
      have := hk.le a; simp only [coe_range, Set.mem_Iio]; omega
  have h2 : ∑ i ∈ range (K + 1), 2 ^ (K - i) = 2 ^ (K + 1) - 1 := by
    rw [← sum_range_reflect]
    have h := Nat.geomSum_eq (le_refl 2) (K + 1)
    rw [show 2 - 1 = 1 from rfl, Nat.div_one] at h
    rw [← h]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1; omega
  rw [h1, sum_congr rfl fun i hi => hk.card i (by have := mem_range.1 hi; omega), sum_range_succ']
  simp only [cnt]
  rw [← mul_sum, h2, Nat.mul_sub, mul_one, pow_succ]
  have : m ≤ m * (2 ^ K * 2) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [Nat.sub_add_cancel this]; ring

theorem real_card (i : ℕ) (hi : i < K + 1) :
    (#{a | kind a = i + 1} : ℝ) * 2 ^ i = ((m * 2 ^ K : ℕ) : ℝ) := by
  rw [hk.card _ (by omega), ← cnt_mul i (by omega)]; push_cast; rfl

theorem card_zero : #{a | kind a = 0} = m := hk.card 0 (by omega)

theorem card_top : #{a | kind a = K + 1} = m := by
  rw [hk.card _ le_rfl, cnt, Nat.sub_self, pow_zero, mul_one]

theorem free_iff_zero_or_top (a : Λ) : Free K (kind a) ↔ kind a = 0 ∨ kind a = K + 1 := by
  have := hk.le a; unfold Free; omega

end Kinds

theorem total_fst {R : Type} [Fintype R] [DecidableEq R] (G : SimpleGraph (R × Λ)) (w : R × Λ → ℝ) :
    total Prod.fst G w = ∑ t : R → Λ,
      if ∀ r s, ¬ G.Adj (r, t r) (s, t s) then ∏ r, w (r, t r) else 0 := by
  rw [← sum_filter, total]
  have e : ∀ T : R → R × Λ, (∀ i, (T i).1 = i) → ∀ r, (r, (T r).2) = T r :=
    fun T h r => Prod.ext (h r).symm rfl
  refine sum_nbij' (fun T r => (T r).2) (fun t r => (r, t r)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_transversals.1 hT
    refine mem_filter.2 ⟨mem_univ _, fun r s => ?_⟩
    simp only [e T h1]; exact h2 r s
  · intro t ht
    exact mem_transversals.2 ⟨fun _ => rfl, (mem_filter.1 ht).2⟩
  · intro T hT
    exact funext (e T (mem_transversals.1 hT).1)
  · intro t _; rfl
  · intro T hT
    simp only [e T (mem_transversals.1 hT).1]

theorem independent_iff (t : Row (K + 1) → Λ) :
    (∀ r s, ¬ (dyadic K kind).Adj (r, t r) (s, t s)) ↔
      Good K (fun r => kind (t (false, r))) ∧ Good K (fun r => kind (t (true, r))) ∧
      ¬ ((∃ r, kind (t (false, r)) = K + 1) ∧ ∃ r, kind (t (true, r)) = K + 1) ∧
      ¬ ((∃ r, kind (t (false, r)) = 0) ∧ ∃ r, kind (t (true, r)) = 0) := by
  have hg : Good (K + 1) (fun r => kind (t r)) ↔ _ := good_succ
  constructor
  · intro h
    have h1 : Good (K + 1) (fun r => kind (t r)) := by
      intro r s e1 e2 e3
      exact h r s ⟨e1, by rw [e3]; simp [lvl, e2]⟩
    obtain ⟨g1, g2, g3⟩ := hg.1 h1
    refine ⟨g1, g2, g3, ?_⟩
    rintro ⟨⟨r, hr⟩, s, hs⟩
    refine h (false, r) (true, s) ⟨hr.trans hs.symm, ?_⟩
    rw [sep_succ, lvl]; simp [hr]
  · rintro ⟨g1, g2, g3, g4⟩ r s ⟨e1, e2⟩
    have h1 : Good (K + 1) (fun r => kind (t r)) := hg.2 ⟨g1, g2, g3⟩
    simp only at e1 e2
    by_cases e0 : kind (t r) = 0
    · obtain ⟨b, r⟩ := r
      obtain ⟨c, s⟩ := s
      rw [sep_succ, e0, lvl, ite_eq_left rfl] at e2
      split_ifs at e2 with hbc
      · have := sep_le K r s; omega
      · cases b <;> cases c <;> try exact absurd rfl hbc
        · exact g4 ⟨⟨r, e0⟩, s, e1 ▸ e0⟩
        · exact g4 ⟨⟨s, e1 ▸ e0⟩, r, e0⟩
    · exact h1 r s e1 e0 (by rw [e2, lvl, ite_eq_right e0])

theorem prod_only {R : Type} [Fintype R] (j i : ℕ) (w : R → Λ → ℝ) (t : R → Λ) :
    ∏ r, only kind j i w r (t r) =
      if ∃ r, Free j (kind (t r)) ∧ kind (t r) ≠ i then 0 else ∏ r, w r (t r) := by
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    exact prod_eq_zero (mem_univ r) (by simp only [only, ite_eq_left hr])
  · push Not at h
    refine prod_congr rfl fun r _ => ?_
    simp only [only]
    rw [ite_eq_right]
    exact fun h' => h'.2 (h r h'.1)

theorem sum_pair {α : Type} [Fintype α] (f₁ g₁ f₂ g₂ : α → ℝ) (h : α × α → ℝ)
    (H : ∀ p, h p = f₁ p.1 * g₁ p.2 + f₂ p.1 * g₂ p.2) :
    ∑ p, h p = (∑ x, f₁ x) * (∑ x, g₁ x) + (∑ x, f₂ x) * ∑ x, g₂ x := by
  simp_rw [H, sum_add_distrib, Fintype.sum_prod_type, sum_mul_sum]

/-- One half of the rows uses kind `0` but not kind `K + 1`, the other half the opposite. -/
theorem total_dyadic (hk : Kinds K m kind) (w : Row (K + 1) × Λ → ℝ) :
    total Prod.fst (dyadic K kind) w =
      F kind K (only kind K 0 fun r a => w ((false, r), a)) *
        F kind K (only kind K (K + 1) fun r a => w ((true, r), a)) +
      F kind K (only kind K (K + 1) fun r a => w ((false, r), a)) *
        F kind K (only kind K 0 fun r a => w ((true, r), a)) := by
  rw [total_fst]
  refine (sum_halves K _).trans ?_
  unfold F
  refine sum_pair _ _ _ _ _ fun p => ?_
  have hi := independent_iff (K := K) (kind := kind)
    (fun r => if r.1 = false then p.1 r.2 else p.2 r.2)
  simp only [hi, prod_halves, prod_only, ite_true, Bool.true_eq_false, ite_false,
    hk.free_iff_zero_or_top]
  by_cases h0 : Good K fun r => kind (p.1 r)
  · by_cases h1 : Good K fun r => kind (p.2 r)
    · have f0 : (∃ r, kind (p.1 r) = 0) ∨ ∃ r, kind (p.1 r) = K + 1 := by
        obtain ⟨r, hr⟩ := h0.exists_free
        exact ((hk.free_iff_zero_or_top _).1 hr).imp (⟨r, ·⟩) (⟨r, ·⟩)
      have f1 : (∃ r, kind (p.2 r) = 0) ∨ ∃ r, kind (p.2 r) = K + 1 := by
        obtain ⟨r, hr⟩ := h1.exists_free
        exact ((hk.free_iff_zero_or_top _).1 hr).imp (⟨r, ·⟩) (⟨r, ·⟩)
      have z : ∀ q : Row K → Λ, (∃ r, (kind (q r) = 0 ∨ kind (q r) = K + 1) ∧ kind (q r) ≠ 0) ↔
          ∃ r, kind (q r) = K + 1 := fun q => exists_congr fun r => by omega
      have z' : ∀ q : Row K → Λ, (∃ r, (kind (q r) = 0 ∨ kind (q r) = K + 1) ∧
          kind (q r) ≠ K + 1) ↔ ∃ r, kind (q r) = 0 := fun q => exists_congr fun r => by omega
      simp only [z, z', h0, h1, true_and, ite_true]
      by_cases a0 : ∃ r, kind (p.1 r) = 0 <;> by_cases b0 : ∃ r, kind (p.1 r) = K + 1 <;>
        by_cases a1 : ∃ r, kind (p.2 r) = 0 <;> by_cases b1 : ∃ r, kind (p.2 r) = K + 1 <;>
        first
        | exact absurd f0 (not_or.2 ⟨a0, b0⟩)
        | exact absurd f1 (not_or.2 ⟨a1, b1⟩)
        | (simp only [a0, b0, a1, b1]; simp)
    · simp only [h0, h1]; simp
  · simp only [h0]; simp

/-! ## Weights that depend on the kind only -/

theorem only_const {R : Type} (j i : ℕ) (v : Λ → ℝ) : only kind j i (fun (_ : R) => v) =
    fun _ a => if Free j (kind a) ∧ kind a ≠ i then 0 else v a := rfl

/-- The weight of all transversals for weights `e ^ (i - 1)` on the kinds `i ≥ 1` and `e ^ K` on
kind `0`. -/
theorem total_kinds (hk : Kinds K m kind) (e : ℝ) (v : Λ → ℝ)
    (hv : ∀ a, v a = if kind a = 0 then e ^ K else e ^ (kind a - 1)) :
    total Prod.fst (dyadic K kind) (fun x => v x.2) =
      2 * (((m * 2 ^ K : ℕ) : ℝ) ^ 2 ^ K * W e K (1 / 2 * e ^ K)) ^ 2 := by
  have key : ∀ i, (i = 0 ∨ i = K + 1) →
      F kind K (only kind K i fun _ => v) = ((m * 2 ^ K : ℕ) : ℝ) ^ 2 ^ K * W e K (1 / 2 * e ^ K) := by
    intro i hi
    have hfree : Free K i := by unfold Free; omega
    have hci : #{a | kind a = i} = m := by
      rcases hi with rfl | rfl
      · exact hk.card_zero
      · exact hk.card_top
    rw [only_const]
    refine F_eq kind _ e K _ _ (fun j hj => hk.real_card j (by omega)) (fun a h0 h1 => ?_) ?_
    · have : ¬ Free K (kind a) := by unfold Free; omega
      rw [ite_eq_right fun h => this h.1, hv, ite_eq_right h0]
    · have h : ∑ a with Free K (kind a), (if Free K (kind a) ∧ kind a ≠ i then 0 else v a) =
          ∑ a with kind a = i, e ^ K := by
        rw [sum_filter, sum_filter]
        refine sum_congr rfl fun a _ => ?_
        by_cases h1 : kind a = i
        · have h2 : Free K (kind a) := h1 ▸ hfree
          rw [ite_eq_left h2, ite_eq_right fun h => h.2 h1, ite_eq_left h1, hv]
          rcases hi with rfl | rfl
          · rw [ite_eq_left h1]
          · rw [ite_eq_right (by omega), h1, Nat.add_sub_cancel]
        · rw [ite_eq_right h1]
          by_cases h2 : Free K (kind a)
          · rw [ite_eq_left h2, ite_eq_left ⟨h2, h1⟩]
          · rw [ite_eq_right h2]
      rw [h, sum_const, hci, nsmul_eq_mul]
      push_cast; ring
  rw [total_dyadic hk]
  have h0 := key 0 (Or.inl rfl)
  have h1 := key (K + 1) (Or.inr rfl)
  simp only [h0, h1]
  ring

/-- The number of transversals. -/
theorem card_transversals_dyadic (hk : Kinds K m kind) :
    (#(transversals Prod.fst (dyadic K kind)) : ℝ) =
      2 * ((m * 2 ^ K : ℕ) : ℝ) ^ 2 ^ (K + 1) * W 1 K (1 / 2) ^ 2 := by
  rw [← total_one, total_kinds hk 1 (fun _ => 1) (fun a => by simp), one_pow, mul_one,
    pow_succ 2 K, pow_mul]
  ring

/-! ## The constant `C` -/

theorem prod_dyadic (w : Row (K + 1) × Λ → ℝ) :
    ∏ x, w x = (∏ r, ∏ a, w ((false, r), a)) * ∏ r, ∏ a, w ((true, r), a) := by
  rw [Fintype.prod_prod_type]
  exact prod_halves K fun r => ∏ a, w (r, a)

theorem two_le_C (hk : Kinds K m kind) (hm : 0 < m) :
    2 ≤ C Prod.fst (m * 2 ^ K) (dyadic K kind) := by
  refine le_C _ _ _ fun w hw => ?_
  set d := m * 2 ^ K with hd
  have hd0 : (0 : ℝ) < d := by rw [hd]; exact_mod_cast (by positivity : 0 < m * 2 ^ K)
  have hdm : (2 : ℝ) ^ K * m = d := by rw [hd]; push_cast; ring
  have hgm := geomMeans_pos Prod.fst d hw
  rw [le_div_iff₀ hgm, Z_eq, le_div_iff₀ (by positivity), card_row, geomMeans_eq _ _ fun x => (hw x).le]
  let ℓ : Bool → Row K → Λ → ℝ := fun b r a => Real.log (w ((b, r), a))
  let S : Bool → ℝ := fun b => ∑ r, ∑ a, ℓ b r a
  have hw' : ∀ b, (fun r a => w ((b, r), a)) = fun r a => Real.exp (ℓ b r a) := by
    intro b; funext r a; exact (Real.exp_log (hw _)).symm
  have hP : ∏ x, w x = Real.exp (S false + S true) := by
    rw [prod_dyadic, Real.exp_add]
    simp only [S, Real.exp_sum]
    congr 1 <;> exact prod_congr rfl fun r _ => prod_congr rfl fun a _ => (Real.exp_log (hw _)).symm
  have hsplit : ∀ b, S b = ∑ r, ∑ a with ¬ Free K (kind a), ℓ b r a +
      ∑ r, ∑ a with kind a = 0, ℓ b r a + ∑ r, ∑ a with kind a = K + 1, ℓ b r a := by
    intro b
    simp only [S, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (fun a => ¬ Free K (kind a)), add_assoc]
    congr 1
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_union, not_not]
      exact hk.free_iff_zero_or_top a
    · rw [disjoint_filter]
      exact fun a _ h h' => by omega
  have key : ∀ b i, (i = 0 ∨ i = K + 1) →
      Real.exp (2 ^ K * Real.log d + 1 / (2 * d) * ∑ r, ∑ a with ¬ Free K (kind a), ℓ b r a +
        1 / d * ∑ r, ∑ a with kind a = i, ℓ b r a) ≤
      F kind K (only kind K i fun r a => w ((b, r), a)) := by
    intro b i hi
    have hci : #{a | kind a = i} = m := by
      rcases hi with rfl | rfl
      · exact hk.card_zero
      · exact hk.card_top
    have h := exp_le_F kind d hd0 K i (ℓ b) (fun j hj => hk.real_card j (by omega))
      (by unfold Free; omega) (by omega)
    rw [hci, hdm, ← hw' b] at h
    refine le_trans (le_of_eq (congrArg _ ?_)) h
    ring
  rw [total_dyadic hk, hP, ← Real.exp_mul]
  have hn : ∀ b i, 0 ≤ F kind K (only kind K i fun r a => w ((b, r), a)) := fun b i =>
    F_nonneg _ _ (only_nonneg kind _ _ fun _ _ => (hw _).le)
  refine le_trans ?_ (add_le_add
    (mul_le_mul (key false 0 (Or.inl rfl)) (key true (K + 1) (Or.inr rfl)) (Real.exp_pos _).le (hn _ _))
    (mul_le_mul (key false (K + 1) (Or.inr rfl)) (key true 0 (Or.inl rfl)) (Real.exp_pos _).le
      (hn _ _)))
  rw [← Real.exp_add, ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (exp_log_two_add_le _ _)
  have e1 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  have e2 : (d : ℝ) ^ 2 ^ (K + 1) = Real.exp (2 ^ (K + 1) * Real.log d) := by
    have := Real.exp_natCast_mul (2 ^ (K + 1)) (Real.log d)
    rw [Real.exp_log hd0] at this
    rw [← this]; push_cast; rfl
  rw [e2, Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
  congr 2
  rw [hsplit, hsplit, pow_succ]
  field_simp
  ring

/-- The exponents of the weights of `total_kinds` add up to `2 d - 2 m` in every row. -/
theorem sum_exponents (hk : Kinds K m kind) :
    ∑ a, (if kind a = 0 then K else kind a - 1) + 2 * m = 2 * (m * 2 ^ K) := by
  have h1 : ∑ a, (if kind a = 0 then K else kind a - 1) =
      ∑ i ∈ range (K + 2), cnt K m i * (if i = 0 then K else i - 1) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (K + 2)) (g := kind)
      fun a _ => by have := hk.le a; simp only [mem_range]; omega]
    refine sum_congr rfl fun i hi => ?_
    rw [← hk.card i (by have := mem_range.1 hi; omega), ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
  have h2 : ∀ K : ℕ, ∑ i ∈ range (K + 1), 2 ^ (K - i) * i + K + 2 = 2 ^ (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, pow_succ, ← ih]
      have : ∑ i ∈ range (K + 1), 2 ^ (K + 1 - i) * i = 2 * ∑ i ∈ range (K + 1), 2 ^ (K - i) * i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        rw [show K + 1 - i = K - i + 1 by omega, pow_succ]; ring
      rw [this]; simp; ring
  rw [h1, sum_range_succ']
  simp only [cnt, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, mul_assoc]
  rw [← mul_sum, ← mul_add, mul_comm 2 m, ← mul_add, h2, pow_succ]
  ring

theorem C_le_two (hk : Kinds K m kind) (hm : 0 < m) :
    C Prod.fst (m * 2 ^ K) (dyadic K kind) ≤ 2 := by
  obtain ⟨B, hB, hW⟩ := W_small K
  set d := m * 2 ^ K with hd
  have hd0 : (0 : ℝ) < d := by rw [hd]; exact_mod_cast (by positivity : 0 < m * 2 ^ K)
  have key : ∀ e : ℝ, 0 < e → e ≤ 1 → C Prod.fst d (dyadic K kind) ≤ 2 * (1 + B * e) ^ 2 := by
    intro e he he1
    let v : Λ → ℝ := fun a => e ^ (if kind a = 0 then K else kind a - 1)
    have hv : ∀ x : Row (K + 1) × Λ, 0 < v x.2 := fun x => by simp only [v]; positivity
    refine (C_le _ d _ hv).trans ?_
    have h1 := total_kinds hk e v fun a => by simp only [v]; split_ifs <;> rfl
    have h2 := hW e he he1 (1 / 2) (by norm_num) (by norm_num)
    have h3 := W_nonneg he.le K (show 0 ≤ 1 / 2 * e ^ K by positivity)
    have h4 : geomMeans Prod.fst d (fun x : Row (K + 1) × Λ => v x.2) = (e ^ (2 ^ K - 1)) ^ 2 := by
      rw [geomMeans_eq _ _ fun x => (hv x).le, Fintype.prod_prod_type]
      simp only [v, prod_const, card_univ, card_row]
      rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul he.le,
        ← Real.rpow_natCast]
      congr 1
      have h5 := sum_exponents hk
      have h6 : ((∑ a, (if kind a = 0 then K else kind a - 1) : ℕ) : ℝ) = 2 * d - 2 * m := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast h5
      have h7 : ((2 ^ K - 1 : ℕ) : ℝ) = 2 ^ K - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
      have h8 : (d : ℝ) = m * 2 ^ K := by rw [hd]; push_cast; rfl
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      rw [Nat.cast_mul, h6, Nat.cast_mul (2 ^ K - 1) 2, h7, h8]
      push_cast
      field_simp
      ring
    rw [Z_eq, h1, h4, card_row, div_div, div_le_iff₀ (by positivity)]
    have h9 : ((d : ℝ) ^ 2 ^ K * W e K (1 / 2 * e ^ K)) ^ 2 ≤
        ((d : ℝ) ^ 2 ^ K * (2 * (1 / 2) * e ^ (2 ^ K - 1) * (1 + B * e))) ^ 2 := by gcongr
    calc 2 * ((d : ℝ) ^ 2 ^ K * W e K (1 / 2 * e ^ K)) ^ 2
        ≤ 2 * ((d : ℝ) ^ 2 ^ K * (2 * (1 / 2) * e ^ (2 ^ K - 1) * (1 + B * e))) ^ 2 := by gcongr
      _ = _ := by rw [pow_succ 2 K, pow_mul]; ring
  have lim : Filter.Tendsto (fun e : ℝ => 2 * (1 + B * e) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (1 + B * 0) ^ 2)) :=
    ((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow 2)).tendsto
      0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero, one_pow, mul_one] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with e he using key e he.1 he.2

theorem C_dyadic (hk : Kinds K m kind) (hm : 0 < m) :
    C Prod.fst (m * 2 ^ K) (dyadic K kind) = 2 := le_antisymm (C_le_two hk hm) (two_le_C hk hm)

end Uncontract
