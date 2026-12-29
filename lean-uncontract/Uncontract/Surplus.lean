module

public import Uncontract.Dyadic

/-! # Theorem 2: degrees, cuts and cyclic orders of the dyadic system -/

@[expose] public section

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

/-- The conflicts across a cut, sorted by pairs of rows. -/
theorem crossing_eq {ι V : Type} [Fintype ι] [Fintype V] (row : V → ι) (G : SimpleGraph V)
    (S : Set ι) : crossing row G S = ∑ i with i ∈ S, ∑ j with j ∉ S, conflicts row G i j := by
  have h : ∀ i j, conflicts row G i j =
      #{p : V × V | row p.1 = i ∧ row p.2 = j ∧ G.Adj p.1 p.2} := by
    intro i j
    rw [conflicts, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have h' : crossing row G S = #{p : V × V | row p.1 ∈ S ∧ row p.2 ∉ S ∧ G.Adj p.1 p.2} := by
    rw [crossing, ← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [h', ← sum_product', card_eq_sum_card_fiberwise (f := fun p => (row p.1, row p.2))
    (t := ({i | i ∈ S} : Finset ι) ×ˢ ({j | j ∉ S} : Finset ι))]
  · refine sum_congr rfl fun q hq => ?_
    rw [h]
    congr 1
    ext p
    simp only [mem_product, mem_filter, mem_univ, true_and, Prod.ext_iff] at hq ⊢
    constructor
    · rintro ⟨⟨_, _, h3⟩, h4, h5⟩; exact ⟨h4, h5, h3⟩
    · rintro ⟨h4, h5, h3⟩; exact ⟨⟨h4 ▸ hq.1, h5 ▸ hq.2, h3⟩, h4, h5⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp [hp.1, hp.2.1]

/-! ## Rows -/

theorem card_sep : ∀ (j : ℕ) (r : Row j) (i : ℕ), i < j → #{s | sep j r s = i + 1} = 2 ^ i
  | j + 1, (b, r), i, hi => by
    have h1 : #{s : Row (j + 1) | sep (j + 1) (b, r) s = i + 1} =
        #{s : Row j | sep j r s = i + 1} + #{s : Row j | j = i} := by
      have e1 : #{s : Row (j + 1) | sep (j + 1) (b, r) s = i + 1} =
          ∑ s : Bool × Row j, if (if b = s.1 then sep j r s.2 else j + 1) = i + 1 then 1 else 0 := by
        rw [card_filter]; rfl
      rw [e1, Fintype.sum_prod_type, Fintype.sum_bool, card_filter, card_filter]
      cases b <;> simp [add_comm]
    rw [h1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [card_sep j r i h, filter_false_of_mem (fun _ _ => by omega), card_empty, add_zero]
    · subst h
      rw [filter_false_of_mem (fun s _ => by have := sep_le i r s; omega), card_empty, zero_add]
      simp [card_row]

/-- A row has only one neighbour at level 1. -/
theorem sep_one_unique (j : ℕ) (r s t : Row j) (h : sep j r s = 1) (h' : sep j r t = 1) : s = t := by
  cases j with
  | zero => rfl
  | succ j =>
    have h0 := card_sep (j + 1) r 0 (Nat.succ_pos j)
    rw [pow_zero, card_eq_one] at h0
    obtain ⟨x, hx⟩ := h0
    have hs : s ∈ ({x} : Finset _) := hx ▸ mem_filter.2 ⟨mem_univ _, h⟩
    have ht : t ∈ ({x} : Finset _) := hx ▸ mem_filter.2 ⟨mem_univ _, h'⟩
    rw [mem_singleton.1 hs, mem_singleton.1 ht]

/-- The smallest block that meets both sides of a cut: each of its halves is on one side. -/
theorem exists_block : ∀ (j : ℕ) (S : Set (Row j)), IsCut S →
    ∃ i < j, ∃ P Q : Finset (Row j), #P = 2 ^ i ∧ #Q = 2 ^ i ∧
      ∀ p ∈ P, ∀ q ∈ Q, p ∈ S ∧ q ∉ S ∧ sep j p q = i + 1
  | 0, S, ⟨⟨a, ha⟩, b, hb⟩ => absurd ha hb
  | j + 1, S, hS => by
    let half : Bool → Row j ↪ Row (j + 1) := fun b => ⟨fun r => (b, r), fun r s h => congrArg Prod.snd h⟩
    by_cases h : ∃ b, IsCut {r : Row j | (half b r) ∈ S}
    · obtain ⟨b, hb⟩ := h
      obtain ⟨i, hi, P, Q, h1, h2, h3⟩ := exists_block j _ hb
      refine ⟨i, by omega, P.map (half b), Q.map (half b), by rw [card_map, h1],
        by rw [card_map, h2], ?_⟩
      intro p hp q hq
      obtain ⟨p', hp', rfl⟩ := mem_map.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
      obtain ⟨a1, a2, a3⟩ := h3 p' hp' q' hq'
      refine ⟨a1, a2, ?_⟩
      have : sep (j + 1) (half b p') (half b q') = sep j p' q' := by
        change sep (j + 1) (b, p') (b, q') = _
        rw [sep_succ, ite_eq_left rfl]
      rw [this, a3]
    · push Not at h
      have hc : ∀ b r s, half b r ∈ S → half b s ∈ S := by
        intro b r s hr
        by_contra hs
        exact h b ⟨⟨r, hr⟩, s, hs⟩
      obtain ⟨⟨⟨b, r⟩, hr⟩, ⟨c, s⟩, hs⟩ := hS
      have hbc : b ≠ c := by
        rintro rfl
        exact hs (hc b r s hr)
      refine ⟨j, Nat.lt_succ_self j, univ.map (half b), univ.map (half c),
        by rw [card_map, card_univ, card_row], by rw [card_map, card_univ, card_row], ?_⟩
      intro p hp q hq
      obtain ⟨p', -, rfl⟩ := mem_map.1 hp
      obtain ⟨q', -, rfl⟩ := mem_map.1 hq
      refine ⟨hc b r p' hr, fun h => hs (hc c q' s h), ?_⟩
      change sep (j + 1) (b, p') (c, q') = _
      rw [sep_succ, ite_eq_right hbc]

/-! ## The system -/

variable {K m : ℕ} {Λ : Type} [Fintype Λ] {kind : Λ → ℕ} (hk : Kinds K m kind)
include hk

theorem dyadic_degree (x : Row (K + 1) × Λ) :
    {y | (dyadic K kind).Adj x y}.ncard = m * 2 ^ K := by
  have h : {y | (dyadic K kind).Adj x y} =
      (({s | sep (K + 1) x.1 s = lvl K (kind x.2)} : Finset (Row (K + 1))) ×ˢ
        ({a | kind a = kind x.2} : Finset Λ) : Finset (Row (K + 1) × Λ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, dyadic_adj, coe_product, coe_filter, mem_univ, true_and,
      Set.mem_prod]
    exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  rw [h, Set.ncard_coe_finset, card_product, hk.card _ (hk.le _)]
  have hx := hk.le x.2
  cases e : kind x.2 with
  | zero =>
    rw [lvl, ite_eq_left rfl, card_sep _ _ _ (Nat.lt_succ_self K), cnt, mul_comm]
  | succ i =>
    rw [lvl, ite_eq_right (Nat.succ_ne_zero i), card_sep _ _ _ (by omega), mul_comm, cnt_mul i (by omega)]

theorem dyadic_isSystem : IsSystem Prod.fst (m * 2 ^ K) (dyadic K kind) where
  size i := by
    have h : {x : Row (K + 1) × Λ | x.1 = i} =
        (({i} : Finset (Row (K + 1))) ×ˢ (univ : Finset Λ) : Finset (Row (K + 1) × Λ)) := by
      ext ⟨r, a⟩; simp [eq_comm]
    rw [h, Set.ncard_coe_finset, card_product, card_singleton, one_mul, card_univ, hk.card_labels]
  rows x y h e := by
    have := lvl_pos K (kind x.2)
    rw [← h.2, e, sep_self] at this; omega
  degree x := (dyadic_degree hk x).le

/-- The number of conflicts between two rows. -/
theorem dyadic_conflicts (r s : Row (K + 1)) : conflicts Prod.fst (dyadic K kind) r s =
    (if sep (K + 1) r s = K + 1 then m ^ 2 else 0) +
      if sep (K + 1) r s = 0 then 0 else (m * 2 ^ (K + 1 - sep (K + 1) r s)) ^ 2 := by
  have h1 : conflicts Prod.fst (dyadic K kind) r s =
      #{p : Λ × Λ | kind p.1 = kind p.2 ∧ sep (K + 1) r s = lvl K (kind p.1)} := by
    rw [← Set.ncard_coe_finset, conflicts]
    symm
    refine Set.ncard_congr (fun p _ => ((r, p.1), (s, p.2))) ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact ⟨rfl, rfl, hp⟩
    · intro p q _ _ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨⟨r', a⟩, s', b⟩ ⟨e1, e2, h⟩
      simp only at e1 e2
      subst e1 e2
      exact ⟨(a, b), mem_coe.2 (mem_filter.2 ⟨mem_univ _, h⟩), rfl⟩
  have h2 : #{p : Λ × Λ | kind p.1 = kind p.2 ∧ sep (K + 1) r s = lvl K (kind p.1)} =
      ∑ i ∈ range (K + 2), if sep (K + 1) r s = lvl K i then cnt K m i ^ 2 else 0 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Λ × Λ => kind p.1) (t := range (K + 2))]
    · refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ K + 1 := by have := mem_range.1 hi; omega
      split_ifs with h
      · rw [sq, ← hk.card i hi', ← card_product]
        congr 1
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_product]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1 ▸ h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans h2.symm, h1.symm ▸ h⟩, h1⟩
      · rw [card_eq_zero]
        ext p
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨⟨_, h2⟩, h3⟩
        exact h (h3 ▸ h2)
    · intro p _
      have := hk.le p.1
      simp only [coe_range, Set.mem_Iio]; omega
  rw [h1, h2, sum_range_succ', add_comm]
  have hs := sep_le (K + 1) r s
  congr 1
  simp only [lvl, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, cnt]
  cases e : sep (K + 1) r s with
  | zero => simp
  | succ i =>
    simp only [Nat.add_right_cancel_iff, Nat.succ_ne_zero, ite_false]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]
    congr 3; omega

/-- Two different rows that are not a pair have conflict mass at most `1 / 2`. -/
theorem dyadic_conflicts_le (hK : 1 ≤ K) (r s : Row (K + 1)) (h : sep (K + 1) r s ≠ 1) :
    2 * conflicts Prod.fst (dyadic K kind) r s ≤ (m * 2 ^ K) ^ 2 := by
  rw [dyadic_conflicts hk]
  have hs := sep_le (K + 1) r s
  generalize sep (K + 1) r s = l at h hs
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  by_cases h0 : l = 0
  · subst h0; simp
  by_cases h1 : l = L + 1 + 1
  · subst h1
    simp only [ite_true, ite_eq_right h0, Nat.sub_self, pow_zero, mul_one, pow_succ 2 L]
    nlinarith [Nat.mul_le_mul_left (m ^ 2) (Nat.mul_le_mul hL hL)]
  · rw [ite_eq_right h1, ite_eq_right h0, zero_add]
    have h2 : 2 ^ (L + 1 + 1 - l) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (m * 2 ^ (L + 1 + 1 - l)) ^ 2 ≤ 2 * (m * 2 ^ L) ^ 2 := by gcongr
      _ ≤ _ := by rw [pow_succ 2 L]; nlinarith [Nat.zero_le ((m * 2 ^ L) ^ 2)]

theorem dyadic_cut (S : Set (Row (K + 1))) (hS : IsCut S) :
    (m * 2 ^ K) ^ 2 ≤ crossing Prod.fst (dyadic K kind) S := by
  obtain ⟨i, hi, P, Q, hP, hQ, h⟩ := exists_block _ S hS
  have hPne : P.Nonempty := card_pos.1 (by rw [hP]; positivity)
  have hQne : Q.Nonempty := card_pos.1 (by rw [hQ]; positivity)
  rw [crossing_eq]
  calc (m * 2 ^ K) ^ 2 = ∑ p ∈ P, ∑ q ∈ Q, (m * 2 ^ (K - i)) ^ 2 := by
        rw [sum_const, sum_const, hP, hQ, smul_eq_mul, smul_eq_mul]
        have : 2 ^ K = 2 ^ (K - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [this]; ring
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q, conflicts Prod.fst (dyadic K kind) p q := by
        refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
        rw [dyadic_conflicts hk, (h p hp q hq).2.2, ite_eq_right (Nat.succ_ne_zero i)]
        rw [show K + 1 - (i + 1) = K - i by omega]
        exact Nat.le_add_left _ _
    _ ≤ _ := by
        rw [← sum_product', ← sum_product']
        refine sum_le_sum_of_subset ?_
        intro x hx
        obtain ⟨h1, h2⟩ := mem_product.1 hx
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (h _ h1 _ h2).1⟩,
          mem_filter.2 ⟨mem_univ _, (h _ h1 _ h2).2.1⟩⟩

theorem dyadic_cyclic (hK : 1 ≤ K) (hm : 0 < m) (next : Equiv.Perm (Row (K + 1)))
    (hn : IsCyclicOrder next) : 2 ^ (K + 1) ≤
      2 * {i | mass Prod.fst (m * 2 ^ K) (dyadic K kind) i (next i) ≤ 1 / 2}.ncard := by
  set B : Finset (Row (K + 1)) := {i | sep (K + 1) i (next i) = 1}
  -- a row and the next one are not both in `B`
  have h1 : ∀ i ∈ B, next i ∉ B := by
    intro i hi hi'
    have e1 := (mem_filter.1 hi).2
    have e2 := (mem_filter.1 hi').2
    rw [sep_comm] at e1
    have e3 := sep_one_unique _ _ _ _ e1 e2
    have hn' : next.IsCycleOn ((univ : Finset (Row (K + 1))) : Set (Row (K + 1))) := by
      rw [coe_univ]; exact hn
    have h2 := (hn'.pow_apply_eq (mem_univ i) (n := 2)).1 (by
      rw [pow_two, Equiv.Perm.mul_apply]; exact e3.symm)
    rw [card_univ, card_row] at h2
    have h3 := Nat.le_of_dvd (by norm_num) h2
    have h4 : 2 ^ 2 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : #B ≤ #Bᶜ := card_le_card_of_injOn next (fun i hi => by
    simpa using h1 i hi) (next.injective.injOn)
  have h3 : #B + #Bᶜ = 2 ^ (K + 1) := by rw [card_add_card_compl, card_row]
  have h4 : #Bᶜ ≤ {i | mass Prod.fst (m * 2 ^ K) (dyadic K kind) i (next i) ≤ 1 / 2}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)
    have hi' : sep (K + 1) i (next i) ≠ 1 := by simpa [B] using hi
    have := dyadic_conflicts_le hk hK _ _ hi'
    have hd : (0 : ℝ) < ((m * 2 ^ K : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < m * 2 ^ K)
    rw [Set.mem_ofPred_eq, mass, div_le_iff₀ (by positivity)]
    have h' : (2 : ℝ) * conflicts Prod.fst (dyadic K kind) i (next i) ≤ ((m * 2 ^ K : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast this
    linarith
  omega

theorem dyadic_surplus (hK : 1 ≤ K) (hm : 0 < m) :
    2 * Real.exp (0.093 * 2 ^ (K + 1)) * ((m * 2 ^ K : ℕ) : ℝ) ^ 2 ^ (K + 1) <
      #(transversals Prod.fst (dyadic K kind)) := by
  rw [card_transversals_dyadic hk]
  have h := exp_lt_W K hK
  have h1 : Real.exp (0.093 * 2 ^ (K + 1)) = Real.exp (0.093 * 2 ^ K) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (0.093 * 2 ^ (K + 1)) < W 1 K (1 / 2) ^ 2 := by
    rw [h1]; exact pow_lt_pow_left₀ h (Real.exp_pos _).le (by norm_num)
  have hd : (0 : ℝ) < ((m * 2 ^ K : ℕ) : ℝ) ^ 2 ^ (K + 1) := by
    have : (0 : ℝ) < ((m * 2 ^ K : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < m * 2 ^ K)
    positivity
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_left h2 (by positivity)

end Uncontract

namespace Uncontract

/-! ## Four rows, `d = 2` -/

/-- The conflicts between two of the four rows for `d = 2`. -/
def four (r s : Row 2) : ℕ := if sep 2 r s = 0 then 0 else if sep 2 r s = 1 then 4 else 2

/-- One of the four rows. -/
def first : Row 2 := (false, false, ())

theorem four_cut : ∀ T : Finset (Row 2), T.Nonempty → (univ.filter (· ∉ T)).Nonempty →
    8 ≤ ∑ r ∈ T, ∑ s ∈ univ.filter (· ∉ T), four r s := by decide +kernel

theorem four_least : ∑ r ∈ univ.filter (· = first), ∑ s ∈ univ.filter (· ≠ first), four r s = 8 := by
  decide +kernel

theorem dyadic_four {Λ : Type} [Fintype Λ] {kind : Λ → ℕ} (hk : Kinds 1 1 kind) :
    IsLeast {c | ∃ S, IsCut S ∧ crossing Prod.fst (dyadic 1 kind) S = c} 8 := by
  have h : ∀ r s : Row 2, conflicts Prod.fst (dyadic 1 kind) r s = four r s := by
    intro r s
    rw [dyadic_conflicts hk, four]
    have := sep_le 2 r s
    change (if sep 2 r s = 2 then _ else _) + (if sep 2 r s = 0 then _ else (1 * 2 ^ (2 - sep 2 r s)) ^ 2)
      = _
    generalize sep 2 r s = l at this
    interval_cases l <;> rfl
  have h' : ∀ S : Set (Row 2), crossing Prod.fst (dyadic 1 kind) S =
      ∑ r with r ∈ S, ∑ s with s ∉ S, four r s := by
    intro S
    rw [crossing_eq]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => h r s
  constructor
  · refine ⟨{r | r = first}, ⟨⟨first, rfl⟩, (true, true, ()), ?_⟩, ?_⟩
    · intro h; exact absurd (congrArg Prod.fst h) (by decide)
    · rw [h', ← four_least]
      refine sum_congr (by ext; simp) fun r _ => ?_
      exact sum_congr (by ext; simp) fun s _ => rfl
  · rintro _ ⟨S, ⟨⟨a, ha⟩, b, hb⟩, rfl⟩
    rw [h']
    refine (four_cut (univ.filter (· ∈ S)) ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩).trans ?_
    refine le_of_eq (sum_congr rfl fun r _ => ?_)
    exact sum_congr (by ext; simp) fun s _ => rfl

/-- Labels with the required numbers of kinds. -/
theorem exists_kinds (K m : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (kind : Λ → ℕ), Kinds K m kind := by
  refine ⟨Σ i : Fin (K + 2), Fin (cnt K m i), inferInstance, fun a => a.1, ?_, ?_⟩
  · intro a; have := a.1.2; omega
  · intro i hi
    have h : ({a | (a.1 : ℕ) = i} : Finset (Σ i : Fin (K + 2), Fin (cnt K m i))) =
        univ.map (Function.Embedding.sigmaMk (β := fun i : Fin (K + 2) => Fin (cnt K m i))
          ⟨i, by omega⟩) := by
      ext ⟨⟨j, hj⟩, x⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro rfl; exact ⟨x, rfl⟩
      · rintro ⟨y, h⟩
        exact (congrArg (fun a => (a.1 : ℕ)) h).symm
    rw [h, card_map, card_univ, Fintype.card_fin]

theorem eq_two {K m : ℕ} (hK : 1 ≤ K) (h : m * 2 ^ K = 2) : K = 1 ∧ m = 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  rw [pow_succ, ← mul_assoc] at h
  have h' : m * 2 ^ L = 1 := by omega
  have h1 : m = 1 := Nat.dvd_one.1 ⟨_, h'.symm⟩
  have h2 : 2 ^ L = 1 := Nat.dvd_one.1 ⟨m, by rw [mul_comm]; exact h'.symm⟩
  refine ⟨?_, h1⟩
  cases L with
  | zero => rfl
  | succ L => rw [pow_succ] at h2; omega

/-- **Theorem 2.** -/
theorem theoremTwo : TheoremTwo := by
  intro k d hk2 hd ⟨m, hm⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_comm] at hm
  subst hm
  have hK : 1 ≤ K := by omega
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  obtain ⟨Λ, _, kind, hk⟩ := exists_kinds K m
  refine ⟨Row (K + 1), Row (K + 1) × Λ, inferInstance, inferInstance, Prod.fst, dyadic K kind,
    card_row _, dyadic_isSystem hk, dyadic_degree hk, C_dyadic hk hm, ?_, ?_, dyadic_cyclic hk hK hm,
    dyadic_surplus hk hK hm⟩
  · intro S hS
    have h := dyadic_cut hk S hS
    refine ⟨h, ?_⟩
    have h2 : 2 ≤ m * 2 ^ K := by
      have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      nlinarith
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · obtain ⟨rfl, rfl⟩ := eq_two hK h3.symm
      have := (dyadic_four hk).2 ⟨S, hS, rfl⟩
      omega
    · nlinarith
  · intro h
    obtain ⟨rfl, rfl⟩ := eq_two hK h
    exact dyadic_four hk

end Uncontract
