module

public import Transversals.Bernoulli
public import ConstantTen.Search

@[expose] public section

/-!
# One stage of the random palette

Every label is marked with probability `1 - exp (-k / (2 * d))`, independently. With high
probability moves that only install marked labels lead from `X` to a transversal in which at most
`δ * n` rows keep an unmarked label. Otherwise there is a certificate (`Closed.search`). It is
coded by the set `R` of unmarked rows and the function `f` that maps every centre to the set of its
blockers, and all other labels to the empty set.
-/

namespace ConstantTen

open Finset Function Transversals Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {P : Finset (ι × κ)} {X : ι → κ} {k δ : ℝ}

noncomputable section

/-- The probability of a mark. -/
def markProb (d : ℕ) (k : ℝ) : ℝ := 1 - exp (-(k / (2 * d)))

theorem markProb_bounds (hd : 1 ≤ d) (hk : 0 ≤ k) :
    0 ≤ markProb d k ∧ markProb d k ≤ 1 ∧ 2 * d * markProb d k ≤ k := by
  have hd' : (0 : ℝ) < 2 * d := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                   linarith
  unfold markProb
  refine ⟨sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))),
    sub_le_self _ (exp_pos _).le, ?_⟩
  rw [mul_comm]
  apply (le_div_iff₀ hd').1
  linarith [add_one_le_exp (-(k / (2 * d)))]

/-- Moves that only install marked labels leave at most `b` unmarked rows. -/
def Good (F : Finset (ι → κ)) (X : ι → κ) (b : ℝ) (P : Finset (ι × κ)) : Prop :=
  ∃ Y ∈ F, (∀ i ∈ unmarked P Y, Y i = X i) ∧ (#(unmarked P Y) : ℝ) ≤ b

abbrev Code (ι κ : Type) := Finset ι × (ι × κ → Finset (ι × κ))

def centres (f : ι × κ → Finset (ι × κ)) : Finset (ι × κ) := {v | (f v).Nonempty}
def blockers (f : ι × κ → Finset (ι × κ)) : Finset (ι × κ) := univ.biUnion f
def total (f : ι × κ → Finset (ι × κ)) : ℕ := ∑ v, #(f v)

/-- The labels in the rows of the certificate that have no neighbour in it. -/
def uncovered (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (X : ι → κ) (c : Code ι κ) :
    Finset (ι × κ) :=
  {v | v.1 ∈ c.1 ∪ (blockers c.2).image Prod.fst ∧
    ∀ x ∈ centres c.2 ∪ blockers c.2 ∪ c.1.image fun i ↦ (i, X i), ¬ G.Adj v x}

structure Valid (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ) (b : ℝ)
    (c : Code ι κ) : Prop where
  many : b ≤ #c.1
  rows : #((blockers c.2).image Prod.fst) = total c.2
  disj : c.1 ⊆ ((blockers c.2).image Prod.fst)ᶜ
  card : #(centres c.2 ∪ blockers c.2) = #(centres c.2) + total c.2
  free : d * #c.1 ≤ #(uncovered G X c)

theorem Closed.exists_code (h : Closed G d F) (hX : X ∈ F) {b : ℝ} (hP : ¬ Good F X b P) :
    ∃ c : Code ι κ, (∀ v, c.2 v ⊆ ({w | G.Adj v w} : Finset (ι × κ))) ∧ Valid G d X b c ∧
      centres c.2 ∪ blockers c.2 ⊆ P ∧ Disjoint P (uncovered G X c) := by
  obtain ⟨Y, hY, hYX, S, A, cert⟩ := h.search hX P
  let f (v : ι × κ) : Finset (ι × κ) := if v ∈ A then (bl G Y v).image fun j ↦ (j, Y j) else ∅
  have inj : Injective fun j ↦ (j, Y j) := fun _ _ e ↦ (Prod.mk.inj e).1
  have hc : centres f = A := by
    ext v
    by_cases hv : v ∈ A
    · obtain ⟨j, hj⟩ := cert.blocked v hv
      simpa [centres, f, hv] using ⟨j, mem_bl.2 hj⟩
    · simp [centres, f, hv]
  have hmem (x) : x ∈ blockers f ↔ ∃ j ∈ S \ unmarked P Y, (j, Y j) = x := by
    simp only [blockers, mem_biUnion, mem_univ, true_and, f, mem_sdiff]
    constructor
    · rintro ⟨v, hv⟩
      split_ifs at hv with hvA
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
        exact ⟨j, (cert.blocks j).2 ⟨v, hvA, mem_bl.1 hj⟩, rfl⟩
      · simp at hv
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨a, ha, haj⟩ := (cert.blocks j).1 hj
      exact ⟨a, by rw [ite_eq_left ha]; exact mem_image_of_mem _ (mem_bl.2 haj)⟩
  have hb : blockers f = (S \ unmarked P Y).image fun j ↦ (j, Y j) := by
    ext x; rw [hmem, mem_image]
  have hr : (blockers f).image Prod.fst = S \ unmarked P Y := by
    rw [hb, image_image]
    exact image_id
  have hsize : total f = #(S \ unmarked P Y) := by
    rw [← card_image_of_injective (S \ unmarked P Y) inj, ← hb, blockers, card_biUnion]
    · rfl
    intro v _ w _ hvw
    refine disjoint_left.2 fun x hx hx' ↦ hvw ?_
    simp only [f] at hx hx'
    split_ifs at hx hx' with hv hw <;> simp at hx hx'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (by simpa using hx : x ∈ (bl G Y v).image fun j ↦ (j, Y j))
    obtain ⟨j', hj', e⟩ := hx'
    obtain rfl : j' = j := (Prod.mk.inj e).1
    exact cert.uniq j' v hv w hw (mem_bl.1 hj) hj'
  have hdis : Disjoint A (blockers f) := by
    refine disjoint_left.2 fun a ha ha' ↦ ?_
    obtain ⟨j, -, rfl⟩ := (hmem a).1 ha'
    obtain ⟨i, hi⟩ := cert.blocked _ ha
    exact h.indep Y hY j i hi
  have hcard : #(centres f ∪ blockers f) = #(centres f) + total f := by
    rw [hc, card_union_of_disjoint hdis, hb, card_image_of_injective _ inj, hsize]
  have hSR : unmarked P Y ∪ (S \ unmarked P Y) = S := union_sdiff_of_subset cert.sub
  refine ⟨(unmarked P Y, f), fun v x hx ↦ ?_, ⟨?_, ?_, ?_, hcard, ?_⟩, ?_, ?_⟩
  · simp only [f] at hx
    split_ifs at hx
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      simpa using mem_bl.1 hj
    · simp at hx
  · by_contra! hcon
    exact hP ⟨Y, hY, hYX, hcon.le⟩
  · exact (congrArg card hr).trans hsize.symm
  · show unmarked P Y ⊆ ((blockers f).image Prod.fst)ᶜ
    rw [hr]
    intro i hi
    simp only [mem_compl, mem_sdiff, not_and, not_not]
    exact fun _ ↦ hi
  · -- counting neighbours
    let D := centres f ∪ blockers f ∪ (unmarked P Y).image fun i ↦ (i, X i)
    have h1 : S ×ˢ (univ : Finset κ) ⊆
        uncovered G X (unmarked P Y, f) ∪ D.biUnion fun x ↦ {w | G.Adj x w} := by
      intro v hv
      by_cases e : ∀ x ∈ D, ¬ G.Adj v x
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_, e⟩)
        show v.1 ∈ unmarked P Y ∪ (blockers f).image Prod.fst
        rw [hr, hSR]
        exact (mem_product.1 hv).1
      · push Not at e
        obtain ⟨x, hx, hvx⟩ := e
        exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, by simpa using hvx.symm⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul D _ d fun x _ ↦ h.degree x) _))
    rw [card_product, card_univ, h.size] at h2
    have h3 : #D ≤ #(centres f) + total f + #(unmarked P Y) :=
      (card_union_le _ _).trans (Nat.add_le_add hcard.le card_image_le)
    have h4 : #(centres f) ≤ total f := by
      rw [centres, card_filter]
      exact sum_le_sum fun v _ ↦ by split_ifs with e <;> [exact card_pos.2 e; exact Nat.zero_le _]
    have h5 : #S = #(unmarked P Y) + total f := by
      rw [hsize, ← card_union_of_disjoint disjoint_sdiff, hSR]
    have h6 := Nat.mul_le_mul_right d h3
    have h7 := Nat.mul_le_mul_right d h4
    show d * #(unmarked P Y) ≤ _
    rw [h5] at h2
    nlinarith
  · refine union_subset (hc.trans_subset cert.marked) fun x hx ↦ ?_
    obtain ⟨j, hj, rfl⟩ := (hmem x).1 hx
    simpa using (mem_sdiff.1 hj).2
  · refine disjoint_left.2 fun v hv hv' ↦ ?_
    obtain ⟨-, hvS, hvD⟩ := mem_filter.1 hv'
    simp only [hr, hSR, hc] at hvS hvD
    rcases cert.cover v hv hvS with ⟨i, hi, e⟩ | ⟨a, ha, e⟩
    · by_cases hiR : i ∈ unmarked P Y
      · refine hvD (i, X i) (mem_union_right _ (mem_image_of_mem _ hiR)) ?_
        rwa [← hYX i hiR]
      · exact hvD _ (mem_union_left _ (mem_union_right _
          ((hmem _).2 ⟨i, mem_sdiff.2 ⟨hi, hiR⟩, rfl⟩))) e
    · exact hvD a (mem_union_left _ (mem_union_left _ ha)) e

/-- The union bound. -/
theorem cover_weight {α β : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (A : Finset α) (C : Finset β) (event : β → Finset α)
    (hc : ∀ a ∈ A, ∃ c ∈ C, a ∈ event c) :
    ∑ a ∈ A, w a ≤ ∑ c ∈ C, ∑ a ∈ event c, w a := by
  have hf (a : α) (c : β) : 0 ≤ if a ∈ event c then w a else 0 := by split_ifs <;> simp [hw]
  calc
    _ ≤ ∑ a ∈ A, ∑ c ∈ C, if a ∈ event c then w a else 0 := by
      refine sum_le_sum fun a ha ↦ ?_
      obtain ⟨c, hc, he⟩ := hc a ha
      have := single_le_sum (f := fun c ↦ if a ∈ event c then w a else 0) (fun b _ ↦ hf a b) hc
      simpa only [ite_eq_left he] using this
    _ ≤ ∑ a, ∑ c ∈ C, if a ∈ event c then w a else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ ↦ sum_nonneg fun c _ ↦ hf a c
    _ = _ := by
      rw [sum_comm]
      simp

/-- The sum over all sets of blockers of one label. -/
theorem sum_blockers {α : Type} [DecidableEq α] (N : Finset α) (p m : ℝ) :
    ∑ β ∈ N.powerset, (if β.Nonempty then p else 1) * m ^ #β = 1 + p * ((1 + m) ^ #N - 1) := by
  have h1 : ∑ β ∈ N.powerset, m ^ #β = (1 + m) ^ #N := by
    have := sum_pow_mul_eq_add_pow m 1 N
    simpa [add_comm] using this
  rw [← h1, ← sum_erase_add _ _ (empty_mem_powerset N), ← sum_erase_add (a := ∅) _ (fun β ↦ m ^ #β)
    (empty_mem_powerset N)]
  simp only [Finset.not_nonempty_empty, ite_false, card_empty, pow_zero,
    add_sub_cancel_right, mul_one]
  rw [add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun β hβ ↦ by
    rw [ite_eq_left (ne_empty_iff_nonempty.1 (ne_of_mem_erase hβ))]

/-- The exponent of the failure probability, per row. -/
def exponent (δ k : ℝ) : ℝ :=
  -(k * δ / 2) - δ * log 50 + (1 - δ) * log (k ^ 2 / 102) + log 51 + (1 + 1 / k)

variable (h : Closed G d F)
include h

/-- The bound for all certificates with the same centres and blockers. -/
theorem Closed.sum_codes_le (hk : 11 ≤ k) :
    ∑ f ∈ Fintype.piFinset fun v ↦ ({w | G.Adj v w} : Finset (ι × κ)).powerset,
      markProb d k ^ (#(centres f) + total f) * (2 / k ^ 2) ^ total f ≤
        exp (Fintype.card ι * (1 + 1 / k)) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨hp, hp1, hpk⟩ := markProb_bounds h.pos hk0.le
  set p := markProb d k
  let m := p * (2 / k ^ 2)
  have hm : 0 ≤ m := by positivity
  have hd := h.d_pos
  have hterm (f : ι × κ → Finset (ι × κ)) :
      p ^ (#(centres f) + total f) * (2 / k ^ 2) ^ total f =
        ∏ v, (if (f v).Nonempty then p else 1) * m ^ #(f v) := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, pow_add, mul_assoc, ← mul_pow, ← prod_filter,
      prod_const]
    rfl
  have hexp : exp (d * m) - 1 ≤ 1 / k + (1 / k) ^ 2 := by
    have h1 : d * m ≤ 1 / k := by
      have : d * m = (2 * d * p) / k ^ 2 := by simp only [m]; ring
      rw [this, div_le_div_iff₀ (by positivity) hk0]
      nlinarith
    have h2 : |1 / k| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hk0]
      linarith
    have h3 := (abs_le.1 (abs_exp_sub_one_sub_id_le h2)).2
    have h4 := exp_le_exp.2 h1
    linarith
  have hv (v : ι × κ) : 1 + p * ((1 + m) ^ #{w | G.Adj v w} - 1) ≤
      exp (p * (1 / k + (1 / k) ^ 2)) := by
    have h1 : (1 + m) ^ #{w | G.Adj v w} ≤ exp (d * m) := by
      calc
        _ ≤ (1 + m) ^ d := pow_le_pow_right₀ (by linarith) (h.degree v)
        _ ≤ exp m ^ d := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp m]) _
        _ = _ := (exp_natCast_mul _ _).symm
    have h2 := mul_le_mul_of_nonneg_left ((sub_le_sub_right h1 1).trans hexp) hp
    linarith [add_one_le_exp (p * (1 / k + (1 / k) ^ 2))]
  simp only [hterm]
  rw [← prod_univ_sum (fun v ↦ ({w | G.Adj v w} : Finset (ι × κ)).powerset)
    fun _ β ↦ (if β.Nonempty then p else 1) * m ^ #β]
  simp only [sum_blockers]
  calc
    _ ≤ ∏ _v : ι × κ, exp (p * (1 / k + (1 / k) ^ 2)) := by
      refine prod_le_prod₀ (fun v _ ↦ ?_) fun v _ ↦ hv v
      have : 1 ≤ (1 + m) ^ #{w | G.Adj v w} := one_le_pow₀ (by linarith)
      nlinarith
    _ = exp (Fintype.card ι * (2 * d * p * (1 / k + (1 / k) ^ 2))) := by
      rw [prod_const, card_univ, Fintype.card_prod, h.size, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      rw [exp_le_exp]
      gcongr
      calc
        _ ≤ k * (1 / k + (1 / k) ^ 2) := by gcongr
        _ = _ := by field_simp

theorem Closed.bad_le (hX : X ∈ F) (hk : 11 ≤ k)
    [DecidablePred fun P ↦ ¬ Good F X (δ * Fintype.card ι) P] :
    ∑ P with ¬ Good F X (δ * Fintype.card ι) P, bern (markProb d k) P ≤
      exp (Fintype.card ι * exponent δ k) := by
  classical
  have hk0 : 0 < k := by linarith
  obtain ⟨hp, hp1, hpk⟩ := markProb_bounds h.pos hk0.le
  have hd := h.d_pos
  set p := markProb d k with hpdef
  set N := Fintype.card ι
  set l := k ^ 2 / 102
  have hl : 1 ≤ l := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hl0 : 0 < l := by linarith
  let Q := Fintype.piFinset fun v ↦ ({w | G.Adj v w} : Finset (ι × κ)).powerset
  let event (c : Code ι κ) : Finset (Finset (ι × κ)) :=
    if Valid G d X (δ * N) c then
      univ.filter fun P ↦ centres c.2 ∪ blockers c.2 ⊆ P ∧ Disjoint P (uncovered G X c)
    else ∅
  refine (cover_weight _ (bern_nonneg hp hp1) _ (univ ×ˢ Q) event fun P hP ↦ ?_).trans ?_
  · have hP' : ¬ Good F X (δ * N) P := by simpa using hP
    obtain ⟨c, hc, hv, hT, hW⟩ := h.exists_code hX hP'
    refine ⟨c, mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun v ↦ mem_powerset.2 (hc v)⟩, ?_⟩
    simp only [event, ite_eq_left hv, mem_filter, mem_univ, true_and]
    exact ⟨hT, hW⟩
  -- the constant of all certificates
  let C := exp (N * (-(k * δ / 2) - δ * log 50 + (1 - δ) * log l))
  have one (f : ι × κ → Finset (ι × κ)) (R : Finset ι) :
      ∑ P ∈ event (R, f), bern p P ≤ if R ⊆ ((blockers f).image Prod.fst)ᶜ ∧
        #((blockers f).image Prod.fst) = total f then
          C * p ^ (#(centres f) + total f) * (50 ^ #R * (1 / l) ^ total f) else 0 := by
    by_cases hv : Valid G d X (δ * N) (R, f)
    swap
    · simp only [event, ite_eq_right hv, sum_empty]
      split_ifs <;> positivity
    rw [ite_eq_left ⟨hv.disj, hv.rows⟩]
    simp only [event, ite_eq_left hv]
    refine (bern_event hp hp1 _ _).trans ?_
    rw [hv.card]
    have hR : δ * N ≤ #R := hv.many
    have hb : (total f + #R : ℝ) ≤ N := by
      have h1 := card_le_card hv.disj
      have h2 := card_add_card_compl ((blockers f).image Prod.fst)
      have h3 := hv.rows
      have : total f + #R ≤ N := by simp only at h1 h3; omega
      exact_mod_cast this
    have e1 : (1 - p) ^ #(uncovered G X (R, f)) ≤ exp (-(k / 2 * #R)) := by
      have e : 1 - p = exp (-(k / (2 * d))) := by rw [hpdef, markProb, sub_sub_cancel]
      rw [e, ← exp_natCast_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
      have h1 : (d * #R : ℝ) ≤ #(uncovered G X (R, f)) := by exact_mod_cast hv.free
      calc
        k / 2 * #R = d * #R * (k / (2 * d)) := by field_simp
        _ ≤ _ := by gcongr
    have e2 : exp (-(k / 2 * #R)) ≤ C * (50 ^ #R * (1 / l) ^ total f) := by
      have e3 : (50 : ℝ) ^ #R = exp (#R * log 50) := by rw [exp_natCast_mul, exp_log (by norm_num)]
      have e4 : (1 / l) ^ total f = exp (-(total f * log l)) := by
        rw [← mul_neg, exp_natCast_mul, exp_neg, exp_log hl0, one_div]
      rw [e3, e4, ← exp_add, ← exp_add, exp_le_exp]
      have h50 : 0 ≤ log 50 := log_nonneg (by norm_num)
      have hll : 0 ≤ log l := log_nonneg hl
      have a1 := mul_le_mul_of_nonneg_right hR h50
      have a2 := mul_le_mul_of_nonneg_right
        (by linarith : (total f : ℝ) ≤ N - δ * N) hll
      have a3 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ k / 2)
      nlinarith
    calc
      _ ≤ p ^ (#(centres f) + total f) * (C * (50 ^ #R * (1 / l) ^ total f)) := by
        gcongr
        exact e1.trans e2
      _ = _ := by ring
  rw [sum_product_right]
  have two (f : ι × κ → Finset (ι × κ)) : ∑ R, ∑ P ∈ event (R, f), bern p P ≤
      C * 51 ^ N * (p ^ (#(centres f) + total f) * (2 / k ^ 2) ^ total f) := by
    refine (sum_le_sum fun R _ ↦ one f R).trans ?_
    by_cases hf : #((blockers f).image Prod.fst) = total f
    swap
    · simp only [hf, and_false, ite_false, sum_const_zero]
      positivity
    simp only [hf, and_true]
    rw [← sum_filter, ← mul_sum, ← sum_mul]
    have h1 : ({R | R ⊆ ((blockers f).image Prod.fst)ᶜ} : Finset (Finset ι)) =
        (((blockers f).image Prod.fst)ᶜ).powerset := by ext; simp
    have h2 : ∑ R ∈ (((blockers f).image Prod.fst)ᶜ).powerset, (50 : ℝ) ^ #R =
        51 ^ (N - total f) := by
      have := sum_pow_mul_eq_add_pow (50 : ℝ) 1 (((blockers f).image Prod.fst)ᶜ)
      rw [card_compl, hf] at this
      norm_num at this
      exact this
    have h3 : total f ≤ N := hf ▸ card_le_univ _
    have h4 : (51 : ℝ) ^ (N - total f) = 51 ^ N * (1 / 51) ^ total f := by
      rw [pow_sub₀ _ (by norm_num) h3, one_div, inv_pow]
    have h5 : (1 / 51 : ℝ) * (1 / l) = 2 / k ^ 2 := by
      simp only [l]
      field_simp
      norm_num
    rw [h1, h2, h4, mul_assoc (51 ^ N : ℝ), ← mul_pow, h5]
    exact le_of_eq (by ring)
  refine (sum_le_sum fun f _ ↦ two f).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.sum_codes_le hk) (by positivity)).trans_eq ?_
  have h51 : (51 : ℝ) ^ N = exp (N * log 51) := by rw [exp_natCast_mul, exp_log (by norm_num)]
  rw [h51, ← exp_add, ← exp_add, exponent]
  congr 1
  ring

end

end ConstantTen
