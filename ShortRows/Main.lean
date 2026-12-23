module

public import ShortRows.Count
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The theorems for graphs

Rows with too few labels, and transversals through a given label in full rows.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

/-- The edges between different rows. -/
def cross {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r)) (v u : Σ r, L r) : Prop :=
  u.1 ≠ v.1 ∧ G.Adj v u

theorem card_filter_cross {R : Type*} {L : R → Type*} [Fintype (Σ r, L r)]
    (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) :
    #{u | cross G v u} = {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext u
  rw [coe_filter_univ]; rfl

theorem card_filter_fst {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)] (r : R) :
    #{v : Σ r, L r | v.1 = r} = Nat.card (L r) := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.sigmaSubtype r)

/-- Independent transversals as sets of labels and as functions. -/
theorem card_full_le_ncard {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) :
    #(univ.filter (Full (Sigma.fst : (Σ r, L r) → R) (cross G))) ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  let f : (∀ r, L r) → Finset (Σ r, L r) := fun x ↦ univ.image fun r ↦ ⟨r, x r⟩
  have hsub : (univ.filter (Full (Sigma.fst : (Σ r, L r) → R) (cross G)) : Set (Finset (Σ r, L r)))
      ⊆ f '' {x | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} := by
    intro Y hY
    have hY : Full Sigma.fst (cross G) Y := by simpa using hY
    choose g hg hgr using hY.2
    have hx : ∀ r, ∃ a : L r, (⟨r, a⟩ : Σ r, L r) ∈ Y := fun r ↦ by
      have h1 := hg r
      have h2 := hgr r
      generalize g r = w at h1 h2
      obtain ⟨s, a⟩ := w
      obtain rfl : s = r := h2
      exact ⟨a, h1⟩
    choose x hx using hx
    refine ⟨x, fun r s hrs e ↦ (hY.1 _ (hx r) _ (hx s)).1 ⟨hrs.symm, e⟩, ?_⟩
    ext v
    simp only [f, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; exact hx r
    · intro hv
      exact ⟨v.1, (hY.1 _ (hx v.1) _ hv).2 rfl⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- If the rows have at most `2 d` labels each and at least `2 d (n - 1) + k` in all, there are at
least `k d ^ (n - 1) / 14000 ^ n` independent transversals. -/
theorem mul_pow_le_count {R : Type*} [Fintype R] [Nonempty R] {L : R → Type*}
    [∀ r, Finite (L r)] (d k : ℕ) (size : ∀ r, Nat.card (L r) ≤ 2 * d)
    (total : 2 * d * (Fintype.card R - 1) + k ≤ ∑ r, Nat.card (L r))
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    k * d ^ (Fintype.card R - 1) ≤ 14000 ^ Fintype.card R *
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  have := fun r ↦ Fintype.ofFinite (L r)
  set n := Fintype.card R with hn
  have hn0 : 0 < n := Fintype.card_pos
  set C := {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} with hC
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hmul : 2 * d * n = 2 * d * (n - 1) + 2 * d := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    ring
  have hle : ∑ r, Nat.card (L r) ≤ 2 * d * n := by
    calc _ ≤ ∑ _r : R, 2 * d := sum_le_sum fun r _ ↦ size r
      _ = _ := by simp [hn, mul_comm]
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp only [mul_zero, zero_mul, zero_add] at hle total; omega
    · exact h
  obtain ⟨κ, hκ⟩ : ∃ κ, ∑ r, Nat.card (L r) = 2 * d * (n - 1) + κ := Nat.exists_eq_add_of_le
    (le_trans (Nat.le_add_right _ _) total)
  have hkκ : k ≤ κ := by omega
  have h : Short (Sigma.fst : (Σ r, L r) → R) (cross G) d κ :=
    { symm := fun u v h ↦ ⟨h.1.symm, h.2.symm⟩
      ne := fun u v h ↦ h.1.symm
      degree := fun v ↦ (card_filter_cross G v).trans_le (degree v)
      size := fun r ↦ (card_filter_fst r).trans_le (size r)
      total := by
        rw [Fintype.card_sigma]
        simp only [Nat.card_eq_fintype_card] at hκ
        rw [hκ, ← hn, hmul]; ring
      hd := hd
      hκ := by omega }
  have hcount := h.count
  rw [← hn] at hcount
  have hM := card_full_le_ncard G
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : (k : ℝ) * d ^ (n - 1) ≤ 14000 ^ n * C.ncard := by
    calc (k : ℝ) * d ^ (n - 1) ≤ κ * d ^ (n - 1) := by gcongr
      _ = (κ : ℝ) / d * d ^ n := by
          conv_rhs => rw [show n = n - 1 + 1 by omega, pow_succ]
          field_simp
      _ ≤ _ := hcount
      _ ≤ _ := by gcongr
  exact_mod_cast hreal

/-- In rows with `2 d` labels, every label lies in at least `(d / 14000) ^ (n - 1)` independent
transversals. -/
theorem pow_le_count_through {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Finite (L r)] (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) (v : Σ r, L r) :
    d ^ (Fintype.card R - 1) ≤ 14000 ^ (Fintype.card R - 1) *
      {x : ∀ r, L r | x v.1 = v.2 ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  obtain ⟨r₀, a⟩ := v
  have := fun r ↦ Fintype.ofFinite (L r)
  set C := {x : ∀ r, L r | x r₀ = a ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩} with hC
  have hd : 0 < d := by
    have : 0 < Nat.card (L r₀) := Nat.card_pos_iff.mpr ⟨⟨a⟩, inferInstance⟩
    rw [size r₀] at this; omega
  -- the other rows, without the neighbours of the given label
  let R' := {r : R // r ≠ r₀}
  let L' : R' → Type _ := fun r ↦ {b : L r // ¬ G.Adj ⟨r₀, a⟩ ⟨r, b⟩}
  let ext : (∀ r, L' r) → ∀ r, L r := fun y r ↦
    if h : r = r₀ then h ▸ a else (y ⟨r, h⟩).1
  have ext₀ : ∀ y, ext y r₀ = a := fun y ↦ by simp [ext]
  have ext₁ : ∀ y (r : R'), ext y r = (y r).1 := fun y r ↦ dite_eq_right r.2
  have hR' : Fintype.card R' = Fintype.card R - 1 := by simp [R', Fintype.card_subtype_compl]
  let ι : (Σ r, L' r) → Σ r, L r := fun u ↦ ⟨u.1, u.2.1⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨r, hr⟩, b, hb⟩ ⟨⟨s, hs⟩, c, hc⟩ e
    simp only [ι, Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    rfl
  let G' : SimpleGraph (Σ r, L' r) := G.comap ι
  have hinj : Function.Injective ext := by
    intro y z e
    funext r
    exact Subtype.ext (by rw [← ext₁, ← ext₁, e])
  have hcount : {y : ∀ r, L' r | ∀ r s, r ≠ s → ¬ G'.Adj ⟨r, y r⟩ ⟨s, y s⟩}.ncard ≤ C.ncard := by
    rw [← Set.ncard_image_of_injective _ hinj]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨ext₀ y, fun r s hrs ↦ ?_⟩
    by_cases hr : r = r₀
    · subst hr
      rw [ext₀, ext₁ y ⟨s, hrs.symm⟩]
      exact (y ⟨s, hrs.symm⟩).2
    by_cases hs : s = r₀
    · subst hs
      rw [ext₀, ext₁ y ⟨r, hrs⟩]
      exact fun e ↦ (y ⟨r, hrs⟩).2 e.symm
    rw [ext₁ y ⟨r, hr⟩, ext₁ y ⟨s, hs⟩]
    exact hy ⟨r, hr⟩ ⟨s, hs⟩ fun e ↦ hrs (congrArg Subtype.val e)
  refine le_trans ?_ (Nat.mul_le_mul_left _ hcount)
  rcases isEmpty_or_nonempty R' with hE | hN
  · have h0 : Fintype.card R - 1 = 0 := by rw [← hR', Fintype.card_eq_zero]
    have : {y : ∀ r, L' r | ∀ r s, r ≠ s → ¬ G'.Adj ⟨r, y r⟩ ⟨s, y s⟩} = Set.univ :=
      Set.eq_univ_of_forall fun y r ↦ isEmptyElim r
    rw [h0, this, Set.ncard_univ, pow_zero, pow_zero, one_mul]
    exact Nat.card_pos
  have hsize : ∀ r : R', Nat.card (L' r) ≤ 2 * d := fun r ↦
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (size r).le
  have htotal : 2 * d * (Fintype.card R' - 1) + d ≤ ∑ r, Nat.card (L' r) := by
    let N : Finset (Σ r, L r) := univ.filter fun u ↦ u.1 ≠ r₀ ∧ G.Adj ⟨r₀, a⟩ u
    have hNd : #N ≤ d := by
      refine le_trans (le_of_eq ?_) (degree ⟨r₀, a⟩)
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [N]
    have h1 : #(univ.filter fun u : Σ r, L r ↦ u.1 ≠ r₀) = 2 * d * Fintype.card R' := by
      have : (univ.filter fun u : Σ r, L r ↦ u.1 ≠ r₀)
          = (univ.filter fun r ↦ r ≠ r₀).sigma fun _ ↦ univ := by
        ext u; simp
      rw [this, card_sigma]
      have h2 : ∀ r, #(univ : Finset (L r)) = 2 * d := fun r ↦ by
        rw [card_univ, ← Nat.card_eq_fintype_card, size r]
      simp_rw [h2]
      rw [sum_const, smul_eq_mul, mul_comm, ← Fintype.card_subtype]
    have h3 : #(univ.filter fun u : Σ r, L r ↦ u.1 ≠ r₀) ≤ #N + ∑ r, Nat.card (L' r) := by
      have h4 : ∑ r, Nat.card (L' r) = #(univ.image ι) := by
        rw [card_image_of_injective _ hι, card_univ, Fintype.card_sigma]
        simp only [Nat.card_eq_fintype_card]
      rw [h4]
      refine (card_le_card fun u hu ↦ ?_).trans (card_union_le _ _)
      have hu' : u.1 ≠ r₀ := by simpa using hu
      by_cases e : G.Adj ⟨r₀, a⟩ u
      · exact mem_union_left _ (by simp [N, hu', e])
      · exact mem_union_right _ (mem_image.mpr ⟨⟨⟨u.1, hu'⟩, u.2, e⟩, mem_univ _, rfl⟩)
    have hpos : 0 < Fintype.card R' := Fintype.card_pos
    have h5 : 2 * d * Fintype.card R' = 2 * d * (Fintype.card R' - 1) + 2 * d := by
      conv_lhs => rw [show Fintype.card R' = Fintype.card R' - 1 + 1 by omega]
      ring
    omega
  have hdeg : ∀ u, {w | w.1 ≠ u.1 ∧ G'.Adj u w}.ncard ≤ d := by
    intro u
    rw [← Set.ncard_image_of_injective _ hι]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (degree (ι u))
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨fun e ↦ h1 (Subtype.ext e), h2⟩
  have key := mul_pow_le_count d d hsize htotal G' hdeg
  rw [hR'] at key htotal
  rw [← hR'] at key ⊢
  refine le_trans (le_of_eq ?_) key
  conv_lhs => rw [show Fintype.card R' = Fintype.card R' - 1 + 1 by
    have : 0 < Fintype.card R' := Fintype.card_pos
    omega]
  rw [pow_succ, mul_comm]

end ShortRows
