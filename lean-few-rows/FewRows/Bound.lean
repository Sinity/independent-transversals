module

public import FewRows.Soundness
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a certificate to independent transversals

* `two_div_le_of_proves`: the bound `2 / 2 ^ n` for the probability that one label from each of `n`
  weighted rows, chosen independently, are free of conflicts.
* `two_mul_pow_le_of_proves`: at least `2 * d ^ n` independent transversals, if every row has
  `2 * d` labels and every label has at most `d` neighbours in other rows.
-/

@[expose] public section

open Finset

namespace FewRows

variable {V : Type*} [Fintype V] {n : ℕ} [NeZero n]

namespace ConflictGraph

variable (G : ConflictGraph V (Fin n))

/-- Only the first places of the rows matter. -/
lemma sum_drawProb_first (π : Equiv.Perm (Fin n)) (g : (Fin n → V) → ℝ) :
    ∑ y : Fin n × Fin n → V, G.drawProb Prod.fst π y * g (fun r ↦ y (r, 0)) =
      ∑ z, (∏ r, G.prob (π r) (z r)) * g z := by
  classical
  rw [← sum_fiberwise univ (fun (y : Fin n × Fin n → V) (r : Fin n) ↦ y (r, 0))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], ← sum_mul]
  congr 1
  have : (univ.filter fun y : Fin n × Fin n → V ↦ (fun r ↦ y (r, 0)) = z) =
      Fintype.piFinset fun p ↦ if p.2 = 0 then {z p.1} else univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, Prod.forall]
    refine ⟨fun h a b ↦ ?_, fun h r ↦ by simpa using h r 0⟩
    split_ifs with hb
    · subst hb; simpa using h a
    · exact mem_univ _
  rw [this]
  unfold drawProb
  rw [← prod_univ_sum (fun p ↦ if p.2 = 0 then {z p.1} else univ)
    (fun (p : Fin n × Fin n) v ↦ G.prob (π p.1) v), Fintype.prod_prod_type]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [prod_eq_single_of_mem 0 (mem_univ _) fun k _ hk ↦ by simp [hk, sum_prob]]
  simp

/-- The mean of a function of the first places that does not depend on their order. -/
lemma placeMean_first (g : (Fin n → V) → ℝ) (hg : ∀ z (π : Equiv.Perm (Fin n)), g (z ∘ π) = g z) :
    G.placeMean (fun y ↦ g fun r ↦ y (r, 0)) =
      n.factorial * ∑ z, (∏ r, G.prob r (z r)) * g z := by
  have (π : Equiv.Perm (Fin n)) : ∑ z, (∏ r, G.prob (π r) (z r)) * g z =
      ∑ z, (∏ r, G.prob r (z r)) * g z := by
    rw [← (π.symm.arrowCongr (Equiv.refl V)).sum_comp]
    refine sum_congr rfl fun z _ ↦ ?_
    have e : (π.symm.arrowCongr (Equiv.refl V)) z = z ∘ π := by ext; simp
    rw [e, hg, ← Equiv.prod_comp π fun r ↦ G.prob r (z r)]
    rfl
  simp only [placeMean, mean, sum_drawProb_first, this, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

end ConflictGraph

section

variable {L : Fin n → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
/-- The conflict graph of a simple graph. Edges inside a row are left out. -/
noncomputable def ofSimpleGraph (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    ConflictGraph (Σ i, L i) (Fin n) where
  row := Sigma.fst
  weight := w
  c := fun u v ↦ if v.1 ≠ u.1 ∧ H.Adj u v then 1 else 0
  weight_nonneg := nonneg
  sum_row := fun r ↦ by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single r fun i hi ↦ by simp [hi]]
    simpa using total r
  c_eq := fun u v ↦ by split_ifs <;> simp
  c_symm := fun u v ↦ if_congr (by rw [H.adj_comm, ne_comm]) rfl rfl
  sum_c_le := fun u ↦ by simpa [sum_filter] using conflicts u

lemma placeMean_one (G : ConflictGraph V (Fin n)) : G.placeMean (fun _ ↦ 1) = n.factorial := by
  rw [G.placeMean_first (fun _ ↦ 1) fun _ _ ↦ rfl]
  have := prod_univ_sum (fun _ : Fin n ↦ (univ : Finset V)) fun r v ↦ G.prob r v
  simp only [G.sum_prob, prod_const_one, Fintype.piFinset_univ] at this
  simp [← this]

open scoped Classical in
omit [NeZero n] in
/-- Drawing one label from every row, free of conflicts. -/
lemma sum_prob_ofSimpleGraph (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    ∑ z : Fin n → Σ i, L i, (∏ r, (ofSimpleGraph nonneg total H conflicts).prob r (z r)) *
        (if ∀ i j, i ≠ j → (ofSimpleGraph nonneg total H conflicts).c (z i) (z j) = 0
          then 1 else 0) =
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  rw [sum_filter]
  symm
  refine Fintype.sum_of_injective (fun x i ↦ (⟨i, x i⟩ : Σ i, L i)) (fun x x' h ↦ ?_) _ _
    (fun z hz ↦ ?_) fun x ↦ ?_
  · ext i
    simpa using congrFun h i
  · have : ∃ i, (z i).1 ≠ i := by
      by_contra! hall
      refine hz ⟨fun i ↦ hall i ▸ (z i).2, funext fun i ↦ ?_⟩
      exact Sigma.ext (hall i).symm (by simp)
    obtain ⟨i, hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  · have : (if ∀ i j, i ≠ j → (ofSimpleGraph nonneg total H conflicts).c ⟨i, x i⟩ ⟨j, x j⟩ = 0
        then 1 else 0 : ℝ) = if ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩ then 1 else 0 := by
      refine if_congr (forall₃_congr fun i j hij ↦ ?_) rfl rfl
      simp [ofSimpleGraph, hij.symm]
    rw [this, mul_ite, mul_one, mul_zero]
    refine if_congr Iff.rfl (prod_congr rfl fun i _ ↦ ?_) rfl
    simp [ConflictGraph.prob, ofSimpleGraph]

open scoped Classical in
lemma goalMean_ofSimpleGraph (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    Certificate.goalMean (ofSimpleGraph nonneg total H conflicts) = n.factorial *
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  let G := ofSimpleGraph nonneg total H conflicts
  let f (z : Fin n → Σ i, L i) : ℝ := if ∀ i j, i ≠ j → G.c (z i) (z j) = 0 then 1 else 0
  have hf z (π : Equiv.Perm (Fin n)) : f (z ∘ π) = f z := by
    refine if_congr ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h _ _ (π.injective.ne hij)⟩ rfl rfl
    simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  unfold Certificate.goalMean
  have e1 : (fun y : Fin n × Fin n → Σ i, L i ↦
      ((pairs n).map fun e ↦ 1 - G.c (y (place n e.1)) (y (place n e.2))).prod) =
      fun y ↦ f fun r ↦ y (r, 0) := by
    ext y
    have hplace (r : Fin n) : place n (n * r) = (r, 0) := by
      simpa using place_mul_add (r, (0 : Fin n))
    have mem (e : ℕ × ℕ) : e ∈ pairs n ↔ ∃ r s : Fin n, r < s ∧ e = (n * r, n * s) := by
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨s, hs, r, hr, rfl⟩
        exact ⟨⟨r, hr.trans hs⟩, ⟨s, hs⟩, hr, rfl⟩
      · rintro ⟨r, s, hrs, rfl⟩
        exact ⟨s, s.2, r, hrs, rfl⟩
    by_cases hy : ∀ i j, i ≠ j → G.c (y (i, 0)) (y (j, 0)) = 0
    · simp only [f, ite_eq_left hy]
      refine List.prod_eq_one fun a ha ↦ ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, s, hrs, rfl⟩ := (mem e).mp he
      simp only [hplace, hy r s hrs.ne, sub_zero]
    · simp only [f, ite_eq_right hy]
      push Not at hy
      obtain ⟨i, j, hij, hc⟩ := hy
      have hc := (G.c_eq _ _).resolve_left hc
      refine List.prod_eq_zero (List.mem_map.mpr ?_)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨_, (mem _).mpr ⟨i, j, hlt, rfl⟩, by simp only [hplace, hc, sub_self]⟩
      · exact ⟨_, (mem _).mpr ⟨j, i, hlt, rfl⟩, by
          simp only [hplace, G.c_symm (y (j, 0)), hc, sub_self]⟩
  change G.placeMean _ = _
  rw [e1, G.placeMean_first f hf, sum_prob_ofSimpleGraph]

end

open scoped Classical in
/-- **A certificate implies the bound**, for rows with weights. -/
theorem two_div_le_of_proves {C : Certificate} {D g k a s : ℕ} {b : ℕ → ℕ}
    {l : List Term} (h : C.Proves n D g k b a l s) {L : Fin n → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ n ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  have bound := h.le_mean (ofSimpleGraph nonneg total H conflicts)
  rw [goalMean_ofSimpleGraph, placeMean_one, mul_comm] at bound
  exact le_of_mul_le_mul_left bound (by positivity)

section

variable {L : Fin n → Type*} [∀ i, Fintype (L i)] {d : ℕ}

omit [NeZero n] in
lemma sum_uniform (hd : 0 < d) (size : ∀ r, Nat.card (L r) = 2 * d) (r : Fin n) :
    ∑ _x : L r, 1 / (2 * d : ℝ) = 1 := by
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

open scoped Classical in
omit [NeZero n] in
lemma conflicts_uniform (hd : 0 < d) (H : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ H.Adj v u}.ncard ≤ d) (u : Σ r, L r) :
    ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, 1 / (2 * d : ℝ) ≤ 1 / 2 := by
  have := degree u
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
  have : ((#{v | v.1 ≠ u.1 ∧ H.Adj u v} : ℕ) : ℝ) ≤ d := by exact_mod_cast this
  linarith

omit [NeZero n] in
lemma sum_prod_uniform (p : (∀ r, L r) → Prop) [DecidablePred p] :
    ∑ x with p x, ∏ _r : Fin n, 1 / (2 * d : ℝ) = {x | p x}.ncard / (2 * d) ^ n := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
  rw [one_div_pow, mul_one_div]

end

open scoped Classical in
/-- The bound for rows of `2 * d` labels from the bound for weights. -/
theorem two_mul_pow_le_of_two_div_le {L : Fin n → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (H : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ H.Adj v u}.ncard ≤ d)
    (bound : ∀ [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ), (∀ v, 0 ≤ w v) →
      (∀ i, ∑ x, w ⟨i, x⟩ = 1) → (∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) →
      2 / 2 ^ n ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
        ∏ i, w ⟨i, x i⟩) :
    2 * d ^ n ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ H.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [NeZero.ne n]
  have (r : Fin n) : Finite (L r) := Nat.finite_of_card_ne_zero (by rw [size]; omega)
  have (r : Fin n) : Fintype (L r) := Fintype.ofFinite _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := bound (fun _ : Σ r, L r ↦ 1 / (2 * d : ℝ)) (fun _ ↦ by positivity)
    (sum_uniform hd size) (conflicts_uniform hd H degree)
  rw [sum_prod_uniform, div_le_div_iff₀ (by positivity) (by positivity), mul_pow] at this
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have : (2 * d ^ n : ℝ) ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ H.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  exact_mod_cast this

/-- **A certificate implies the bound**, for rows of `2 * d` labels. -/
theorem two_mul_pow_le_of_proves {C : Certificate} {D g k a s : ℕ} {b : ℕ → ℕ}
    {l : List Term} (h : C.Proves n D g k b a l s) {L : Fin n → Type*} (d : ℕ)
    (size : ∀ r, Nat.card (L r) = 2 * d) (H : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ H.Adj v u}.ncard ≤ d) :
    2 * d ^ n ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ H.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  two_mul_pow_le_of_two_div_le d size H degree fun w nonneg total conflicts ↦
    two_div_le_of_proves h w nonneg total H conflicts

end FewRows
