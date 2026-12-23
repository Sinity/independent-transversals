import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import FourRows.Data
import FourRows.Soundness

/-!
# From the certificate to independent transversals

* `three_div_le`: the bound `3 / 32` for the probability that one label from each of four weighted
  rows, chosen independently, are free of conflicts.
* `three_mul_pow_le_count`: at least `3 * r ^ 4 / 32` independent transversals, if every row has
  `r` labels and the neighbourhoods of two labels in conflict cover at most `r` labels.
-/

open Finset

namespace FourRows

variable {V : Type*} [Fintype V]

namespace ConflictGraph

variable (G : ConflictGraph V)

/-- Only the first places of the rows matter. -/
lemma sum_drawProb_first (π : Equiv.Perm (Fin 4)) (g : (Fin 4 → V) → ℝ) :
    ∑ y, G.drawProb π y * g (fun r ↦ y (0, r, 0)) = ∑ z, (∏ r, G.prob (π r) (z r)) * g z := by
  classical
  rw [← sum_fiberwise univ (fun (y : Place → V) (r : Fin 4) ↦ y (0, r, 0))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], ← sum_mul]
  congr 1
  have : (univ.filter fun y : Place → V ↦ (fun r ↦ y (0, r, 0)) = z) =
      Fintype.piFinset fun p ↦ if p.1 = 0 ∧ p.2.2 = 0 then {z p.2.1} else univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    refine ⟨fun h p ↦ ?_, fun h r ↦ by simpa using h (0, r, 0)⟩
    split_ifs with hp
    · obtain ⟨s, r, i⟩ := p
      obtain ⟨rfl, rfl⟩ := hp
      simpa using h r
    · exact mem_univ _
  rw [this]
  unfold drawProb
  rw [← prod_univ_sum (fun p : Place ↦ if p.1 = 0 ∧ p.2.2 = 0 then {z p.2.1} else univ)
    (fun p v ↦ G.prob (π p.2.1) v)]
  simp [Fintype.prod_prod_type, Fin.prod_univ_three, Fin.prod_univ_two, sum_prob]

/-- The mean of a function of the first places that does not depend on their order. -/
lemma mean_first (g : (Fin 4 → V) → ℝ) (hg : ∀ z (π : Equiv.Perm (Fin 4)), g (z ∘ π) = g z) :
    G.mean (fun y ↦ g fun r ↦ y (0, r, 0)) = 24 * ∑ z, (∏ r, G.prob r (z r)) * g z := by
  have (π : Equiv.Perm (Fin 4)) : ∑ z, (∏ r, G.prob (π r) (z r)) * g z =
      ∑ z, (∏ r, G.prob r (z r)) * g z := by
    rw [← (π.symm.arrowCongr (Equiv.refl V)).sum_comp]
    refine sum_congr rfl fun z _ ↦ ?_
    have e : (π.symm.arrowCongr (Equiv.refl V)) z = z ∘ π := by ext; simp
    rw [e, hg, ← Equiv.prod_comp π fun r ↦ G.prob r (z r)]
    rfl
  simp only [mean, sum_drawProb_first, this, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

open scoped Classical in
lemma eval_goalPoly (y : Place → V) : eval G goalPoly y =
    if ∀ i j : Fin 4, i ≠ j → G.c (y (0, i, 0)) (y (0, j, 0)) = 0 then 1 else 0 := by
  have e0 : place 0 = (0, 0, 0) := rfl
  have e2 : place 2 = (0, 1, 0) := rfl
  have e4 : place 4 = (0, 2, 0) := rfl
  have e6 : place 6 = (0, 3, 0) := rfl
  rw [goalPoly, Poly.eval_pattern]
  simp only [pairProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, e0, e2, e4, e6]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, j, hij, hc⟩ := h
    have h1 := (G.c_eq _ _).resolve_left hc
    have h2 := (G.c_symm _ _).trans h1
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2; simp [h1, h2])

end ConflictGraph

/-- Inclusion and exclusion for two indicators. -/
lemma mul_indicator_or (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∨ q)] (a : ℝ) :
    a * ((if p then 1 else 0) + (if q then 1 else 0) -
      (if p then 1 else 0) * (if q then 1 else 0)) = if p ∨ q then a else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

variable {L : Fin 4 → Type*}

open scoped Classical in
/-- The weighted conflict graph of a graph on the labels. Edges inside a row are left out. -/
noncomputable def ofSimpleGraph [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v)
    (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) {H : SimpleGraph (Σ i, L i)}
    (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    ConflictGraph (Σ i, L i) where
  row := Sigma.fst
  weight := w
  c := fun u v ↦ if v.1 ≠ u.1 ∧ H.Adj u v then 1 else 0
  weight_nonneg := nonneg
  sum_row := fun r ↦ by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single r fun i hi ↦ by simp [hi]]
    simpa using total r
  c_eq := fun u v ↦ by split_ifs <;> simp
  c_symm := fun u v ↦ if_congr (by rw [H.adj_comm, ne_comm]) rfl rfl
  union_le := fun u v huv ↦ by
    have huv : v.1 ≠ u.1 ∧ H.Adj u v := by
      by_contra h
      simp [h] at huv
    refine le_of_eq_of_le ?_ (union u v huv.1.symm huv.2)
    rw [sum_filter]
    exact sum_congr rfl fun x _ ↦ mul_indicator_or _ _ _

section

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v)
  (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) {H : SimpleGraph (Σ i, L i)}

lemma mean_one (G : ConflictGraph V) : G.mean (fun _ ↦ 1) = 24 := by
  have h := prod_univ_sum (fun _ : Fin 4 ↦ (univ : Finset V)) fun r v ↦ G.prob r v
  simp only [G.sum_prob, prod_const_one, Fintype.piFinset_univ] at h
  rw [G.mean_first (fun _ ↦ 1) fun _ _ ↦ rfl]
  simp only [mul_one]
  rw [← h, mul_one]

open scoped Classical in
/-- The mean of the goal is `24` times the probability of no conflict. -/
lemma mean_goalPoly (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    (ofSimpleGraph nonneg total union).mean (eval (ofSimpleGraph nonneg total union) goalPoly) =
      24 * ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  set G := ofSimpleGraph nonneg total union with hG
  let f (z : Fin 4 → Σ i, L i) : ℝ := if ∀ i j, i ≠ j → G.c (z i) (z j) = 0 then 1 else 0
  have hf z (π : Equiv.Perm (Fin 4)) : f (z ∘ π) = f z := by
    refine if_congr ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h _ _ (π.injective.ne hij)⟩ rfl rfl
    simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  rw [show eval G goalPoly = fun y ↦ f fun r ↦ y (0, r, 0) from funext G.eval_goalPoly,
    G.mean_first f hf, sum_filter]
  congr 1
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
  · have : f (fun i ↦ ⟨i, x i⟩) =
        if ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩ then 1 else 0 := by
      refine if_congr (forall₃_congr fun i j hij ↦ ?_) rfl rfl
      simp [hG, ofSimpleGraph, hij.symm]
    rw [this, mul_ite, mul_one, mul_zero]
    refine if_congr Iff.rfl (prod_congr rfl fun i _ ↦ ?_) rfl
    simp [ConflictGraph.prob, hG, ofSimpleGraph]

open scoped Classical in
include nonneg total in
/-- **Four rows with weights.** -/
theorem three_div_le (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    3 / 32 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  have bound := Certificate.le_mean (ofSimpleGraph nonneg total union) certificate_valid
  rw [mean_goalPoly, mean_one] at bound
  linarith

end

/-- **Four rows with `r` labels each.** -/
theorem three_mul_pow_le_count [∀ i, Finite (L i)] (r : ℕ) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    3 * r ^ 4 ≤ 32 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have (i : Fin 4) : Fintype (L i) := Fintype.ofFinite _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have := three_div_le (w := fun _ : Σ i, L i ↦ 1 / (r : ℝ)) (fun _ ↦ by positivity)
    (fun i ↦ by
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul]
      field_simp) (H := H) fun u v huv h ↦ by
      have := union u v huv h
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hr']
      exact_mod_cast this
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at this
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)] at this
  have : (3 * r ^ 4 : ℝ) ≤
      32 * #{x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩} := by linarith
  exact_mod_cast this

end FourRows
