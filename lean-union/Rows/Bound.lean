module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Rows.Classes
public import Rows.Soundness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the certificate to independent transversals

* `add_slack_le_distance`: if the identity holds, the squares and the slack term are at most the
  distance of the probability of no conflict to the bound `a / b`. This holds for every graph.
* `le_distance`: under the union condition, the squares alone are at most this distance.
* `div_le_of_mean`: the bound for the probability that one label from each of `n` weighted rows,
  chosen independently, are free of conflicts.
* `mul_pow_le_count`: the bound for the number of independent transversals, if every row has `r`
  labels and the neighbourhoods of two labels in conflict cover at most `r` labels.
-/

@[expose] public section

open Finset

namespace Rows

variable {n : ℕ} {V : Type*} [Fintype V]

/-! ### The terms of the identity -/

section Terms

variable (G : ConflictGraph n V)

lemma mean_smul [NeZero n] (k : ℤ) (p : Poly) :
    G.mean (eval G (p.smul k)) = k * G.mean (eval G p) := by
  rw [← G.mean_mul_left]
  exact congrArg _ (funext fun y ↦ Poly.eval_smul G y k p)

lemma meanSum_densities_nonneg [NeZero n] (l : List Density) :
    0 ≤ meanSum G (l.map Density.poly) := by
  refine List.sum_nonneg fun x hx ↦ ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨d, -, rfl⟩ := hx
  rw [Density.poly, mean_smul]
  exact mul_nonneg (by positivity) (G.mean_nonneg fun y ↦ Poly.eval_pattern_nonneg G y _ _)

open scoped Classical in
lemma eval_goalPoly [NeZero n] (y : Place n → V) : eval G (goalPoly n) y =
    if ∀ i j : Fin n, i ≠ j → G.c (y (0, i, 0)) (y (0, j, 0)) = 0 then 1 else 0 := by
  have first (i : Fin n) : place (2 * i) = ((0, i, 0) : Place n) := by
    rw [← place_placeNum (0, i, 0)]
    simp [placeNum]
  rw [goalPoly, Poly.eval_pattern, pairProd, List.map_nil, List.prod_nil, one_mul]
  split_ifs with h
  · refine List.prod_eq_one fun x hx ↦ ?_
    simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1] at hx
    obtain ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩ := hx
    have hij := h ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp; omega)
    rw [← first, ← first] at hij
    rw [hij, sub_zero]
  · push Not at h
    obtain ⟨i, j, hij, hc⟩ := h
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (by rwa [G.c_symm]) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine List.prod_eq_zero ?_
    simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1]
    refine ⟨_, ⟨i, by omega, j, by omega, rfl⟩, ?_⟩
    rw [first, first, (G.c_eq _ _).resolve_left hc, sub_self]

end Terms

lemma eval_slackPoly (G : ConflictGraph (n + 2) V) (y : Place (n + 2) → V) :
    eval G (slackPoly (n + 2)) y =
      G.c (y (0, 0, 0)) (y (0, 1, 0)) * G.c (y (0, 0, 1)) (y (0, 1, 0)) *
        (1 - (G.c (y (0, 1, 0)) (y (1, 0, 0)) + G.c (y (0, 0, 0)) (y (1, 1, 0)) +
          ∑ r : Fin n, (G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) +
            G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0)) -
            G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) *
              G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0))))) := by
  have at_place (a : Place (n + 2)) {p : ℕ} (h : placeNum a = p) : place p = a := by
    rw [← h, place_placeNum]
  have e0 := at_place (0, 0, 0) (p := 0) (by simp [placeNum])
  have e1 := at_place (0, 0, 1) (p := 1) (by simp [placeNum])
  have e2 := at_place (0, 1, 0) (p := 2) (by simp [placeNum])
  have e3 := at_place (1, 0, 0) (p := 2 * (n + 2)) (by simp [placeNum])
  have e4 := at_place (1, 1, 0) (p := 2 * (n + 2) + 2) (by simp [placeNum])
  have e5 (r : Fin n) := at_place (1, r.succ.succ, 0) (p := 2 * (n + 2) + 2 * (2 + r))
    (by simp [placeNum]; ring)
  rw [slackPoly, Nat.add_sub_cancel, Poly.eval_mul, Poly.eval_append, Poly.eval_flatMap,
    sum_map_range']
  simp only [eval, pairProd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, e0, e1, e2, e3, e4, e5, mul_one, add_zero]
  push_cast
  rw [show ∑ r : Fin n, (G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) +
      G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0)) - G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) *
        G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0))) =
      -∑ r : Fin n, (-1 * G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) +
        (-1 * G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0)) +
          1 * (G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) *
            G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0))))) from by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun r _ ↦ by ring]
  ring

lemma mean_slackPoly_nonneg (G : ConflictGraph (n + 2) V) (union : G.Union) :
    0 ≤ G.mean (eval G (slackPoly (n + 2))) :=
  (G.mean_slack_nonneg union).trans_eq (congrArg _ (funext fun y ↦ (eval_slackPoly G y).symm))

/-- The squares and the slack term are at most the distance to the bound. -/
lemma add_slack_le_distance (G : ConflictGraph (n + 2) V) {S : ℝ} {a b scale slack : ℕ}
    {l : List Density}
    (hb : 0 < b) (hs : b * (scale / b) = scale)
    (h : S + meanSum G (headTerms (n + 2) a b scale slack) + meanSum G (l.map Density.poly) = 0) :
    S + slack * G.mean (eval G (slackPoly (n + 2))) ≤
      scale * (G.mean (eval G (goalPoly (n + 2))) - a / b * G.mean fun _ ↦ 1) := by
  have h1 := meanSum_densities_nonneg G l
  have const (a : ℕ) : G.mean (eval G [((a : ℤ), [])]) = a * G.mean fun _ ↦ 1 := by
    rw [← G.mean_mul_left]
    exact congrArg _ (funext fun y ↦ by simp [eval, pairProd])
  have e : ((a * (scale / b) : ℕ) : ℝ) = a / b * scale := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have := congrArg (Nat.cast : ℕ → ℝ) hs
    push_cast at this ⊢
    rw [← this]
    field_simp
  have head : meanSum G (headTerms (n + 2) a b scale slack) =
      -scale * G.mean (eval G (goalPoly (n + 2))) +
        (a / b * scale * (G.mean fun _ ↦ 1) + slack * G.mean (eval G (slackPoly (n + 2)))) := by
    rw [← e, ← const, meanSum, headTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mean_smul]
    push_cast
    ring
  rw [head] at h
  linarith

/-- Under the union condition the squares are at most the distance to the bound. -/
lemma le_distance (G : ConflictGraph (n + 2) V) (union : G.Union) {S D : ℝ} {slack : ℕ}
    (h : S + slack * G.mean (eval G (slackPoly (n + 2))) ≤ D) : S ≤ D :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity) (mean_slackPoly_nonneg G union))).trans h

/-! ### The probability of no conflict -/

namespace ConflictGraph

variable (G : ConflictGraph n V)

/-- Only the first places of the rows matter. -/
lemma sum_drawProb_first (π : Equiv.Perm (Fin n)) (g : (Fin n → V) → ℝ) :
    ∑ y, G.drawProb π y * g (fun r ↦ y (0, r, 0)) = ∑ z, (∏ r, G.prob (π r) (z r)) * g z := by
  classical
  rw [← sum_fiberwise univ (fun (y : Place n → V) (r : Fin n) ↦ y (0, r, 0))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], ← sum_mul]
  congr 1
  have : (univ.filter fun y : Place n → V ↦ (fun r ↦ y (0, r, 0)) = z) =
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
  rw [← prod_univ_sum (fun p : Place n ↦ if p.1 = 0 ∧ p.2.2 = 0 then {z p.2.1} else univ)
    (fun p v ↦ G.prob (π p.2.1) v)]
  simp [Fintype.prod_prod_type, Fin.prod_univ_three, Fin.prod_univ_two, sum_prob]

/-- The mean of a function of the first places that does not depend on their order. -/
lemma mean_first (g : (Fin n → V) → ℝ) (hg : ∀ z (π : Equiv.Perm (Fin n)), g (z ∘ π) = g z) :
    G.mean (fun y ↦ g fun r ↦ y (0, r, 0)) = n.factorial * ∑ z, (∏ r, G.prob r (z r)) * g z := by
  have (π : Equiv.Perm (Fin n)) : ∑ z, (∏ r, G.prob (π r) (z r)) * g z =
      ∑ z, (∏ r, G.prob r (z r)) * g z := by
    rw [← (π.symm.arrowCongr (Equiv.refl V)).sum_comp]
    refine sum_congr rfl fun z _ ↦ ?_
    have e : (π.symm.arrowCongr (Equiv.refl V)) z = z ∘ π := by ext; simp
    rw [e, hg, ← Equiv.prod_comp π fun r ↦ G.prob r (z r)]
    rfl
  simp only [mean, sum_drawProb_first, this, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

lemma mean_one : G.mean (fun _ ↦ 1) = n.factorial := by
  have h := prod_univ_sum (fun _ : Fin n ↦ (univ : Finset V)) fun r v ↦ G.prob r v
  simp only [G.sum_prob, prod_const_one, Fintype.piFinset_univ] at h
  rw [G.mean_first (fun _ ↦ 1) fun _ _ ↦ rfl]
  simp only [mul_one]
  rw [← h, mul_one]

end ConflictGraph

/-- Inclusion and exclusion for two indicators. -/
lemma mul_indicator_or (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∨ q)] (a : ℝ) :
    a * ((if p then 1 else 0) + (if q then 1 else 0) -
      (if p then 1 else 0) * (if q then 1 else 0)) = if p ∨ q then a else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

variable {L : Fin n → Type*} {a b : ℕ}

open scoped Classical in
/-- The weighted conflict graph of a graph on the labels. Edges inside a row are left out. -/
noncomputable def ofSimpleGraph [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v)
    (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (H : SimpleGraph (Σ i, L i)) :
    ConflictGraph n (Σ i, L i) where
  row := Sigma.fst
  weight := w
  c := fun u v ↦ if v.1 ≠ u.1 ∧ H.Adj u v then 1 else 0
  weight_nonneg := nonneg
  sum_row := fun r ↦ by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single r fun i hi ↦ by simp [hi]]
    simpa using total r
  c_eq := fun u v ↦ by split_ifs <;> simp
  c_symm := fun u v ↦ if_congr (by rw [H.adj_comm, ne_comm]) rfl rfl

section

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ} (nonneg : ∀ v, 0 ≤ w v)
  (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) {H : SimpleGraph (Σ i, L i)}

open scoped Classical in
/-- The weight of the union of two neighbourhoods. -/
lemma sum_union_eq (u v : Σ i, L i) :
    ∑ t, (ofSimpleGraph nonneg total H).weight t * ((ofSimpleGraph nonneg total H).c u t +
      (ofSimpleGraph nonneg total H).c v t -
        (ofSimpleGraph nonneg total H).c u t * (ofSimpleGraph nonneg total H).c v t) =
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x := by
  rw [sum_filter]
  exact sum_congr rfl fun x _ ↦ mul_indicator_or _ _ _

open scoped Classical in
lemma ofSimpleGraph_union (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    (ofSimpleGraph nonneg total H).Union := fun u v huv ↦ by
  have huv : v.1 ≠ u.1 ∧ H.Adj u v := by
    by_contra h
    simp [ofSimpleGraph, h] at huv
  exact (sum_union_eq nonneg total u v).trans_le (union u v huv.1.symm huv.2)

open scoped Classical in
/-- The mean of the goal is `n!` times the probability of no conflict. -/
lemma mean_goalPoly [NeZero n] :
    (ofSimpleGraph nonneg total H).mean (eval (ofSimpleGraph nonneg total H) (goalPoly n)) =
      n.factorial * ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
        ∏ i, w ⟨i, x i⟩ := by
  set G := ofSimpleGraph nonneg total H with hG
  let f (z : Fin n → Σ i, L i) : ℝ := if ∀ i j, i ≠ j → G.c (z i) (z j) = 0 then 1 else 0
  have hf z (π : Equiv.Perm (Fin n)) : f (z ∘ π) = f z := by
    refine if_congr ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h _ _ (π.injective.ne hij)⟩ rfl rfl
    simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  rw [show eval G (goalPoly n) = fun y ↦ f fun r ↦ y (0, r, 0) from
    funext fun y ↦ (eval_goalPoly G y).trans (if_congr Iff.rfl rfl rfl),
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
/-- **Rows with weights.** -/
theorem div_le_of_mean [NeZero n] (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1)
    (bound : ∀ G : ConflictGraph n (Σ i, L i), G.Union →
      a / b * G.mean (fun _ ↦ 1) ≤ G.mean (eval G (goalPoly n))) :
    a / b ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  have bound := bound _ (ofSimpleGraph_union nonneg total union)
  rw [mean_goalPoly, ConflictGraph.mean_one, mul_comm] at bound
  exact le_of_mul_le_mul_left bound (by exact_mod_cast n.factorial_pos)

end

section Uniform

variable [∀ i, Fintype (L i)] {r : ℕ} (hr : 0 < r) (size : ∀ i, Nat.card (L i) = r)
include hr

include size in
lemma uniform_total (i : Fin n) : ∑ _l : L i, 1 / (r : ℝ) = 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul]
  field_simp

omit size in
open scoped Classical in
lemma uniform_union {H : SimpleGraph (Σ i, L i)} (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r)
    (u v : Σ i, L i) (huv : u.1 ≠ v.1) (h : H.Adj u v) :
    ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), 1 / (r : ℝ) ≤ 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have := union u v huv h
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hr']
  exact_mod_cast this

end Uniform

/-- **Rows with `r` labels each.** -/
theorem mul_pow_le_count [NeZero n] [∀ i, Finite (L i)] (hb : 0 < b) (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (H : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r)
    (bound : ∀ [Fintype (Σ i, L i)] (G : ConflictGraph n (Σ i, L i)), G.Union →
      a / b * G.mean (fun _ ↦ 1) ≤ G.mean (eval G (goalPoly n))) :
    a * r ^ n ≤ b * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [NeZero.ne n]
  have (i : Fin n) : Fintype (L i) := Fintype.ofFinite _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have := div_le_of_mean (w := fun _ : Σ i, L i ↦ 1 / (r : ℝ)) (fun _ ↦ by positivity)
    (uniform_total hr size) (H := H) (uniform_union hr union) bound
  rw [sum_uniform, div_le_div_iff₀ hb' (by positivity), mul_comm _ (b : ℝ)] at this
  exact_mod_cast this

end Rows
