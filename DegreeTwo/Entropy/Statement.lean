module

public import DegreeTwo.Entropy.Chain
public import DegreeTwo.SmallOrders

@[expose] public section

/-!
# The entropy argument: its statement, and the general form of the deletion fees

`LargeStrict` is what the entropy argument has to prove: a graph with at least thirteen rows that
satisfies the reductions and is `Stable` has at least `(1 + 2 ^ (-13)) * 2 ^ (n + 1)` transversals.
Smallest counterexamples are stable, and so are the graphs in the proofs of the equality case and of
the gap above the rings. `mainBound_of_largeStrict` derives `MainBound` from it.

`sum_charge_nonneg` is the only place where stability is used.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete DegreeTwo.Equality

/-- **The goal of the entropy argument.** -/
def LargeStrict : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), 13 ≤ Fintype.card R → Stable G → Reduced G → ¬ Near G

theorem mainBound_of_largeStrict (h : LargeStrict) : MainBound :=
  mainBound_of_large fun R _ G hmin hred hn => by
    by_contra hG
    have hN : count G ≤ 2 ^ (Fintype.card R + 1) := (not_le.mp hG).le
    exact h R G hn (stable_of_bound hmin hN) hred (near_of_le hN)

variable {R : Type} [Fintype R] {G : Graph R}

/-- Stability for a family of moves. -/
theorem card_mul_count_le {ι : Type} [Fintype ι] {D : Finset R} (M : ι → Move G D)
    (hD0 : D.Nonempty) (hD2 : D.card ≤ 2) (hD : D.card < Fintype.card R) (hst : Stable G) :
    Fintype.card ι * count G ≤ 2 ^ D.card * ∑ i, count (rewire (M i)) := by
  rw [mul_sum, ← smul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun i _ => hst D hD0 hD2 hD (M i)

/-- Sums over the legal assignments, by outside choices. -/
theorem sum_legal_eq (D : Finset R) (f : Choice R → ℤ) :
    ∑ x ∈ legal G, f x =
      ∑ x : Choice ↥(Dᶜ), ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)),
        f (glue D x y) := by
  unfold legal
  rw [sum_filter, ← (splitEquiv D).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter]
  rfl

/-- **Deletion fees.** If for every outside choice the charge summed over the completions is at
least a multiple of `2 ^ |D| · (number
of moves that keep the choice legal) - (number of moves) · (number of
completions)`, then the total charge is nonnegative. -/
theorem sum_charge_nonneg {ι : Type} [Fintype ι] {D : Finset R} (M : ι → Move G D)
    (hD0 : D.Nonempty) (hD2 : D.card ≤ 2) (hD : D.card < Fintype.card R) (hst : Stable G)
    (charge : Choice R → ℤ) (κ : ℕ)
    (h : ∀ x : Choice ↥(Dᶜ), OutLegal G D x →
      (κ : ℤ) * (2 ^ D.card * ((univ.filter fun i => Legal (rewire (M i)) x).card : ℤ) -
        Fintype.card ι * ext G D x) ≤
        ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)), charge (glue D x y)) :
    0 ≤ ∑ x ∈ legal G, charge x := by
  have hx : ∀ x : Choice ↥(Dᶜ),
      (κ : ℤ) * (2 ^ D.card * ((univ.filter fun i => Legal (rewire (M i)) x).card : ℤ) -
        Fintype.card ι * ext G D x) ≤
        ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)), charge (glue D x y) := by
    intro x
    by_cases hl : OutLegal G D x
    · exact h x hl
    · have h1 : (univ.filter fun i => Legal (rewire (M i)) x) = ∅ :=
        filter_eq_empty_iff.mpr fun i _ hL => hl fun a b e => hL a b (Or.inl e)
      have h2 : (univ.filter fun y : Choice ↥D => Legal G (glue D x y)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun y _ hL => hl fun a b e => ?_
        have := hL a.1 b.1
        rw [glue, dite_eq_right (mem_compl.mp a.2), glue, dite_eq_right (mem_compl.mp b.2)] at this
        exact this e
      rw [h1, h2]
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_sub, sum_empty]
      have : (0 : ℤ) ≤ κ * (Fintype.card ι * ext G D x) := by positivity
      linarith
  rw [sum_legal_eq D]
  refine le_trans ?_ (sum_le_sum fun x _ => hx x)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  have key := card_mul_count_le M hD0 hD2 hD hst
  have e1 : ∑ i, count (rewire (M i)) = ∑ x,
      (univ.filter fun i => Legal (rewire (M i)) x).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold count
    rw [Fintype.card_subtype, card_filter]
  rw [e1, count_eq_sum_ext G D] at key
  exact_mod_cast key

end DegreeTwo.Entropy
