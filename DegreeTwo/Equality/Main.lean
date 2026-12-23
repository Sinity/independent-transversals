module

public import DegreeTwo.SmallOrders
public import DegreeTwo.Equality.Three

@[expose] public section

/-!
# Equality only for rings

* `sharp_iff_ring_small`: for `3 ≤ n ≤ 12`, a graph with `n` rows has exactly `2 ^ (n + 1)`
  independent transversals if and only if it is a ring.
* `all_of_strict`: the bound and the equality case for every `n`, given `StrictAt`, a better bound
  for graphs with at least thirteen rows which satisfy the structural reductions.
* `gapAt_of_strict`: from `StrictAt`, the gap between the rings and all other graphs.
  `DegreeTwo.Equality.Large` states this with the hypothesis `Entropy.LargeStrict`.
-/

noncomputable section
open Classical
namespace DegreeTwo
open Equality _root_.DegreeTwo.Count

variable {R : Type} [Fintype R] {G : Graph R}

/-- Stable reduced graphs with exactly `n` rows are not close to the bound. -/
def StrictAt (n : ℕ) : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), Fintype.card R = n → Stable G → Reduced G → ¬ Near G

/-- A critical graph satisfies the restrictions used for four to ten rows. -/
theorem Crit.restricted (h : Crit G) (r0 : R) : Restricted G :=
  ⟨h.sparse r0, fun hn ha3 hb3 => nine_cycle_cases h hn ha3 hb3⟩

theorem Crit.eleven (h : Crit G) (r0 : R) : 11 ≤ Fintype.card R := by
  by_contra hc
  have h4 := h.four r0
  have h1 := count_small (h.restricted r0) h4 (by omega)
  have h2 := smallBound_gt h4 (by omega)
  have h3 := h.near.count_le (by omega)
  omega

/-- A critical graph satisfies all the reductions of Section 1. -/
theorem Crit.reduced (h : Crit G) (r0 : R) : Reduced G :=
  BigCrit.reduced ⟨h, Or.inr (h.eleven r0)⟩ r0

theorem Crit.thirteen (h : Crit G) (r0 : R) : 13 ≤ Fintype.card R := by
  by_contra hc
  have h4 := h.four r0
  have h1 := count_table (h.reduced r0) (by omega) h.bound
  have h2 := smallBound_gt h4 (by omega)
  have h3 := h.near.count_le (by omega)
  omega

theorem Crit.false_of_strict (h : Crit G) (r0 : R)
    (H : 13 ≤ Fintype.card R → StrictAt (Fintype.card R)) : False :=
  H (h.thirteen r0) R G rfl h.stable (h.reduced r0) h.near

/-- One step of the induction for the bound and the equality case together. -/
theorem step {n : ℕ} (hn : 1 ≤ n) (hb : ∀ m, 1 ≤ m → m < n → BoundAt m ∧ EqAt m)
    (H : 13 ≤ n → StrictAt n) : BoundAt n ∧ EqAt n := by
  have hB : BoundAt n := by
    intro R _ G hcard
    subst hcard
    by_contra hG
    obtain ⟨r0⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
    have hm : MinCex G := ⟨hG, fun m h1 h2 => (hb m h1 h2).1⟩
    exact hm.crit.false_of_strict r0 H
  refine ⟨hB, ?_⟩
  intro R _ G hcard hs
  subst hcard
  obtain ⟨r0⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hR : 3 ≤ Fintype.card R → Ring G := by
    intro h3
    rcases Nat.lt_or_ge 3 (Fintype.card R) with h4 | h4
    · by_contra hR
      have hc : Crit G := ⟨fun m h1 h2 => (hb m h1 h2).1,
        .inr <| .inl ⟨le_of_eq hs, hR, h4, fun m h1 h2 => (hb m h1 h2).2⟩⟩
      exact hc.false_of_strict r0 H
    · have h3' : Fintype.card R = 3 := by omega
      apply ring_three h3'
      unfold Sharp at hs
      rw [hs, h3']
      norm_num
  refine ⟨?_, hR⟩
  rcases Nat.lt_or_ge (Fintype.card R) 3 with h3 | h3
  · have h12 : Fintype.card R = 1 ∨ Fintype.card R = 2 := by omega
    rcases h12 with h | h
    · exact uniform_one G h
    · exact uniform_two G h hs
  · obtain ⟨σ, p, hσ, ha⟩ := hR h3
    exact ring_uniform hσ ha

theorem all_of_strict {N : ℕ} (H : ∀ n, 13 ≤ n → n ≤ N → StrictAt n) :
    ∀ n, 1 ≤ n → n ≤ N → BoundAt n ∧ EqAt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 hN
    exact step h1 (fun m hm1 hlt => ih m hlt hm1 (by omega)) fun h13 => H n h13 hN

/-- **The gap, by induction.** For at most twelve rows it follows from the equality case. -/
theorem gapAt_of_strict (H : ∀ n, 13 ≤ n → StrictAt n) : ∀ n, 3 ≤ n → GapAt n := by
  have hall : ∀ n, 1 ≤ n → BoundAt n ∧ EqAt n := fun n h1 =>
    all_of_strict (fun m h13 _ => H m h13) n h1 le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h3 R _ G hcard hN
    subst hcard
    obtain ⟨hb, he⟩ := hall (Fintype.card R) (by omega)
    by_cases h12 : Fintype.card R ≤ 12
    · exact (he R G rfl (le_antisymm (hN.count_le h12) (hb R G rfl))).2 h3
    · by_contra hR
      obtain ⟨r0⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
      have hc : Crit G := ⟨fun m h1 _ => (hall m h1).1,
        .inr <| .inr ⟨hN, hR, by omega, fun m h3 hlt => ih m hlt h3⟩⟩
      exact hc.false_of_strict r0 (H _)

/-- **Equality for 3 to 12 rows.** The minimum `2 ^ (n + 1)` is attained exactly by the rings. -/
theorem sharp_iff_ring_small (G : Graph R) (h3 : 3 ≤ Fintype.card R)
    (h12 : Fintype.card R ≤ 12) : Sharp G ↔ Ring G :=
  ⟨fun hs =>
    ((all_of_strict (N := 12) (fun n h1 h2 => by omega) _ (by omega) h12).2 R G rfl hs).2 h3,
    ring_sharp h3⟩

end DegreeTwo
