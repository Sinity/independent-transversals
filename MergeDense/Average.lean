module

public import MergeDense.Count
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import OneFreeRow.FewRows
import OneFreeRow.Scalar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The average over the arbitrary row

After all merges, every component of the graph of the rows other than `r₀` has at most three rows or
is a tree. Fix a label `v` of the row `r₀` and delete its neighbours. For each component there is a
function `f` whose average over `v` is at least `0`, such that the count for the component is at
least `2 ^ f v` times the densities of its merges (`exists_exponent`). So the product over the
components is at least the product of all densities on average (`two_le_sum`).
-/

@[expose] public section

namespace MergeDense.Internal

open Finset OneFreeRow
open scoped Classical

variable {R X : Type*} [Fintype X] {E : X → X → Prop}

/-- The graph on the current rows other than `r₀`. Two rows are joined if there is a conflict
between labels of positive mass. -/
def rowGraph (E : X → X → Prop) (r₀ : R) (S : Stage R X) : SimpleGraph R :=
  SimpleGraph.fromRel fun r s ↦ r ∈ S.rows.erase r₀ ∧ s ∈ S.rows.erase r₀ ∧
    ∃ v w, S.mass r v ≠ 0 ∧ S.mass s w ≠ 0 ∧ Conflict E v w

variable [Fintype R]

/-- The condition on one component `C` of the current rows: it has at most three rows, or is a tree.
The neighbours in `C` of a label of `r₀` and the losses in `C` have mass at most `1`, for a tree
together with the gains in density. -/
def Fits (E : X → X → Prop) (r₀ : R) (S : Stage R X)
    (C : (rowGraph E r₀ S).ConnectedComponent) : Prop :=
  (C.supp.ncard ≤ 3 ∧ ∀ v, S.mass r₀ v ≠ 0 →
      ∑ r with r ∈ C.supp, (nbr E S.mass v r + S.loss r) ≤ 1) ∨
    (((rowGraph E r₀ S).induce C.supp).IsAcyclic ∧ ∀ v, S.mass r₀ v ≠ 0 →
      ∑ r with r ∈ C.supp, (nbr E S.mass v r + S.loss r + S.gain r) ≤ 1)

/-- Conflicts between current rows other than `r₀`, of labels with positive mass. -/
private def Live (E : X → X → Prop) (r₀ : R) (S : Stage R X) (r : R) (v : Set X) (s : R)
    (w : Set X) : Prop :=
  RowConflict E r v s w ∧ r ∈ S.rows.erase r₀ ∧ s ∈ S.rows.erase r₀ ∧
    S.mass r v ≠ 0 ∧ S.mass s w ≠ 0

omit [Fintype X] [Fintype R] in
private theorem Live.symm (hE : ∀ a b, E a b → E b a) {r₀ : R} {S : Stage R X} {r s : R}
    {v w : Set X} (h : Live E r₀ S r v s w) : Live E r₀ S s w r v :=
  ⟨⟨h.1.1.symm, (conflict_comm hE _ _).mp h.1.2⟩, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

omit [Fintype X] [Fintype R] in
private theorem Live.adj {r₀ : R} {S : Stage R X} {r s : R} {v w : Set X}
    (h : Live E r₀ S r v s w) : (rowGraph E r₀ S).Adj r s :=
  (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨h.1.1, .inl ⟨h.2.1, h.2.2.1, v, w, h.2.2.2.1, h.2.2.2.2, h.1.2⟩⟩

section

variable (hE : ∀ a b, E a b → E b a) {r₀ : R} {S : Stage R X} (hV : S.Valid E r₀)
  {q : R → Set X → ℝ} (hq0 : ∀ r v, 0 ≤ q r v) (hqm : ∀ r v, q r v ≤ S.mass r v)
  (hql : ∀ r, ∑ v, (S.mass r v - q r v) ≤ S.loss r)

/-- The rows after the neighbours of the label `u` of `r₀` are deleted. -/
private noncomputable def after (E : X → X → Prop) (q : R → Set X → ℝ) (u : Set X) :
    Rows R (Set X) where
  m := avoid E u q
  g _ _ := 1
  ρ _ _ := 0
  a _ := 0

include hq0 in
omit [Fintype X] [Fintype R] in
private theorem avoid_nonneg (u : Set X) (r : R) (v : Set X) : 0 ≤ avoid E u q r v := by
  unfold avoid
  split_ifs
  exacts [le_rfl, hq0 r v]

include hV hqm in
omit [Fintype R] in
private theorem avoid_le (u : Set X) (r : R) (v : Set X) : avoid E u q r v ≤ S.mass r v := by
  unfold avoid
  split_ifs
  exacts [hV.mass_nonneg r v, hqm r v]

include hV hqm hql in
omit [Fintype R] in
private theorem deficit_le (u : Set X) (r : R) :
    (after E q u).deficit r ≤ nbr E S.mass u r + S.loss r := by
  have h : ∑ v, (S.mass r v - avoid E u q r v) ≤
      ∑ v, ((if Conflict E u v then S.mass r v else 0) + (S.mass r v - q r v)) := by
    refine sum_le_sum fun v _ ↦ ?_
    unfold avoid
    split_ifs <;> linarith [hqm r v]
  rw [sum_add_distrib, sum_sub_distrib, hV.mass_sum] at h
  change 0 + (2 - ∑ v, avoid E u q r v) ≤ _
  rw [nbr]
  linarith [hql r]

include hV hq0 hqm in
omit [Fintype R] in
/-- The neighbours of a label after the deletion are among those before it. -/
private theorem live_nbr_le (u : Set X) (r : R) (v : Set X) (s : R) :
    (after E q u).nbr (Live E r₀ S) r v s ≤ if r = s then 0 else nbr E S.mass v s := by
  have h : ∀ w, (after E q u).m s w * (1 - free (Live E r₀ S) r v s w) ≤
      if r = s then 0 else if Conflict E v w then S.mass s w else 0 := by
    intro w
    have h1 := avoid_nonneg (E := E) hq0 u s w
    have h2 := avoid_le hV hqm u s w
    change avoid E u q s w * _ ≤ _
    unfold free
    split_ifs with h3 h4 h5 h4 h5
    · exact absurd h4 h3.1.1
    · linarith
    · exact absurd h3.1.2 h5
    · simp
    · simpa using hV.mass_nonneg s w
    · simp
  refine (sum_le_sum fun w _ ↦ h w).trans (le_of_eq ?_)
  split_ifs <;> simp [nbr]

include hV hq0 hqm hql in
omit [Fintype R] in
private theorem valid_after {B : Finset R} (hB : B ⊆ S.rows.erase r₀) (u : Set X)
    (hu : ∑ r ∈ B, (nbr E S.mass u r + S.loss r) ≤ 1) :
    (after E q u).Valid (Live E r₀ S) B := by
  refine ⟨avoid_nonneg hq0 u, fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun r ↦ ?_,
    fun r hr v ↦ ?_, fun r _ ↦ .inl ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    (sum_le_sum fun r _ ↦ deficit_le hV hqm hql u r).trans hu⟩
  · exact (sum_le_sum fun v _ ↦ avoid_le hV hqm u r v).trans_eq (hV.mass_sum r)
  · change 0 + _ ≤ _
    rw [zero_add]
    by_cases hv : S.mass r v = 0
    · refine (le_of_eq (sum_eq_zero fun s _ ↦ sum_eq_zero fun w _ ↦ ?_)).trans zero_le_one
      rw [free, ite_eq_right fun h ↦ h.2.2.2.1 hv, sub_self, mul_zero]
    · refine le_trans ?_ (hV.degree r (mem_of_mem_erase (hB hr)) v hv)
      rw [← add_sum_erase _ _ hr]
      have h1 := live_nbr_le (E := E) hV hq0 hqm u r v r
      rw [ite_eq_left rfl] at h1
      have h2 : ∑ s ∈ B.erase r, (after E q u).nbr (Live E r₀ S) r v s ≤
          ∑ s ∈ B.erase r, nbr E S.mass v s := sum_le_sum fun s hs ↦ by
        have h3 := live_nbr_le (E := E) hV hq0 hqm u r v s
        rwa [ite_eq_right (ne_of_mem_erase hs).symm] at h3
      have h4 : ∑ s ∈ B.erase r, nbr E S.mass v s ≤ ∑ s ∈ S.rows.erase r, nbr E S.mass v s :=
        sum_le_sum_of_subset_of_nonneg
          (erase_subset_erase r (hB.trans (erase_subset _ _)))
          fun s _ _ ↦ nbr_nonneg hV.mass_nonneg v s
      linarith

include hE hV hq0 hqm hql in
/-- **One component.** -/
private theorem exists_exponent {B : Finset R} (h0 : B.Nonempty) (hB : B ⊆ S.rows.erase r₀)
    (hfit : (#B ≤ 3 ∧ ∀ v, S.mass r₀ v ≠ 0 → ∑ r ∈ B, (nbr E S.mass v r + S.loss r) ≤ 1) ∨
      (((rowGraph E r₀ S).induce (B : Set R)).IsAcyclic ∧ ∀ v, S.mass r₀ v ≠ 0 →
        ∑ r ∈ B, (nbr E S.mass v r + S.loss r + S.gain r) ≤ 1)) :
    ∃ f : Set X → ℝ, 0 ≤ ∑ v, S.mass r₀ v * f v ∧ ∀ v, S.mass r₀ v ≠ 0 →
      (2 : ℝ) ^ (f v + ∑ r ∈ B, S.gain r) ≤
        total (Live E r₀ S) B fun r w ↦ if r ∈ B then avoid E v q r w else point w := by
  have hbudget : ∀ v, S.mass r₀ v ≠ 0 → ∑ r ∈ B, (nbr E S.mass v r + S.loss r) ≤ 1 := by
    rcases hfit with h | h
    · exact h.2
    · exact fun v hv ↦ (sum_le_sum fun r _ ↦ by linarith [hV.gain_nonneg r]).trans (h.2 v hv)
  have hvalid := fun v hv ↦ valid_after hV hq0 hqm hql hB v (hbudget v hv)
  have hdensity : ∀ v, (after E q v).density B point =
      fun r w ↦ if r ∈ B then avoid E v q r w else point w := fun v ↦ by
    funext r w
    simp only [Rows.density, after, mul_one]
  have htree : ∀ v, S.mass r₀ v ≠ 0 → ((rowGraph E r₀ S).induce (B : Set R)).IsAcyclic → #B ≠ 2 →
      (2 : ℝ) ^ (1 - ∑ r ∈ B, (after E q v).deficit r) ≤
        total (Live E r₀ S) B fun r w ↦ if r ∈ B then avoid E v q r w else point w := by
    intro v hv hacyclic h2
    have h1 := (hvalid v hv).two_sub_le_total_of_component hacyclic (Live.symm hE) Live.adj
      point_nonneg sum_point (fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩) h0 h2
    rw [hdensity] at h1
    have h3 : 0 ≤ ∑ r ∈ B, (after E q v).deficit r :=
      sum_nonneg fun r _ ↦ (hvalid v hv).deficit_nonneg r
    have h4 := two_rpow_le_one_add (y := 1 - ∑ r ∈ B, (after E q v).deficit r)
      (by linarith [(hvalid v hv).sum_deficit_le]) (by linarith)
    exact h4.trans (by linarith)
  by_cases h3 : #B ≤ 3
  · -- At most three rows: the conflicts pay for the costs.
    set K : ℝ := ∑ r ∈ B, ∑ s ∈ B.erase r, ∑ v, S.mass r v * nbr E S.mass v s with hK
    refine ⟨fun v ↦ ∑ r ∈ B, (1 - (nbr E S.mass v r + S.loss r) - S.gain r) - K / 2, ?_,
      fun v hv ↦ ?_⟩
    · have h1 : ∀ r ∈ B, ∑ s ∈ B.erase r, ∑ v, S.mass r v * nbr E S.mass v s +
          ∑ v, S.mass r₀ v * nbr E S.mass v r + 2 * S.loss r + 2 * S.gain r ≤ 2 := by
        intro r hr
        have hr' := mem_erase.mp (hB hr)
        refine le_trans ?_ (hV.budget r hr'.2 hr'.1)
        have h2 : r₀ ∉ B.erase r := fun h ↦ (mem_erase.mp (hB (mem_of_mem_erase h))).1 rfl
        have h3 : insert r₀ (B.erase r) ⊆ S.rows.erase r := insert_subset
          (mem_erase.mpr ⟨hr'.1.symm, hV.mem_rows⟩)
          (erase_subset_erase r (hB.trans (erase_subset _ _)))
        have h4 : ∑ s ∈ insert r₀ (B.erase r), ∑ v, S.mass r v * nbr E S.mass v s ≤
            ∑ s ∈ S.rows.erase r, ∑ v, S.mass r v * nbr E S.mass v s :=
          sum_le_sum_of_subset_of_nonneg h3 fun s _ _ ↦ sum_nonneg fun v _ ↦
            mul_nonneg (hV.mass_nonneg r v) (nbr_nonneg hV.mass_nonneg v s)
        rw [sum_insert h2, sum_mul_nbr_comm hE S.mass r r₀, sum_comm (s := S.rows.erase r)] at h4
        simp only [← mul_sum] at h4 ⊢
        rw [sum_comm (s := B.erase r)] at h4 ⊢
        simp only [← mul_sum] at h4 ⊢
        linarith
      have h2 := sum_le_sum h1
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h2
      have h4 : ∑ v, S.mass r₀ v *
          (∑ r ∈ B, (1 - (nbr E S.mass v r + S.loss r) - S.gain r) - K / 2) =
          2 * (#B - ∑ r ∈ B, S.loss r - ∑ r ∈ B, S.gain r - K / 2) -
            ∑ r ∈ B, ∑ v, S.mass r₀ v * nbr E S.mass v r := by
        rw [sum_comm (s := B)]
        simp only [← mul_sum]
        rw [← hV.mass_sum r₀, sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun v _ ↦ ?_
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        ring
      rw [h4]
      linarith
    · have hlink : ∑ r ∈ B, ∑ s ∈ B, (after E q v).link (Live E r₀ S) r s ≤ K := by
        refine sum_le_sum fun r hr ↦ ?_
        rw [← add_sum_erase _ _ hr]
        have h5 : ∀ s, (after E q v).link (Live E r₀ S) r s ≤
            ∑ w, S.mass r w * if r = s then 0 else nbr E S.mass w s := fun s ↦
          sum_le_sum fun w _ ↦ mul_le_mul (avoid_le hV hqm v r w)
            (live_nbr_le hV hq0 hqm v r w s) ((hvalid v hv).nbr_nonneg r w s)
            (hV.mass_nonneg r w)
        have h6 := h5 r
        simp only [ite_true, mul_zero, sum_const_zero] at h6
        have h7 : ∑ s ∈ B.erase r, (after E q v).link (Live E r₀ S) r s ≤
            ∑ s ∈ B.erase r, ∑ w, S.mass r w * nbr E S.mass w s := sum_le_sum fun s hs ↦ by
          have h8 := h5 s
          simpa only [(ne_of_mem_erase hs).symm, ite_false] using h8
        linarith
      have hdef := sum_le_sum fun r (_ : r ∈ B) ↦ deficit_le hV hqm hql v r
      have hexp : ∑ r ∈ B, (1 - (nbr E S.mass v r + S.loss r) - S.gain r) - K / 2 +
          ∑ r ∈ B, S.gain r = #B - ∑ r ∈ B, (nbr E S.mass v r + S.loss r) - K / 2 := by
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
        ring
      rw [hexp]
      have hcard : 0 < #B := card_pos.mpr h0
      rcases Nat.lt_or_ge 1 #B with h1 | h1
      · rw [← hdensity]
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
          ((hvalid v hv).two_rpow_le_total (Live.symm hE) (fun h ↦ h.1.1) (fun _ _ ↦ rfl)
            point_nonneg sum_point (by omega))
        linarith
      · have : Subsingleton (B : Set R) :=
          (Set.subsingleton_coe _).mpr fun a ha b hb ↦ card_le_one.mp h1 a ha b hb
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
          (htree v hv .of_subsingleton (by omega))
        have h2 : (#B : ℝ) = 1 := by exact_mod_cast h1.antisymm hcard
        have h4 : 0 ≤ K := sum_nonneg fun r _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun w _ ↦
          mul_nonneg (hV.mass_nonneg r w) (nbr_nonneg hV.mass_nonneg w s)
        linarith
  · -- A tree: the exponent is nonnegative for every label.
    obtain ⟨hacyclic, htight⟩ := hfit.resolve_left fun h ↦ h3 h.1
    refine ⟨fun v ↦ 1 - ∑ r ∈ B, (nbr E S.mass v r + S.loss r + S.gain r),
      sum_nonneg fun v _ ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hv : S.mass r₀ v = 0
      · rw [hv, zero_mul]
      · exact mul_nonneg (hV.mass_nonneg _ _) (sub_nonneg.mpr (htight v hv))
    · refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
        (htree v hv hacyclic (by omega))
      have hdef := sum_le_sum fun r (_ : r ∈ B) ↦ deficit_le hV hqm hql v r
      dsimp only
      rw [sum_add_distrib]
      linarith

include hE hV hq0 hqm hql in
/-- **The average over the arbitrary row.** -/
theorem two_le_sum (hfit : ∀ C : (rowGraph E r₀ S).ConnectedComponent,
      (∀ r ∈ C.supp, r ∈ S.rows.erase r₀) → Fits E r₀ S C) :
    2 ≤ ∑ v, S.mass r₀ v * ((2 : ℝ) ^ (-∑ r ∈ S.rows.erase r₀, S.gain r) *
      count E (S.rows.erase r₀) (avoid E v q)) := by
  set H := rowGraph E r₀ S with hH
  set A := S.rows.erase r₀ with hA
  have := Fintype.ofFinite H.ConnectedComponent
  let B (C : H.ConnectedComponent) : Finset R := {r | H.connectedComponentMk r = C}
  have hBC : ∀ C r, r ∈ B C ↔ r ∈ C.supp := fun C r ↦ by
    simp [B, SimpleGraph.ConnectedComponent.mem_supp_iff]
  -- A row outside `A` is a component of its own.
  have hsingle : ∀ C, ¬ B C ⊆ A → ∃ r ∉ A, B C = {r} := by
    intro C hC
    obtain ⟨r, hr, hrA⟩ := not_subset.mp hC
    refine ⟨r, hrA, eq_singleton_iff_unique_mem.mpr ⟨hr, fun s hs ↦ ?_⟩⟩
    have hrs : H.Reachable r s := SimpleGraph.ConnectedComponent.exact
      (((mem_filter_univ r).mp hr).trans ((mem_filter_univ s).mp hs).symm)
    obtain ⟨w⟩ := hrs
    cases w with
    | nil => rfl
    | cons h _ =>
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
      exacts [absurd h.1 hrA, absurd h.2.1 hrA]
  have hex : ∀ C, ∃ f : Set X → ℝ, 0 ≤ ∑ v, S.mass r₀ v * f v ∧ ∀ v, S.mass r₀ v ≠ 0 →
      (2 : ℝ) ^ (f v + ∑ r ∈ A with H.connectedComponentMk r = C, S.gain r) ≤
        total (Live E r₀ S) (B C) fun r w ↦ if r ∈ B C then
          (if r ∈ A then avoid E v q r w else point w) else point w := by
    intro C
    by_cases hC : B C ⊆ A
    · have h0 : (B C).Nonempty := by
        obtain ⟨r, hr⟩ := C.nonempty_supp
        exact ⟨r, (hBC C r).mpr hr⟩
      have hcoe : (B C : Set R) = C.supp := by
        ext r
        exact hBC C r
      have hsum : ∀ f : R → ℝ, ∑ r with r ∈ C.supp, f r = ∑ r ∈ B C, f r := fun f ↦
        sum_congr (by ext r; rw [mem_filter_univ, hBC]) fun _ _ ↦ rfl
      obtain ⟨f, hf0, hf⟩ := exists_exponent hE hV hq0 hqm hql h0 hC (by
        have h1 := hfit C fun r hr ↦ hC ((hBC C r).mpr hr)
        unfold Fits at h1
        simp only [hsum] at h1
        rwa [← hcoe, Set.ncard_coe_finset] at h1)
      refine ⟨f, hf0, fun v hv ↦ ?_⟩
      have h1 : A.filter (fun r ↦ H.connectedComponentMk r = C) = B C := by
        ext r
        rw [mem_filter, mem_filter_univ]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hC ((mem_filter_univ r).mpr h), h⟩⟩
      rw [h1]
      refine (hf v hv).trans_eq ?_
      congr 1
      funext r w
      by_cases hr : r ∈ B C
      · simp only [hr, hC hr, ite_true]
      · simp only [hr, ite_false]
    · obtain ⟨r, hr, hBr⟩ := hsingle C hC
      refine ⟨fun _ ↦ 0, by simp, fun v _ ↦ ?_⟩
      have h1 : A.filter (fun s ↦ H.connectedComponentMk s = C) = ∅ := by
        refine filter_eq_empty_iff.mpr fun s hs hsC ↦ hr ?_
        have h2 : s ∈ B C := (mem_filter_univ s).mpr hsC
        rw [hBr, mem_singleton] at h2
        exact h2 ▸ hs
      have h2 : ∀ s w, (if s ∈ B C then (if s ∈ A then avoid E v q s w else point w)
          else point w) = point w := fun s w ↦ by
        by_cases hs : s ∈ B C
        · have h3 := hs
          rw [hBr, mem_singleton] at h3
          simp only [h3, hr, ite_false, ite_self]
        · simp only [hs, ite_false]
      simp only [h2, h1, sum_empty, add_zero, Real.rpow_zero]
      rw [hBr, total_singleton (fun h ↦ h.1.1) fun _ _ ↦ sum_point, sum_point]
  choose f hf0 hf using hex
  have hpoint : ∀ v, S.mass r₀ v * (1 + (∑ C, f C v) * Real.log 2) ≤
      S.mass r₀ v * ((2 : ℝ) ^ (-∑ r ∈ A, S.gain r) * count E A (avoid E v q)) := by
    intro v
    by_cases hv : S.mass r₀ v = 0
    · rw [hv, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ((one_add_mul_log_two_le _).trans ?_) (hV.mass_nonneg _ _)
    -- Labels of mass `0` do not matter.
    have h1 : total (Live E r₀ S) univ (fun r w ↦ if r ∈ A then avoid E v q r w else point w) ≤
        count E A (avoid E v q) := by
      refine sum_le_sum fun x _ ↦ ?_
      by_cases hx : ∀ r ∈ A, S.mass r (x r) ≠ 0
      · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun r _ ↦ ?_)
        · split_ifs with h2 h3
          · exact le_rfl
          · exact absurd (fun r hr s hs h4 ↦
              h2 r (mem_univ r) s (mem_univ s) ⟨h4, hr, hs, hx r hr, hx s hs⟩) h3
          · exact zero_le_one
          · exact le_rfl
        · dsimp only
          split_ifs
          exacts [avoid_nonneg hq0 v _ _, point_nonneg _]
      · push Not at hx
        obtain ⟨r, hr, hxr⟩ := hx
        have h2 : ∏ r, (if r ∈ A then avoid E v q r (x r) else point (x r)) = 0 := by
          refine prod_eq_zero (mem_univ r) ?_
          rw [ite_eq_left hr]
          exact (hxr ▸ avoid_le hV hqm v r (x r)).antisymm (avoid_nonneg hq0 v r (x r))
        rw [h2, zero_mul, zero_mul]
    have h2 : (2 : ℝ) ^ (∑ C, f C v + ∑ r ∈ A, S.gain r) ≤ count E A (avoid E v q) := by
      refine le_trans ?_ h1
      rw [total_univ_eq_prod H.connectedComponentMk
        (fun h ↦ SimpleGraph.ConnectedComponent.sound h.adj.reachable) sum_point,
        ← sum_fiberwise A H.connectedComponentMk S.gain, ← sum_add_distrib,
        Real.rpow_sum_of_pos two_pos]
      exact prod_le_prod₀ (fun C _ ↦ (Real.rpow_pos_of_pos two_pos _).le) fun C _ ↦ hf C v hv
    calc (2 : ℝ) ^ ∑ C, f C v
        = 2 ^ (-∑ r ∈ A, S.gain r) * 2 ^ (∑ C, f C v + ∑ r ∈ A, S.gain r) := by
          rw [← Real.rpow_add two_pos]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two _)
  refine le_trans ?_ (sum_le_sum fun v _ ↦ hpoint v)
  have h1 : ∑ v, S.mass r₀ v * (1 + (∑ C, f C v) * Real.log 2) =
      2 + (∑ C, ∑ v, S.mass r₀ v * f C v) * Real.log 2 := by
    rw [sum_comm, ← hV.mass_sum r₀, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← mul_sum]
    ring
  rw [h1]
  have h2 : 0 ≤ (∑ C, ∑ v, S.mass r₀ v * f C v) * Real.log 2 :=
    mul_nonneg (sum_nonneg fun C _ ↦ hf0 C) (Real.log_nonneg one_le_two)
  linarith

end

end MergeDense.Internal
