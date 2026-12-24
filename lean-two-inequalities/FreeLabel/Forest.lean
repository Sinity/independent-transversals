module

public import FreeLabel.Criterion
public import FreeLabel.Star
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import FreeLabel.Minimum
import Mathlib.Tactic

/-!
# Forests of rows

Remove a row `i`. The other rows fall into parts without conflicts between them. Suppose that, for
every `i`, the choice in one part never blocks more than the mass `1` in row `i`. This holds if the
rows form a forest, because then each part has only one row with conflicts with row `i`. We show
that the count is at least the product of the numbers `root (z r)`, for all free masses `z r ≥ 0`.
-/

@[expose] public section

namespace FreeLabel

open Finset Function
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- For every row `i` the other rows fall into the parts `part i r = k`. There are no conflicts
between two parts, and a choice in one part blocks at most the mass `1` in row `i`. -/
structure Parts {ι : Type*} (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (part : R → R → ι) :
    Prop where
  apart : ∀ i r s, r ≠ i → s ≠ i → part i r ≠ part i s → ∀ a b, ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩
  blocked_le : ∀ i k (x : ∀ r, Option (L r)), Compatible G x →
    (∀ r, r = i ∨ part i r ≠ k → x r = none) → ∑ a, m ⟨i, a⟩ * (1 - isFree G ⟨i, a⟩ x) ≤ 1

variable {ι : Type*} {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {part : R → R → ι}
  {z : R → ℝ}

theorem Parts.bounded (h : Parts G m part) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) {i : R}
    {B : Finset R} (hi : i ∉ B) : Bounded G m z i B := by
  have key : ∀ S : Finset ι, Bounded G m z i {r ∈ B | part i r ∈ S} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine bounded_of_blocked_le hm hz fun x _ hx ↦ ?_
      have : ∀ a, isFree G ⟨i, a⟩ x = 1 := fun a ↦ ite_eq_left fun s _ b hb ↦ by
        rw [hx s (by simp)] at hb
        simp at hb
      simp [this]
    | insert k S hk ih =>
      have e1 : ({r ∈ B | part i r ∈ insert k S} : Finset R) =
          {r ∈ B | part i r = k} ∪ {r ∈ B | part i r ∈ S} := by
        ext r
        simp only [mem_filter, mem_insert, mem_union]
        tauto
      rw [e1]
      refine Bounded.union ?_ ih hm hz ?_ ?_
      · refine bounded_of_blocked_le hm hz fun x hc hx ↦ h.blocked_le i k x hc fun r hr ↦ hx r ?_
        rw [mem_filter]
        rintro ⟨hrB, hrk⟩
        rcases hr with rfl | hr
        exacts [hi hrB, hr hrk]
      · refine disjoint_left.mpr fun r hr hr' ↦ hk ?_
        rw [← (mem_filter.mp hr).2]
        exact (mem_filter.mp hr').2
      · intro r hr s hs a b
        obtain ⟨hrB, hrk⟩ := mem_filter.mp hr
        obtain ⟨hsB, hsS⟩ := mem_filter.mp hs
        refine h.apart i s r (ne_of_mem_of_not_mem hsB hi) (ne_of_mem_of_not_mem hrB hi) ?_ b a
        rintro e
        exact hk (hrk ▸ e ▸ hsS)
  have := key (B.image (part i))
  rwa [filter_true_of_mem fun r hr ↦ mem_image_of_mem _ hr] at this

/-- **The sum over the rows of `A`** for all free masses above `0`. The quotient of two counts is
`z i` plus the mean mass of the free labels of row `i`. -/
theorem Parts.sum_sub_nonneg (h : Parts G m part) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (A : Finset R) :
    0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
      (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)) :=
  FreeLabel.sum_sub_nonneg hm hz mass load A fun i _ ↦
    h.bounded hm (fun r ↦ (hz r).le) (notMem_erase i A)

/-- One row in which the free label is no more likely than in an infinite path. -/
theorem Parts.exists_good_row (h : Parts G m part) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {A : Finset R}
    (hA : A.Nonempty) : ∃ i ∈ A, count G m z (A.erase i) / count G m z A ≤
      1 / √(z i ^ 2 + 4 * z i) := by
  by_contra! hlt
  refine (h.sum_sub_nonneg hm hz mass load A).not_gt (sum_neg (fun i hi ↦ ?_) hA)
  have hzi := hz i
  have h0 : 0 < z i ^ 2 + 4 * z i := by positivity
  have hs := Real.sqrt_pos.mpr h0
  have hC := count_pos (G := G) hm hz (A.erase i)
  have hZ := count_pos (G := G) hm hz A
  have h1 := hlt i hi
  rw [div_lt_div_iff₀ hs hZ, one_mul] at h1
  rw [sub_neg, mul_div_assoc', div_lt_div_iff₀ hC hZ]
  have h2 := mul_lt_mul'' h1 h1 hZ.le hZ.le
  have h3 := Real.mul_self_sqrt h0.le
  calc _ < _ := h2
    _ = √(z i ^ 2 + 4 * z i) * √(z i ^ 2 + 4 * z i) *
        (count G m z (A.erase i) * count G m z (A.erase i)) := by ring
    _ = _ := by
      rw [h3]
      ring

/-- **Free labels of all masses `z r ≥ 0`**, if one part of the other rows never blocks more than
the mass `1` in a row. -/
theorem Parts.prod_root_le_count (h : Parts G m part) (hm : ∀ v, 0 ≤ m v)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (hz : ∀ r, 0 ≤ z r) : ∏ r, root (z r) ≤ count G m z univ :=
  le_count_of_pos (f := fun w ↦ ∏ r, root (w r))
    (continuous_finsetProd _ fun r _ ↦ continuous_root.comp (continuous_apply r))
    (fun _ hw ↦ FreeLabel.prod_root_le_count hm
      (fun _ hA _ hw ↦ h.exists_good_row hm hw mass load hA) hw) hz

omit [Fintype R] in
/-- In a forest the rows that can be reached without `i` have only one neighbour of `i`. -/
theorem neighbor_unique {H : SimpleGraph R} (hH : H.IsAcyclic) {i k k' : R} (h : H.Adj i k)
    (h' : H.Adj i k') (hr : (H.deleteEdges (H.incidenceSet i)).Reachable k k') : k = k' := by
  by_contra hne
  have h1 := SimpleGraph.isAcyclic_iff_forall_isBridge.mp hH ((H.mem_edgeSet).mpr h)
  rw [SimpleGraph.isBridge_iff] at h1
  refine h1 (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
    (hr.symm.mono fun u v huv ↦ ?_) : (H \ SimpleGraph.fromEdgeSet {s(i, k)}).Reachable i k)
  · simp [h', h'.ne, Ne.symm hne, h.ne]
  · rw [SimpleGraph.deleteEdges_adj] at huv
    have hi : u ≠ i ∧ v ≠ i := by
      constructor <;> rintro rfl <;> exact huv.2 (by simp [SimpleGraph.incidenceSet, huv.1])
    simp [huv.1, hi.1, hi.2]

/-- If the rows form a forest, one part blocks at most the load of one label. -/
theorem parts_of_isAcyclic {H : SimpleGraph R} (hH : H.IsAcyclic)
    (hG : ∀ u v, G.Adj u v → u.1 ≠ v.1 → H.Adj u.1 v.1) (hm : ∀ v, 0 ≤ m v)
    (load : ∀ v : Σ r, L r, ∑ u with u.1 ≠ v.1 ∧ G.Adj v u, m u ≤ 1) :
    Parts G m fun i r ↦ ((H.deleteEdges (H.incidenceSet i)).connectedComponentMk r).supp := by
  refine ⟨fun i r s hr hs hne a b hadj ↦ hne ?_, fun i k x _ hx ↦ ?_⟩
  · have hrs : r ≠ s := by
      rintro rfl
      exact hne rfl
    refine congrArg _ (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_))
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hG _ _ hadj hrs, fun h ↦ ?_⟩
    rcases Sym2.mem_iff.mp h.2 with h | h
    exacts [hr h.symm, hs h.symm]
  · by_cases hall : ∀ a, Free G x ⟨i, a⟩
    · simp [isFree, hall]
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    unfold Free at ha
    push Not at ha
    obtain ⟨s, hs, b, hb, hadj⟩ := ha
    refine le_trans ?_ (load ⟨s, b⟩)
    rw [sum_filter, Fintype.sum_sigma]
    refine le_trans (sum_le_sum fun a' _ ↦ ?_) (single_le_sum (f := fun r ↦ ∑ c : L r,
      if (r ≠ s ∧ G.Adj ⟨s, b⟩ ⟨r, c⟩) then m ⟨r, c⟩ else 0) (fun r _ ↦ sum_nonneg fun c _ ↦ by
        split_ifs
        exacts [hm _, le_rfl]) (mem_univ i))
    by_cases hf : Free G x ⟨i, a'⟩
    · rw [isFree, ite_eq_left hf, sub_self, mul_zero]
      split_ifs
      exacts [hm _, le_rfl]
    · have h1 := hf
      unfold Free at h1
      push Not at h1
      obtain ⟨s', hs', b', hb', hadj'⟩ := h1
      have hk : ∀ t c, c ∈ x t →
          ((H.deleteEdges (H.incidenceSet i)).connectedComponentMk t).supp = k := by
        intro t c hc
        by_contra hk
        rw [hx t (Or.inr hk)] at hc
        simp at hc
      obtain rfl : s = s' := neighbor_unique hH (hG _ _ hadj hs.symm) (hG _ _ hadj' hs'.symm)
        (SimpleGraph.ConnectedComponent.exact (SimpleGraph.ConnectedComponent.supp_injective
          ((hk s b hb).trans (hk s' b' hb').symm)))
      obtain rfl := Option.mem_unique hb hb'
      rw [isFree, ite_eq_right hf, sub_zero, mul_one, ite_eq_left ⟨hs.symm, hadj'.symm⟩]

end FreeLabel
