module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
import ClearRows.Blocked.OneArbitrary
import ClearRows.Blocked.TwoArbitrary
import ClearRows.Flow.Main
import ClearRows.Flow.Union
import ClearRows.Flow.Variance
import ClearRows.Groups.Main
import ClearRows.Groups.OneMore
import ClearRows.Light.Main
import ClearRows.Links.AverageLoad
import ClearRows.Links.Main
import ClearRows.Links.Simple
import ClearRows.NearRing.Systems
import ClearRows.Pairs.Main
import ClearRows.RingBlocks.Systems
import ClearRows.Sets.Main
import ClearRows.Sets.Union
import ClearRows.Trees.Main
import ClearRows.Triples.Main

@[expose] public section

/-!
# Rows without conflicts: the statements

The rows are the elements of a finite type `I`, and `P i` is a probability distribution on the
labels `V`: the label of row `i`. Labels are in conflict when they are adjacent in the graph `G`.
A choice `x` takes one label from each row, independently. The definitions use Mathlib only.
Labels of weight zero are allowed, and the conditions ignore them. `n` is the number of rows.
-/

namespace RowsWithoutConflicts

open Finset Polynomial Real

section Definitions

variable {I V : Type*}

/-- The number of clear rows: their label has no conflict with the label of another row. -/
def clearRows [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj] (x : I → V) : ℕ :=
  #{i | ∀ j, ¬ G.Adj (x i) (x j)}

/-- The probability of a choice. -/
def prob [Fintype I] (P : I → V → ℝ) (x : I → V) : ℝ := ∏ i, P i (x i)

variable [Fintype V]

/-- The rows are probability distributions on the labels. -/
structure IsRows (P : I → V → ℝ) : Prop where
  nonneg : ∀ i u, 0 ≤ P i u
  sum_eq_one : ∀ i, ∑ u, P i u = 1

/-- The mean of a function of the choice. -/
def mean [Fintype I] [DecidableEq I] (P : I → V → ℝ) (f : (I → V) → ℝ) : ℝ := ∑ x, prob P x * f x

/-- The probability that the choice has no conflict. -/
def noConflict [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : I → V → ℝ) : ℝ := ∑ x : I → V with ∀ i j, ¬ G.Adj (x i) (x j), prob P x

/-- The weight of the labels of row `j` that are in conflict with the label `u`. -/
def rowLoad (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ) (j : I) (u : V) : ℝ :=
  ∑ v with G.Adj u v, P j v

/-- The load of the label `u` of row `i`: the weight of its conflicts in all other rows. -/
def load [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ)
    (i : I) (u : V) : ℝ := ∑ j ∈ univ.erase i, rowLoad G P j u

/-- Every load is at most `1 / 2`. -/
def LoadLeHalf [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : I → V → ℝ) : Prop := ∀ i u, P i u ≠ 0 → load G P i u ≤ 1 / 2

omit [Fintype V] in
/-- The row `i` is simple: each of its labels has conflicts in at most one other row. Different
labels may have them in different rows. -/
def IsSimple (G : SimpleGraph V) (P : I → V → ℝ) (i : I) : Prop :=
  ∀ j k u v v', i ≠ j → i ≠ k → P i u ≠ 0 → P j v ≠ 0 → P k v' ≠ 0 →
    G.Adj u v → G.Adj u v' → j = k

/-- The probability of a conflict between the rows `i` and `j`. -/
def link (G : SimpleGraph V) [DecidableRel G.Adj] (P : I → V → ℝ) (i j : I) : ℝ :=
  ∑ u, P i u * rowLoad G P j u

/-- The condition on the pairs of rows of Theorem 4.1, with numbers `α i j`. -/
structure PairCondition [Fintype I] [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : I → V → ℝ) (α : I → I → ℝ) : Prop where
  nonneg : ∀ i j, i ≠ j → 0 ≤ α i j
  sum_le : ∀ i, ∑ j ∈ univ.erase i, α i j ≤ 1
  le_mul : ∀ i j, i ≠ j → link G P i j ≤ α i j * α j i
  two_mul_le : ∀ i j, i ≠ j → 2 * link G P i j ≤ min (α i j) (α j i)

/-- Two rows are adjacent if some label of the one is in conflict with some label of the other. -/
def rowGraph (G : SimpleGraph V) (P : I → V → ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ u v, P i u ≠ 0 ∧ P j v ≠ 0 ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨h, u, v, hu, hv, huv⟩ ↦ ⟨h.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The number `h` of conflicts in a choice, one for each pair of rows. -/
noncomputable def conflicts (G : SimpleGraph V) (x : I → V) : ℕ := (G.comap x).edgeSet.ncard

/-- The probability of exactly `m` conflicts. -/
noncomputable def conflictProb [Fintype I] [DecidableEq I] (G : SimpleGraph V) (P : I → V → ℝ)
    (m : ℕ) : ℝ := ∑ x : I → V with conflicts G x = m, prob P x

/-- The polynomial `F t`, the mean of `t ^ h`. -/
noncomputable def genPoly [Fintype I] [DecidableEq I] (G : SimpleGraph V) (P : I → V → ℝ) :
    ℝ[X] := ∑ x : I → V, C (prob P x) * X ^ conflicts G x

/-- The inequality (D), in the variable `t = tanh x ^ 2`; see `ineqD_iff`. -/
def IneqD (n : ℕ) (F : ℝ[X]) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → 4 * t * (1 - t) * F.derivative.derivative.eval t +
    (2 * (1 - t) + 4 * (n - 1) * t) * F.derivative.eval t - n * (n - 1) * F.eval t ≤ 0

/-- The ring with `n` rows. The label `(i, true)` stands for the half `A i` of row `i` and
`(i, false)` for the half `B i`, and `B i` is in conflict with `A (i + 1)`. -/
def ringGraph (n : ℕ) : SimpleGraph (ZMod n × Bool) :=
  SimpleGraph.fromRel fun u v ↦ u.2 = false ∧ v = (u.1 + 1, true)

open scoped Classical in
/-- The sum of `(1 + z) ^ k` over all choices of one half from each row, where `k` is the number of
clear rows. -/
noncomputable def halvesPoly {n : ℕ} [NeZero n] (G : SimpleGraph (ZMod n × Bool)) : ℝ[X] :=
  ∑ h : ZMod n → Bool, (1 + X) ^ clearRows G fun i ↦ (i, h i)

/-- **A system near the ring.** The half `A i` of row `i` has the weight `1 / 2`, and the other
labels form the half `B i`. Each label of `B i` has conflicts with labels of `A (i + 1)` of weight
at least `(1 - ε) / 2`, and each label of `A (i + 1)` with labels of `B i` of this weight. There is
no condition on other conflicts. -/
structure IsNearRing [DecidableEq V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod n → V → ℝ) (A : ZMod n → Finset V) (ε : ℝ) : Prop where
  half : ∀ i, ∑ u ∈ A i, P i u = 1 / 2
  right : ∀ i u, P i u ≠ 0 → u ∉ A i →
    (1 - ε) / 2 ≤ ∑ v ∈ A (i + 1) with G.Adj u v, P (i + 1) v
  left : ∀ i v, P (i + 1) v ≠ 0 → v ∈ A (i + 1) →
    (1 - ε) / 2 ≤ ∑ u ∈ (A i)ᶜ with G.Adj u v, P i u

/-- The label `u` of row `i` and the label `v` of row `k` are in the halves `B j` and `A (j + 1)`
for some `j`, where `B j` consists of the labels of row `j` that are not in `A j`. In the ring
these are the pairs in conflict. -/
def IsRingPair [DecidableEq V] {n : ℕ} (A : ZMod n → Finset V) (i k : ZMod n) (u v : V) : Prop :=
  (k = i + 1 ∧ u ∉ A i ∧ v ∈ A k) ∨ (i = k + 1 ∧ v ∉ A k ∧ u ∈ A i)

instance [DecidableEq V] {n : ℕ} (A : ZMod n → Finset V) (i k : ZMod n) (u v : V) :
    Decidable (IsRingPair A i k u v) := inferInstanceAs (Decidable (_ ∨ _))

/-- **A system with few added conflicts.** The half `A i` of row `i` has the weight `1 / 2`. For
each label the conflicts that are not in the ring have weight at most `1 / 1000`. Any number of
conflicts of the ring may be missing. -/
structure HasFewAdded [DecidableEq V] {n : ℕ} [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ZMod n → V → ℝ) (A : ZMod n → Finset V) : Prop where
  half : ∀ i, ∑ u ∈ A i, P i u = 1 / 2
  added : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v with G.Adj u v ∧ ¬ IsRingPair A i k u v, P k v ≤ 1 / 1000

/-- Four times the weight of the pairs of labels in `B i` and `A (i + 1)` that are not in conflict.
It is `1` if there are no conflicts between these halves. -/
def missing [DecidableEq V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (P : ZMod n → V → ℝ)
    (A : ZMod n → Finset V) (i : ZMod n) : ℝ :=
  4 * ∑ u ∈ (A i)ᶜ, ∑ v ∈ A (i + 1) with ¬ G.Adj u v, P i u * P (i + 1) v

end Definitions

variable {I J V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G} {P : I → V → ℝ}

omit [Fintype I] [DecidableEq I] in
private lemma rowLoad_eq (j : I) (u : V) : rowLoad G P j u = ClearRows.rowLoad G P j u := by
  simp [rowLoad, ClearRows.rowLoad, ClearRows.conf, sum_filter]

omit [Fintype I] [DecidableEq I] in
private lemma link_eq (i j : I) : link G P i j = ClearRows.link G P i j := by
  simp only [link, ClearRows.link, rowLoad_eq]

private lemma PairCondition.system {α : I → I → ℝ} (h : PairCondition G P α) (rows : IsRows P) :
    ClearRows.Links.System (ClearRows.link G P) α univ := by
  refine ⟨ClearRows.link_symm, fun i _ j _ _ ↦ ClearRows.link_nonneg rows.1 i j,
    fun i _ j _ ↦ h.nonneg i j, fun i _ j _ hij ↦ ?_, fun i _ j _ hij ↦ ?_, fun i _ ↦ h.sum_le i⟩
  · exact (link_eq i j).symm.trans_le (h.le_mul i j hij)
  · have h1 := (h.two_mul_le i j hij).trans (min_le_left _ _)
    rw [link_eq] at h1
    linarith

private lemma load_eq (i : I) (u : V) : load G P i u = ∑ j, ClearRows.load G P i j u := by
  simp only [load, ClearRows.sum_load, rowLoad_eq]

private lemma LoadLeHalf.half (h : LoadLeHalf G P) : ClearRows.Half G P := fun i u hu ↦
  (load_eq i u).symm.trans_le (h i u hu)

private lemma IsNearRing.system [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (h : IsNearRing G P A ε) (rows : IsRows P)
    (half : LoadLeHalf G P) : ClearRows.NearRing.System G P A ε := by
  refine ⟨rows.1, rows.2, h.half, fun i u hu ↦ ?_, fun i u hu hA ↦ ?_, fun i v hv hA ↦ ?_⟩
  · simpa only [load, rowLoad, sum_filter] using half i u hu
  · simpa only [sum_filter] using h.right i u hu hA
  · simpa only [sum_filter] using h.left i v hv hA

private lemma HasFewAdded.system [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} (h : HasFewAdded G P A) (rows : IsRows P) (half : LoadLeHalf G P) :
    ClearRows.RingBlocks.System G P A := by
  refine ⟨rows.1, rows.2, h.half, fun i u hu ↦ ?_, fun i u hu ↦ ?_⟩
  · simpa only [load, rowLoad, sum_filter] using half i u hu
  · refine (sum_congr rfl fun k _ ↦ ?_).trans_le (h.added i u hu)
    rw [sum_filter]
    exact sum_congr rfl fun v _ ↦ if_congr Iff.rfl rfl rfl

private lemma noConflict_eq_free {n : ℕ} [NeZero n] (P : ZMod n → V → ℝ) :
    noConflict G P = ClearRows.RingBlocks.free G P := by
  simp [noConflict, prob, ClearRows.RingBlocks.free, ClearRows.NearRing.mean,
    ClearRows.RingBlocks.noConflict, sum_filter]

private lemma groups {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j')) : ClearRows.Groups.Rows G P := by
  have m0 (i : I ⊕ J) (u : V) : 0 ≤ rowLoad G P i u := sum_nonneg fun v _ ↦ rows.1 i v
  have e (i : I ⊕ J) (u : V) :
      ∑ v, P i v * (if G.Adj u v then 1 else 0) = rowLoad G P i u := by
    simp [rowLoad, sum_filter]
  refine ⟨rows.1, rows.2, fun i i' u v hu hv hi huv ↦
    left i i' ⟨by simpa using hi, u, v, hu, hv, huv⟩, fun j j' u v hu hv hj huv ↦
    right j j' ⟨by simpa using hj, u, v, hu, hv, huv⟩, fun i j j' u v v' hu hv hv' h h' ↦
    Sum.inr_injective (simple i _ _ u v v' (by simp) (by simp) hu hv hv' h h'),
    fun i u hu ↦ ?_, fun j v hv ↦ ?_⟩
  · refine le_trans ?_ (half (.inl i) u hu)
    simp only [e]
    refine (sum_map univ Function.Embedding.inr fun i ↦ rowLoad G P i u).symm.trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by aesop) fun i _ _ ↦ m0 i u
  · refine le_trans ?_ (half (.inr j) v hv)
    simp only [G.adj_comm _ v, e]
    refine (sum_map univ Function.Embedding.inl fun i ↦ rowLoad G P i v).symm.trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by aesop) fun i _ _ ↦ m0 i v

variable (G)

/-! ### Simple rows (Theorem 3.1) -/

/-- **The coefficients.** If all rows are simple and `m < n`, then the mean number of sets of `m`
clear rows is at least `n.choose m / 2 ^ m`. -/
theorem choose_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) {m : ℕ} (hm : m < Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) :=
  ClearRows.Links.choose_le rows.1 rows.2 (fun i _ ↦ simple i) half.half hm

/-- **The probability of no conflict** is at least `2 / 2 ^ n`, if all rows are simple. -/
theorem two_div_le [Nonempty I] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) : 2 / 2 ^ Fintype.card I ≤ noConflict G P :=
  ClearRows.Links.two_div_le rows.1 rows.2 (fun i _ ↦ simple i) half.half

/-- **All coefficients together:** if all rows are simple and `k` is the number of clear rows, then
the mean of `(1 + z) ^ k` is at least `(1 + z / 2) ^ n + (z / 2) ^ n` in every coefficient. -/
theorem coeff_le [Nonempty I] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) (m : ℕ) :
    ((1 + C (1 / 2) * X : ℝ[X]) ^ Fintype.card I + (C (1 / 2) * X) ^ Fintype.card I).coeff m ≤
      (∑ x : I → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := by
  have h := ClearRows.Links.coeff_ring_le rows.1 rows.2
    (ClearRows.Links.system rows.1 rows.2 (fun i _ ↦ simple i) half.half) m
  rw [ClearRows.Links.ring, ite_eq_right Fintype.card_ne_zero] at h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow]
  exact h

/-! ### A condition on the pairs of rows (Theorem 4.1) -/

/-- **All coefficients together,** under the condition on the pairs of rows. The loads need not be
at most `1 / 2`. -/
theorem coeff_le_of_pairCondition [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    {α : I → I → ℝ} (h : PairCondition G P α) (m : ℕ) :
    ((1 + C (1 / 2) * X : ℝ[X]) ^ Fintype.card I + (C (1 / 2) * X) ^ Fintype.card I).coeff m ≤
      (∑ x : I → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := by
  have h := ClearRows.Links.coeff_ring_le rows.1 rows.2 (h.system rows) m
  rw [ClearRows.Links.ring, ite_eq_right Fintype.card_ne_zero] at h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow]
  exact h

/-- **The coefficients,** under the condition on the pairs of rows. -/
theorem choose_le_of_pairCondition {P : I → V → ℝ} (rows : IsRows P) {α : I → I → ℝ}
    (h : PairCondition G P α) {m : ℕ} (hm : m < Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) :=
  ClearRows.Links.choose_le_of_system rows.1 rows.2 (h.system rows) hm

/-- The condition holds if, for every row `i`, the sum of `max √p (2 * p)` over the probabilities
`p` of a conflict with the other rows is at most `1`. -/
theorem pairCondition_of_sqrt {P : I → V → ℝ} (rows : IsRows P)
    (h : ∀ i, ∑ j ∈ univ.erase i, max √(link G P i j) (2 * link G P i j) ≤ 1) :
    PairCondition G P fun i j ↦ max √(link G P i j) (2 * link G P i j) := by
  have symm (i j : I) : link G P i j = link G P j i := by
    rw [link_eq, link_eq, ClearRows.link_symm]
  have l0 (i j : I) : 0 ≤ link G P i j :=
    (ClearRows.link_nonneg rows.1 i j).trans_eq (link_eq i j).symm
  refine ⟨fun i j _ ↦ le_max_of_le_left (sqrt_nonneg _), h, fun i j _ ↦ ?_, fun i j _ ↦ ?_⟩
  · rw [symm j i]
    exact (mul_self_sqrt (l0 i j)).symm.trans_le (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (sqrt_nonneg _) (le_max_of_le_left (sqrt_nonneg _)))
  · rw [symm j i, min_self]
    exact le_max_right _ _

/-! ### An average load of at most one quarter (Theorem 4.2) -/

/-- **The coefficients.** For every row let the probabilities of a conflict with the other rows have
the sum at most `1 / 4`. Then the mean number of sets of `m` clear rows is at least
`(1 + m / n) * n.choose m / 2 ^ m`, for every `m`. -/
theorem choose_le_of_average_load [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (average : ∀ i, ∑ j ∈ univ.erase i, link G P i j ≤ 1 / 4) (m : ℕ) :
    (1 + m / Fintype.card I) * ((Fintype.card I).choose m / 2 ^ m : ℝ) ≤
      mean P fun x ↦ ((clearRows G x).choose m : ℝ) := by
  refine ClearRows.Links.choose_le_of_smallSums rows.1 rows.2 ⟨ClearRows.link_symm,
    fun i _ j _ _ ↦ ClearRows.link_nonneg rows.1 i j, fun i _ ↦ ?_⟩ m
  simpa only [link_eq] using average i

/-- **All coefficients together:** the mean of `(1 + z) ^ k`, where `k` is the number of clear rows,
is at least `(1 + z) * (1 + z / 2) ^ (n - 1)` in every coefficient. -/
theorem coeff_le_of_average_load [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (average : ∀ i, ∑ j ∈ univ.erase i, link G P i j ≤ 1 / 4) (m : ℕ) :
    ((1 + X) * (1 + C (1 / 2) * X) ^ (Fintype.card I - 1) : ℝ[X]).coeff m ≤
      (∑ x : I → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m := by
  have h := choose_le_of_average_load G rows average m
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  have h2 := ClearRows.Links.coeff_bound n m
  rw [← Nat.succ_eq_add_one, ← hn] at h2
  rw [← h2, ClearRows.Links.w_eq] at h
  rw [hn, Nat.succ_sub_one]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow]
  exact h

/-! ### Two and three rows, small components, and unions (Theorems 5.1 to 5.3, Section 1) -/

/-- **Two rows.** The mean number of sets of two clear rows is at least `n.choose 2 / 4`. -/
theorem choose_two_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) :
    ((Fintype.card I).choose 2 : ℝ) / 2 ^ 2 ≤ mean P fun x ↦ ((clearRows G x).choose 2 : ℝ) :=
  ClearRows.Pairs.choose_two_le rows.1 rows.2 half.half

/-- **Three rows.** The mean number of sets of three clear rows is at least `n.choose 3 / 8`, if
there are at least four rows. -/
theorem choose_three_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (four : 4 ≤ Fintype.card I) :
    ((Fintype.card I).choose 3 : ℝ) / 2 ^ 3 ≤ mean P fun x ↦ ((clearRows G x).choose 3 : ℝ) := by
  let S : ClearRows.Triples.System I V :=
    { prob := P
      prob_nonneg := rows.1
      sum_prob := rows.2
      c := fun u v ↦ if G.Adj u v then 1 else 0
      c_eq := fun u v ↦ by split_ifs <;> simp
      c_symm := fun u v ↦ by simp only [G.adj_comm]
      c_self := fun u ↦ by simp }
  have clear (x : I → V) : ClearRows.Triples.free S x = clearRows G x := by
    simp [ClearRows.Triples.free, clearRows, S]
  have small : ClearRows.Triples.Half S := fun i u hu ↦ by
    simpa only [load, rowLoad, sum_filter, ClearRows.Triples.System.mass, S, mul_ite, mul_one,
      mul_zero] using half i u hu
  have h := ClearRows.Triples.le_expect small four
  simp only [clear] at h
  norm_num
  exact h

/-- **Small components.** If every connected component of the graph of rows has at most five rows,
then the mean number of sets of `m` clear rows is at least `n.choose m / 2 ^ m`, for every `m`. -/
theorem choose_le_of_components {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (small : ∀ c : (rowGraph G P).ConnectedComponent, c.supp.ncard ≤ 5) (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) :=
  ClearRows.Sets.bound_of_components rows.1 rows.2 half.half small m

/-- **Unions.** The bound for all `m` passes from two systems to their union, if there are no
conflicts between them. -/
theorem choose_le_union {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (apart : ∀ i j u v, P (.inl i) u ≠ 0 → P (.inr j) v ≠ 0 → ¬ G.Adj u v)
    (left : ∀ m, ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤
      mean (fun i ↦ P (.inl i)) fun x ↦ ((clearRows G x).choose m : ℝ))
    (right : ∀ m, ((Fintype.card J).choose m : ℝ) / 2 ^ m ≤
      mean (fun j ↦ P (.inr j)) fun x ↦ ((clearRows G x).choose m : ℝ)) (m : ℕ) :
    ((Fintype.card (I ⊕ J)).choose m : ℝ) / 2 ^ m ≤
      mean P fun x ↦ ((clearRows G x).choose m : ℝ) :=
  ClearRows.Sets.Bound.sum rows.1 apart left right m

/-! ### One arbitrary row (Theorem A.1 and Lemma A.2) -/

/-- **The bound for each label.** The row `o` is arbitrary, the other rows are simple, and `n ≥ 4`.
Then row `o` has the label `u` and there is no conflict with probability at least
`P o u * (2 - 2 * load G P o u) / 2 ^ (n - 1)`. For `P o u ≠ 0` this is a bound for the probability
of no conflict, given that row `o` has the label `u`. -/
theorem label_le [DecidableEq V] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o : I}
    (simple : ∀ i, i ≠ o → IsSimple G P i) (four : 4 ≤ Fintype.card I) (u : V) :
    P o u * ((2 - 2 * load G P o u) / 2 ^ (Fintype.card I - 1)) ≤
      ∑ x : I → V with x o = u ∧ ∀ i j, ¬ G.Adj (x i) (x j), prob P x := by
  simpa only [load, rowLoad_eq, prob] using ClearRows.label_le rows.1 rows.2
    (fun i hi ↦ simple i (ne_of_mem_erase hi)) half.half four u

/-- **One arbitrary row.** If all rows but one are simple, then the probability of no conflict is at
least `2 / 2 ^ n`. -/
theorem two_div_le_of_one_arbitrary {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    {o : I} (simple : ∀ i, i ≠ o → IsSimple G P i) : 2 / 2 ^ Fintype.card I ≤ noConflict G P := by
  classical
  exact ClearRows.two_div_le_of_one_arbitrary rows.1 rows.2
    (fun i hi ↦ simple i (ne_of_mem_erase hi)) half.half

/-- **Blocked labels.** Let all rows be simple and `n ≥ 3`. The labels `B i` of row `i` are blocked,
and `s` is the sum of their probabilities over all rows. Then the probability of no conflict and no
blocked label is at least `max 0 (2 - 2 * s) / 2 ^ n`. -/
theorem field_le [DecidableEq V] {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (simple : ∀ i, IsSimple G P i) (three : 3 ≤ Fintype.card I) (B : I → Finset V) :
    max 0 (2 - 2 * ∑ i, ∑ u ∈ B i, P i u) / 2 ^ Fintype.card I ≤
      ∑ x : I → V with (∀ i, x i ∉ B i) ∧ ∀ i j, ¬ G.Adj (x i) (x j), prob P x := by
  have h := ClearRows.field_le (B := B) (s := univ) rows.1 rows.2 (fun i _ ↦ simple i) half.half
    (by rw [card_univ]; omega) (by rw [card_univ]; omega)
  refine h.trans_eq ?_
  rw [ClearRows.mean, sum_filter]
  exact sum_congr rfl fun x _ ↦ by simp [ClearRows.ok, ClearRows.prob, prob]

/-! ### Two arbitrary rows (Theorems B.1 and B.2) -/

/-- **Two arbitrary rows without heavy pairs.** The rows `o` and `o'` are arbitrary and the others
are simple. For two rows `i` and `j` other than `o` and `o'`, the labels of row `i` that have
conflicts with row `j` have probability at most `1 / 2` together, or the same holds for `j` and `i`.
Then the probability of no conflict is at least `2 / 2 ^ n`. -/
theorem two_div_le_of_light {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o o' : I}
    (ne : o ≠ o') (simple : ∀ i, i ≠ o → i ≠ o' → IsSimple G P i)
    (light : ∀ i j, i ≠ o → i ≠ o' → j ≠ o → j ≠ o' → i ≠ j →
      ∑ u with ∃ v, P j v ≠ 0 ∧ G.Adj u v, P i u ≤ 1 / 2 ∨
        ∑ u with ∃ v, P i v ≠ 0 ∧ G.Adj u v, P j u ≤ 1 / 2) :
    2 / 2 ^ Fintype.card I ≤ noConflict G P := by
  classical
  refine ClearRows.two_div_le_of_light rows.1 half.half rows.2 ne (fun i hi ↦ simple i
    (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)) fun i j hi hi' hj hj' hij ↦ ?_
  simpa only [ClearRows.share, mul_ite, mul_one, mul_zero, sum_filter] using
    light i j hi hi' hj hj' hij

/-- **Two arbitrary rows that are often in conflict.** The rows `o` and `o'` are arbitrary, the
others are simple, and `n ≥ 5`. Then the probability of no conflict is at least
`4 * link G P o o' * (2 / 2 ^ n)`. -/
theorem link_mul_le {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o o' : I}
    (ne : o ≠ o') (simple : ∀ i, i ≠ o → i ≠ o' → IsSimple G P i) (five : 5 ≤ Fintype.card I) :
    4 * link G P o o' * (2 / 2 ^ Fintype.card I) ≤ noConflict G P := by
  simpa only [link_eq, noConflict, prob] using ClearRows.link_mul_le rows.1 rows.2 ne
    (fun i hi ↦ simple i (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi))
    half.half five

/-- The bound `2 / 2 ^ n`, if a conflict between the two arbitrary rows has probability at least
`1 / 4`. -/
theorem two_div_le_of_quarter {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P) {o o' : I}
    (ne : o ≠ o') (simple : ∀ i, i ≠ o → i ≠ o' → IsSimple G P i) (five : 5 ≤ Fintype.card I)
    (quarter : 1 / 4 ≤ link G P o o') : 2 / 2 ^ Fintype.card I ≤ noConflict G P := by
  refine le_trans ?_ (link_mul_le G rows half ne simple five)
  exact le_mul_of_one_le_left (by positivity) (by linarith)

/-! ### Any number of arbitrary rows (Theorems B.3 and B.4) -/

/-- **Any number of arbitrary rows.** The rows `I` are simple, the rows `J` are arbitrary, and there
are no conflicts inside these two groups. If each arbitrary row has conflicts with at most two of
the `N ≥ 1` simple rows, then the probability of no conflict is at least `2 / 4 ^ N`. -/
theorem two_div_le_of_groups [Nonempty I] {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j'))
    (two : ∀ j, {i | (rowGraph G P).Adj (.inl i) (.inr j)}.ncard ≤ 2) :
    2 / 4 ^ Fintype.card I ≤ noConflict G P := by
  refine ClearRows.Groups.two_div_le (groups rows half simple left right) fun j ↦ ?_
  simpa [rowGraph] using two j

/-- **At most three simple rows.** The rows `I` are simple, the rows `J` are arbitrary, and there
are no conflicts inside these two groups. If there are `N` simple rows with `1 ≤ N ≤ 3`, then the
probability of no conflict is at least `2 / 4 ^ N`, for any number of arbitrary rows. -/
theorem two_div_le_of_three_simple [Nonempty I] {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j')) (three : Fintype.card I ≤ 3) :
    2 / 4 ^ Fintype.card I ≤ noConflict G P :=
  ClearRows.Groups.two_div_le_of_card_le (groups rows half simple left right) three

/-- **Theorem B.4.** Theorem B.3 holds also if one arbitrary row `o` has conflicts with any number
of simple rows. -/
theorem two_div_le_of_groups_except_one [Nonempty I] {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (simple : ∀ i, IsSimple G P (.inl i))
    (left : ∀ i i', ¬ (rowGraph G P).Adj (.inl i) (.inl i'))
    (right : ∀ j j', ¬ (rowGraph G P).Adj (.inr j) (.inr j')) (o : J)
    (two : ∀ j ≠ o, {i | (rowGraph G P).Adj (.inl i) (.inr j)}.ncard ≤ 2) :
    2 / 4 ^ Fintype.card I ≤ noConflict G P := by
  classical
  refine ClearRows.Groups.two_div_le_except_one (groups rows half simple left right) o
    fun j hj ↦ ?_
  simpa [rowGraph] using two j hj

/-! ### Near the ring (Theorems 11.1 to 11.3) -/

/-- **One conflict in the ring.** Let `x` and `y` be labels of different rows of the ring. When the
conflict of `x` and `y` is added, the loss in every coefficient is at most `3 / 4` of the gain when
any one conflict of the ring is removed. If `x` and `y` are in conflict already, the loss is
zero. -/
theorem loss_le_gain {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x y : ZMod n × Bool} (hxy : x.1 ≠ y.1)
    (i : ZMod n) (m : ℕ) :
    (halvesPoly (ringGraph n) - halvesPoly (ringGraph n ⊔ SimpleGraph.edge x y)).coeff m ≤
      3 / 4 * (halvesPoly ((ringGraph n).deleteEdges {s((i, false), (i + 1, true))}) -
        halvesPoly (ringGraph n)).coeff m := by
  classical
  have e (G : SimpleGraph (ZMod n × Bool)) [DecidableRel G.Adj] :
      halvesPoly G = ClearRows.NearRing.total G := by
    rw [halvesPoly, ClearRows.NearRing.total, ClearRows.NearRing.w_eq]
    simp only [clearRows, ClearRows.NearRing.clear]
  simp only [e]
  refine ClearRows.NearRing.loss_le_gain hn (G := ringGraph n)
    (G' := ringGraph n ⊔ SimpleGraph.edge x y)
    (G'' := (ringGraph n).deleteEdges {s((i, false), (i + 1, true))}) (fun u v ↦ ?_) hxy
    (fun u v ↦ ?_) i (fun u v h ↦ SimpleGraph.deleteEdges_le _ h) (by simp) m
  · rw [ringGraph, SimpleGraph.fromRel_adj, and_iff_right_of_imp]
    · rfl
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) rfl <;> rw [h2] at h1 <;> simp at h1
  · rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩ <;> grind

/-- **All coefficients together,** for a system near the ring: the mean of `(1 + z) ^ k`, where `k`
is the number of clear rows, is at least `(1 + z / 2) ^ n + (z / 2) ^ n` in every coefficient. -/
theorem coeff_le_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    (m : ℕ) : ((1 + C (1 / 2) * X : ℝ[X]) ^ n + (C (1 / 2) * X) ^ n).coeff m ≤
      (∑ x : ZMod n → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m :=
  ClearRows.NearRing.coeff_le hn h0 h1 (near.system rows half) m

/-- **The coefficients,** for a system near the ring and `m < n`. -/
theorem choose_le_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    {m : ℕ} (hm : m < n) :
    (n.choose m : ℝ) / 2 ^ m ≤ mean P fun x ↦ ((clearRows G x).choose m : ℝ) :=
  ClearRows.NearRing.choose_le hn h0 h1 (near.system rows half) hm

/-- **The probability of no conflict** is at least `2 / 2 ^ n` for a system near the ring. -/
theorem two_div_le_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1))) :
    2 / 2 ^ n ≤ noConflict G P := by
  have h := ClearRows.NearRing.prob_le hn h0 h1 (near.system rows half)
  simpa only [noConflict, prob, sum_filter, mul_ite, mul_one, mul_zero] using h

/-- **Equality only for the ring.** If the bound for a system near the ring is attained in one
coefficient `m` with `1 ≤ m ≤ n`, then the conflicts between labels of positive weight are exactly
those of the ring. -/
theorem adj_iff_of_nearRing [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    {A : ZMod n → Finset V} {ε : ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (near : IsNearRing G P A ε) (hn : 3 ≤ n) (h0 : 0 ≤ ε) (h1 : ε ≤ 4 / (7 * n * (n - 1)))
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n)
    (heq : (∑ x : ZMod n → V, C (prob P x) * (1 + X) ^ clearRows G x).coeff m =
      ((1 + C (1 / 2) * X : ℝ[X]) ^ n + (C (1 / 2) * X) ^ n).coeff m)
    {i j : ZMod n} (hij : i ≠ j) {u v : V} (hu : P i u ≠ 0) (hv : P j v ≠ 0) :
    G.Adj u v ↔ (j = i + 1 ∧ u ∉ A i ∧ v ∈ A j) ∨ (i = j + 1 ∧ v ∉ A j ∧ u ∈ A i) :=
  ClearRows.NearRing.eq_ring hn h0 h1 (near.system rows half) hm hm' heq hij hu hv

/-- **Theorem 11.3.** With few added conflicts, there is no conflict with probability at least
`2 / 2 ^ n`. The distance `1 / 1000` from the ring does not depend on `n`. -/
theorem two_div_le_of_fewAdded [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    (rows : IsRows P) (half : LoadLeHalf G P) (hn : 3 ≤ n) {A : ZMod n → Finset V}
    (h : HasFewAdded G P A) : 2 / 2 ^ n ≤ noConflict G P := by
  rw [noConflict_eq_free]
  exact (h.system rows half).two_div_le hn

/-- **Theorem 11.3**, the stronger bound. Each `i` contributes the measure of the missing conflicts
between `B i` and `A (i + 1)`, but at most `1 / 500`. -/
theorem add_div_le_of_fewAdded [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    (rows : IsRows P) (half : LoadLeHalf G P) (hn : 3 ≤ n) {A : ZMod n → Finset V}
    (h : HasFewAdded G P A) :
    (2 + (∑ i, min (1 / 500) (missing G P A i)) / 3) / 2 ^ n ≤ noConflict G P := by
  rw [noConflict_eq_free]
  simpa only [missing, sum_filter, ite_not] using (h.system rows half).add_div_le hn

/-- **Theorem 11.3**, the case of equality: the conflicts between labels of positive weight are
those of the ring. -/
theorem adj_iff_of_fewAdded [DecidableEq V] {n : ℕ} [NeZero n] {P : ZMod n → V → ℝ}
    (rows : IsRows P) (half : LoadLeHalf G P) (hn : 3 ≤ n) {A : ZMod n → Finset V}
    (h : HasFewAdded G P A) (heq : noConflict G P = 2 / 2 ^ n) {i k : ZMod n} (hik : i ≠ k)
    {u v : V} (hu : P i u ≠ 0) (hv : P k v ≠ 0) : G.Adj u v ↔ IsRingPair A i k u v := by
  rw [noConflict_eq_free] at heq
  exact (h.system rows half).adj_iff hn heq hik hu hv

/-! ### The inequality (D) (Theorems 12.1 and 12.2) -/

/-- The second form of (D): `K'' ≤ n ^ 2 * K` for `K x = cosh x ^ n * F (tanh x ^ 2)`. -/
theorem ineqD_iff (n : ℕ) (F : ℝ[X]) : IneqD n F ↔ ∀ x, 0 < x →
    deriv (deriv fun x ↦ cosh x ^ n * F.eval (tanh x ^ 2)) x ≤
      n ^ 2 * (cosh x ^ n * F.eval (tanh x ^ 2)) :=
  ClearRows.Flow.ineqD_iff

/-- **(D) implies the bound** `2 / 2 ^ n` for the probability of no conflict. -/
theorem two_div_le_of_ineqD [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (h : IneqD (Fintype.card I) (genPoly G P)) : 2 / 2 ^ Fintype.card I ≤ noConflict G P :=
  ClearRows.Flow.two_div_le_of_ineqD G rows.2 h

omit [DecidableRel G.Adj] in
/-- **Unions.** If (D) holds for the rows `I` and for the rows `J`, and there are no conflicts
between these parts, then (D) holds for all rows together. -/
theorem ineqD_union {P : I ⊕ J → V → ℝ} (rows : IsRows P)
    (apart : ∀ i j u v, P (.inl i) u ≠ 0 → P (.inr j) v ≠ 0 → ¬ G.Adj u v)
    (left : IneqD (Fintype.card I) (genPoly G fun i ↦ P (.inl i)))
    (right : IneqD (Fintype.card J) (genPoly G fun j ↦ P (.inr j))) :
    IneqD (Fintype.card (I ⊕ J)) (genPoly G P) :=
  ClearRows.Flow.ineqD_union G rows.1 apart left right

/-- **The variance.** If every load is exactly `1 / 2`, then the variance of the number of conflicts
is at least `n / 16`. -/
theorem le_variance {P : I → V → ℝ} (rows : IsRows P)
    (half : ∀ i u, P i u ≠ 0 → load G P i u = 1 / 2) : (Fintype.card I : ℝ) / 16 ≤
      mean P (fun x ↦ (conflicts G x : ℝ) ^ 2) - mean P (fun x ↦ (conflicts G x : ℝ)) ^ 2 :=
  ClearRows.Flow.le_variance rows.2 (fun i u hu ↦ (load_eq i u).symm.trans (half i u hu)) rows.1

/-- **(D) for small components:** it holds if every connected component of the graph of rows has at
most five rows. -/
theorem ineqD_of_components {P : I → V → ℝ} (rows : IsRows P) (half : LoadLeHalf G P)
    (small : ∀ c : (rowGraph G P).ConnectedComponent, c.supp.ncard ≤ 5) :
    IneqD (Fintype.card I) (genPoly G P) :=
  ClearRows.Flow.ineqD_of_components rows.1 rows.2 half.half small

/-- The bound `2 / 2 ^ n`, if every connected component has at most five rows. -/
theorem two_div_le_of_components [Nonempty I] {P : I → V → ℝ} (rows : IsRows P)
    (half : LoadLeHalf G P) (small : ∀ c : (rowGraph G P).ConnectedComponent, c.supp.ncard ≤ 5) :
    2 / 2 ^ Fintype.card I ≤ noConflict G P :=
  two_div_le_of_ineqD G rows (ineqD_of_components G rows half small)

/-! ### Trees that refute (D) (Theorem 12.3) -/

/-- **The trees.** For every `k` there is a system with `n = (106 * 4 ^ k + 5) / 3` rows in which
exactly one conflict is at least `9 * 2 ^ 2 ^ k` times as likely as no conflict. -/
theorem exists_trees (k : ℕ) : ∃ (I V : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : I → V → ℝ),
      3 * Fintype.card I = 106 * 4 ^ k + 5 ∧ IsRows P ∧ LoadLeHalf G P ∧
      0 < conflictProb G P 0 ∧ 9 * 2 ^ 2 ^ k * conflictProb G P 0 ≤ conflictProb G P 1 := by
  obtain ⟨I, V, _, _, _, G, _, P, hn, h0, h1, half, h2, h3⟩ := ClearRows.Trees.exists_system k
  exact ⟨I, V, _, _, _, G, _, P, hn, ⟨h0, h1⟩, fun i u hu ↦ (load_eq i u).trans_le (half i u hu),
    h2, h3⟩

/-- **(D) is false** for a system with `36183` rows. -/
theorem not_ineqD : ∃ (I V : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : I → V → ℝ), Fintype.card I = 36183 ∧
      IsRows P ∧ LoadLeHalf G P ∧ ¬ IneqD (Fintype.card I) (genPoly G P) := by
  obtain ⟨I, V, _, _, _, G, _, P, hn, rows, half, h0, h1⟩ := exists_trees 5
  have hI : Fintype.card I = 36183 := by omega
  refine ⟨I, V, _, _, _, G, _, P, hI, rows, half, fun hD ↦ ?_⟩
  have h2 := ClearRows.Trees.le_of_bound h0 h1 (ClearRows.Flow.ineqD_iff.mp hD)
  norm_num [hI] at h2

/-- **No polynomial** `p n` can replace `n ^ 2` in (D): it fails for all large trees. -/
theorem no_polynomial (p : ℝ[X]) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ (I V : Type) (_ : Fintype I)
    (_ : DecidableEq I) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
    (P : I → V → ℝ), 3 * Fintype.card I = 106 * 4 ^ k + 5 ∧ IsRows P ∧ LoadLeHalf G P ∧
      ¬ ∀ x, 0 < x → deriv (deriv fun x ↦
          cosh x ^ Fintype.card I * (genPoly G P).eval (tanh x ^ 2)) x ≤
        p.eval (Fintype.card I : ℝ) *
          (cosh x ^ Fintype.card I * (genPoly G P).eval (tanh x ^ 2)) := by
  obtain ⟨k₀, hk⟩ := ClearRows.Trees.eventually_lt p
  refine ⟨k₀, fun k hk' ↦ ?_⟩
  obtain ⟨I, V, _, _, _, G, _, P, hn, rows, half, h0, h1⟩ := exists_trees k
  exact ⟨I, V, _, _, _, G, _, P, hn, rows, half, fun hD ↦
    (hk k hk' _ hn).not_ge (ClearRows.Trees.le_of_bound h0 h1 hD)⟩

end RowsWithoutConflicts

#print axioms RowsWithoutConflicts.choose_le
#print axioms RowsWithoutConflicts.two_div_le
#print axioms RowsWithoutConflicts.coeff_le
#print axioms RowsWithoutConflicts.coeff_le_of_pairCondition
#print axioms RowsWithoutConflicts.choose_le_of_pairCondition
#print axioms RowsWithoutConflicts.pairCondition_of_sqrt
#print axioms RowsWithoutConflicts.choose_le_of_average_load
#print axioms RowsWithoutConflicts.coeff_le_of_average_load
#print axioms RowsWithoutConflicts.choose_two_le
#print axioms RowsWithoutConflicts.choose_three_le
#print axioms RowsWithoutConflicts.choose_le_of_components
#print axioms RowsWithoutConflicts.choose_le_union
#print axioms RowsWithoutConflicts.label_le
#print axioms RowsWithoutConflicts.two_div_le_of_one_arbitrary
#print axioms RowsWithoutConflicts.field_le
#print axioms RowsWithoutConflicts.two_div_le_of_light
#print axioms RowsWithoutConflicts.link_mul_le
#print axioms RowsWithoutConflicts.two_div_le_of_quarter
#print axioms RowsWithoutConflicts.two_div_le_of_groups
#print axioms RowsWithoutConflicts.two_div_le_of_three_simple
#print axioms RowsWithoutConflicts.two_div_le_of_groups_except_one
#print axioms RowsWithoutConflicts.loss_le_gain
#print axioms RowsWithoutConflicts.coeff_le_of_nearRing
#print axioms RowsWithoutConflicts.choose_le_of_nearRing
#print axioms RowsWithoutConflicts.two_div_le_of_nearRing
#print axioms RowsWithoutConflicts.adj_iff_of_nearRing
#print axioms RowsWithoutConflicts.two_div_le_of_fewAdded
#print axioms RowsWithoutConflicts.add_div_le_of_fewAdded
#print axioms RowsWithoutConflicts.adj_iff_of_fewAdded
#print axioms RowsWithoutConflicts.ineqD_iff
#print axioms RowsWithoutConflicts.two_div_le_of_ineqD
#print axioms RowsWithoutConflicts.ineqD_union
#print axioms RowsWithoutConflicts.le_variance
#print axioms RowsWithoutConflicts.ineqD_of_components
#print axioms RowsWithoutConflicts.two_div_le_of_components
#print axioms RowsWithoutConflicts.exists_trees
#print axioms RowsWithoutConflicts.not_ineqD
#print axioms RowsWithoutConflicts.no_polynomial
