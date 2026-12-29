module

public import FewRows.Equality
public import FewRows.Eight.Ring
public import FewRows.Eight.Support
public import FewRows.Eight.PatternBound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The case of equality for eight rows

Extends the seven-row argument in `FewRows.PatternEquality`. A one-row
slack and six unmarked keys suffice. The last two tests record the
directions of the two halves in each row of a short cycle. The keys
use edge bits `8*i+j`, rows from bit 56 and marks from bit 80.

* `Group.mass_eq_half` obtains saturation from a zero group.
* `hasRing_of_keyMean` uses saturation and six zero means.
* `eq_two_div_iff_of_keyMean` transfers equality to simple graphs.

The structural implications use no certificate data.
`ThreeLayers.EqualityTests` connects them to graph-independent certificate
checks and gives the weighted, positive-support and counting criteria.
-/

@[expose] public section

open Finset

namespace FewRows

variable {V : Type*} [Fintype V]

section

variable {n : ℕ} [NeZero n] {G : ConflictGraph V (Fin n)}

/-- A group of labels in one row, with positive weight at the first label. -/
def Group.isRow (g : Group) : Bool :=
  g.edges.isEmpty && (Nat.beq g.mark 0 && (Nat.beq (Format.rowsOf g.labels) 0 &&
    (g.nonneg && Nat.blt 0 (g.label 0).weight)))

lemma Group.mass_eq_half {g : Group} {K : ℕ} (hg : g.isRow = true) (h : g.value G (K + 1) = 0)
    (pos : ∀ v, 0 < G.weight v) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) (u : V) :
    ∑ v, G.weight v * G.c u v = 1 / 2 := by
  simp only [isRow, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq, Nat.blt_eq] at hg
  obtain ⟨edges, mark, rows, nonneg, weight⟩ := hg
  have value_nonneg (x : ℕ) : 0 ≤ (g.label x).value := by
    unfold label Label.value
    by_cases hx : x < g.labels.length
    · have := List.all_eq_true.mp nonneg _ (List.getElem_mem hx)
      rw [List.getD_eq_getElem _ _ hx, ite_eq_right (by simpa using this)]
      exact Nat.cast_nonneg _
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
      simp
  have value_pos : 0 < (g.label 0).value := by
    refine (value_nonneg 0).lt_of_ne' ?_
    have : ((g.label 0).weight : ℝ) ≠ 0 := by exact_mod_cast weight.ne'
    unfold Label.value
    split_ifs
    exacts [neg_ne_zero.mpr this, this]
  have factor_nonneg (y : Fin (K + 1) → V) (x) : 0 ≤ G.indicator (edgeSet g.edges) y *
      G.factor g.mark y * (1 / 2 - G.mass (y x)) := mul_nonneg
    (mul_nonneg (G.indicator_nonneg _ y) (G.factor_nonneg _ y)) (sub_nonneg.mpr (G.sum_c_le _))
  have first := (sum_eq_zero_iff_of_nonneg fun (x : Fin (K + 1)) _ ↦ mul_nonneg (value_nonneg x)
    (G.mean_nonneg _ fun y ↦ factor_nonneg y x)).mp h 0 (mem_univ _)
  have mean := (mul_eq_zero.mp first).resolve_left value_pos.ne'
  have key := G.apply_eq_zero pos (f := fun _ y ↦ G.indicator (edgeSet g.edges) y *
    G.factor g.mark y * (1 / 2 - G.mass (y 0))) (fun _ y ↦ factor_nonneg y 0) mean
    (Equiv.swap 0 (G.row u)) (y := fun _ ↦ u) fun p ↦ by
      have : ConflictGraph.rowsFn n (K + 1) (Format.rowsOf g.labels) p = 0 := by
        have zero : octal 0 p = 0 := by rw [octal_eq, Nat.zero_div, Nat.zero_mod]
        rw [rows, ConflictGraph.rowsFn, zero]
        rfl
      rw [this, Equiv.swap_apply_left]
  have indicator : G.indicator (edgeSet g.edges) (fun _ : Fin (K + 1) ↦ u) = 1 :=
    ite_eq_left fun i j _ ↦ by simp [loop u u rfl, edges, edgeSet]
  have factor : G.factor g.mark (fun _ : Fin (K + 1) ↦ u) = 1 := by
    rw [mark]; simp
  rw [indicator, factor, one_mul, one_mul] at key
  exact (sub_eq_zero.mp key).symm

/-- Labels `l a` whose conflicts are given by `M` cannot exist, if the pattern in which labels may
be repeated has probability zero. The place `i` of the pattern has the label `role i`. -/
lemma not_pattern {K m key : ℕ} (h : G.keyMean K key = 0) (high : key >>> 80 = 0)
    (pos : ∀ v, 0 < G.weight v) (π : Equiv.Perm (Fin n)) (l : Fin m → V) (row : Fin m → Fin n)
    (M : Fin m → Fin m → Bool) (role : Fin K → Fin m) (hl : ∀ a, G.row (l a) = π (row a))
    (hrow : ∀ i : Fin K, Fin.ofNat n (octal (key >>> 56) i) = row (role i))
    (hM : ∀ i j : Fin K, i < j → key.testBit (8 * i + j) = M (role i) (role j)) :
    ¬ ∀ a b, G.c (l a) (l b) = 1 ↔ M a b = true := by
  intro hc
  have := G.apply_eq_zero pos (f := fun _ y ↦ G.indicator
    (fun i j ↦ key.testBit (8 * i + j) = true) y * G.factor (key >>> 80) y)
    (fun _ y ↦ mul_nonneg (G.indicator_nonneg _ y) (G.factor_nonneg _ y)) h π (y := l ∘ role)
    fun p ↦ (hl _).trans (congrArg π (hrow p).symm)
  have indicator : G.indicator (fun i j ↦ key.testBit (8 * i + j) = true) (l ∘ role) = 1 :=
    ite_eq_left fun i j hij ↦ (hc _ _).trans (by rw [← hM i j hij])
  rw [indicator, high] at this
  simp at this

end

variable {G : ConflictGraph V (Fin 8)}

/-- Once the direction of each label determines the links, any eight
specified directions that exist in their respective rows give an exact
pattern: precisely the mutually facing pairs are in conflict. -/
private lemma not_facing {key : ℕ} (h : G.keyMean 8 key = 0) (high : key >>> 80 = 0)
    (pos : ∀ v, 0 < G.weight v) {f : V → Fin 8}
    (link : ∀ u v, G.c u v = 1 ↔ f u = G.row v ∧ f v = G.row u)
    (π : Equiv.Perm (Fin 8)) (row dst : Fin 8 → Fin 8)
    (hrow : ∀ i : Fin 8, Fin.ofNat 8 (octal (key >>> 56) i) = row i)
    (edges : ∀ i j : Fin 8, i < j → key.testBit (8 * i + j) =
      decide (dst i = row j ∧ dst j = row i)) :
    ¬ ∀ i, G.Faces f (π (row i)) (π (dst i)) := by
  intro faces
  unfold ConflictGraph.Faces at faces
  choose l hl hd using faces
  refine not_pattern h high pos π l row
    (fun i j ↦ decide (dst i = row j ∧ dst j = row i)) id hl hrow edges ?_
  intro a b
  simp only [link, hd, hl, Equiv.apply_eq_iff_eq, decide_eq_true_eq]

private lemma perm_three {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm (Fin 8), π 0 = i ∧ π 1 = j ∧ π 2 = k :=
  ConflictGraph.exists_perm (by decide) (by decide) (by decide) hij hik hjk

private lemma conflict_ne (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    {u v : V} (h : G.c u v = 1) : G.row u ≠ G.row v := fun e ↦ by
  rw [loop u v e] at h
  exact zero_ne_one h

private lemma flip_c {u v : V} {a : ℝ} (h : G.c u v = a) : G.c v u = a := by
  rw [G.c_symm, h]

/-- Every label has at most one destination row if the open and closed
two-edge stars across three distinct rows are absent. -/
private lemma one_row_of_keyMean (pos : ∀ v, 0 < G.weight v)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (h₁ : G.keyMean 8 321120921047069974642880 = 0)
    (h₂ : G.keyMean 8 321120957075866993606848 = 0)
    (u v w : V) (h1 : G.c u v = 1) (h2 : G.c u w = 1) : G.row v = G.row w := by
  by_contra hvw
  obtain ⟨π, r0, r1, r2⟩ := perm_three (conflict_ne loop h1) (conflict_ne loop h2) hvw
  have hl : ∀ a, G.row (![u, v, w] a) = π (![0, 1, 2] a) := by
    simp [Fin.forall_fin_succ, r0, r1, r2]
  rcases G.c_eq v w with h | h
  · refine not_pattern h₁ (by decide) pos π ![u, v, w] ![0, 1, 2]
      ![![false, true, true], ![true, false, false], ![true, false, false]]
      ![0, 0, 0, 0, 0, 0, 1, 2] hl (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, loop, h1, h2, h, flip_c h1, flip_c h2, flip_c h]
  · refine not_pattern h₂ (by decide) pos π ![u, v, w] ![0, 1, 2]
      ![![false, true, true], ![true, false, true], ![true, true, false]]
      ![0, 0, 0, 0, 0, 0, 1, 2] hl (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, loop, h1, h2, h, flip_c h1, flip_c h2, flip_c h]

/-- Two disjoint edges and a three-edge path are the two ways a
rectangle of links between two rows can fail to close. -/
private lemma full_of_keyMean (pos : ∀ v, 0 < G.weight v)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (h₃ : G.keyMean 8 172366376625569917878304 = 0)
    (h₄ : G.keyMean 8 172366376625707895808128 = 0)
    (x x' y y' : V) (hx : G.row x = G.row x') (hy : G.row y = G.row y')
    (h1 : G.c x y = 1) (h2 : G.c x' y' = 1) : G.c x y' = 1 := by
  by_contra h
  have h := (G.c_eq _ _).resolve_right h
  obtain ⟨z, hz, hz'⟩ := G.exists_row_ne (by decide) (G.row x) (G.row y)
  obtain ⟨π, r0, r1, -⟩ := perm_three (conflict_ne loop h1) hz hz'
  have hl : ∀ a, G.row (![x, x', y, y'] a) = π (![0, 0, 1, 1] a) := by
    simp [Fin.forall_fin_succ, r0, r1, hx, hy]
  have hxx := loop _ _ hx
  have hyy := loop _ _ hy
  rcases G.c_eq x' y with h' | h'
  · refine not_pattern h₃ (by decide) pos π ![x, x', y, y'] ![0, 0, 1, 1]
      ![![false, false, true, false], ![false, false, false, true],
        ![true, false, false, false], ![false, true, false, false]]
      ![0, 1, 1, 1, 1, 2, 3, 3] hl (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, loop, h1, h2, h, h', hxx, hyy, flip_c h1, flip_c h2, flip_c h, flip_c h',
      flip_c hxx, flip_c hyy]
  · refine not_pattern h₄ (by decide) pos π ![x, x', y, y'] ![0, 0, 1, 1]
      ![![false, false, true, false], ![false, false, true, true],
        ![true, true, false, false], ![false, true, false, false]]
      ![0, 1, 1, 1, 1, 3, 3, 2] hl (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, loop, h1, h2, h, h', hxx, hyy, flip_c h1, flip_c h2, flip_c h, flip_c h',
      flip_c hxx, flip_c hyy]

/-- Six exact patterns of zero probability and saturated conflict mass
force a single ring. No inequalities on the other keys are required. -/
theorem hasRing_of_keyMean (pos : ∀ v, 0 < G.weight v)
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (half : ∀ u, ∑ v, G.weight v * G.c u v = 1 / 2)
    (h₁ : G.keyMean 8 321120921047069974642880 = 0)
    (h₂ : G.keyMean 8 321120957075866993606848 = 0)
    (h₃ : G.keyMean 8 172366376625569917878304 = 0)
    (h₄ : G.keyMean 8 172366376625707895808128 = 0)
    (h₅ : G.keyMean 8 342703611401927957422112 = 0)
    (h₆ : G.keyMean 8 515369747617316153073792 = 0) : G.HasRing := by
  refine G.exists_ring_eight loop half (one_row_of_keyMean pos loop h₁ h₂)
    (full_of_keyMean pos loop h₃ h₄) ?_
  intro f link ne rev
  constructor
  · intro i j k ij jk ki
    obtain ⟨π, p0, p1, p2⟩ := perm_three (ne _ _ ij) (ne _ _ ki).symm (ne _ _ jk)
    -- Triangle 0-1-2-0, with one repeated draw in each of rows 0 and 1.
    refine not_facing h₅ (by decide) pos link π
      ![0, 0, 0, 1, 1, 1, 2, 2] ![1, 1, 2, 2, 2, 0, 0, 1] (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, p0, p1, p2, ij, jk, ki, rev _ _ ij, rev _ _ jk, rev _ _ ki]
  · intro i j k l hik hjl ij jk kl li
    -- Square 0-2-1-3-0. Extend the first three images by one swap.
    obtain ⟨π, p0, p1, p2⟩ := perm_three hik (ne _ _ ij) (ne _ _ jk).symm
    let τ := Equiv.swap (π 3) l
    have fixed (a : Fin 8) (ha : a ≠ 3) (hl : π a ≠ l) : τ (π a) = π a :=
      Equiv.swap_apply_of_ne_of_ne (π.injective.ne ha) hl
    let σ := π.trans τ
    have q0 : σ 0 = i :=
      (fixed 0 (by decide) (by rw [p0]; exact (ne _ _ li).symm)).trans p0
    have q1 : σ 1 = k :=
      (fixed 1 (by decide) (by rw [p1]; exact ne _ _ kl)).trans p1
    have q2 : σ 2 = j := (fixed 2 (by decide) (by rw [p2]; exact hjl)).trans p2
    have q3 : σ 3 = l := Equiv.swap_apply_left _ _
    refine not_facing h₆ (by decide) pos link σ
      ![0, 0, 1, 1, 2, 2, 3, 3] ![3, 2, 3, 2, 1, 0, 1, 0] (by decide) (by decide) ?_
    simp [Fin.forall_fin_succ, q0, q1, q2, q3, ij, jk, kl, li,
      rev _ _ ij, rev _ _ jk, rev _ _ kl, rev _ _ li]

variable {L : Fin 8 → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
/-- Direct consequence of the seven vanishing tests on a weighted simple graph.
No hypothesis about the free key, a table, or equality itself is used. -/
theorem eq_and_ring_of_zero_tests (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    {row : Group} (hr : row.isRow = true)
    (zero : row.value (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts) 7 = 0)
    (h₁ : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).keyMean 8
      321120921047069974642880 = 0)
    (h₂ : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).keyMean 8
      321120957075866993606848 = 0)
    (h₃ : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).keyMean 8
      172366376625569917878304 = 0)
    (h₄ : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).keyMean 8
      172366376625707895808128 = 0)
    (h₅ : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).keyMean 8
      342703611401927957422112 = 0)
    (h₆ : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).keyMean 8
      515369747617316153073792 = 0) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 8 ∧
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A := by
  have loop := loop_ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts
  obtain ⟨σ, B, half, hB⟩ := hasRing_of_keyMean (G := ofSimpleGraph (fun v ↦ (pos v).le)
    total H conflicts) pos loop (Group.mass_eq_half hr zero pos loop) h₁ h₂ h₃ h₄ h₅ h₆
  let A (i) := {x : L i | (⟨i, x⟩ : Σ j, L j) ∈ B}
  have mass (i) : ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2 := by
    rw [← half i, Fintype.sum_sigma, Fintype.sum_eq_single i, sum_filter]
    · exact sum_congr rfl fun x _ ↦ if_congr (by simp [ofSimpleGraph, A]) rfl rfl
    · exact fun j hj ↦ sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hj h.1
  have ring : IsRing H A := by
    refine ⟨σ, fun i j x y hij ↦ ?_⟩
    have : (ofSimpleGraph (fun v ↦ (pos v).le) total H conflicts).c ⟨i, x⟩ ⟨j, y⟩ = 1 ↔
        H.Adj ⟨i, x⟩ ⟨j, y⟩ := by simp [ofSimpleGraph, hij.symm]
    rw [← this, hB]
    rfl
  exact ⟨ring.sum_eq total mass, A, mass, ring⟩

open scoped Classical in
/-- **The case of equality** for weighted rows from a certificate with exact patterns. -/
theorem eq_two_div_iff_of_keyMean {D g free : ℕ} (hfree : IsFreeKey 8 free) (hD : 0 < D)
    (ratio : g * 2 ^ 8 = 2 * D) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (hasRing : g * (Nat.factorial 8 : ℝ) =
      D * (ofSimpleGraph nonneg total H conflicts).keyMean 8 free →
      (ofSimpleGraph nonneg total H conflicts).HasRing) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 8 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A :=
  eq_two_div_iff_of_hasRing nonneg total H conflicts fun eq ↦ hasRing
    ((keyMean_ofSimpleGraph le_rfl hfree hD ratio nonneg total H conflicts).2 eq)

namespace ThreeLayers

/-- Some checked lane of the top layer has the indicated key and strictly
positive coefficient. -/
def Covers (C : ThreeLayers) (key : ℕ) : Prop :=
  ∃ s, ∃ hs : s < C.S7, ∃ i, (C.top s hs).PositiveAt i key

/-- Graph-independent evidence required in addition to the three layers.
The first field ensures that the distinguished row group belongs to the
nonnegative part of the last list. -/
structure EqualityTests (C : ThreeLayers) : Prop where
  row : ∃ r ∈ C.ordinary, r.isRow = true
  star : C.Covers 321120921047069974642880
  closedStar : C.Covers 321120957075866993606848
  doubleEdge : C.Covers 172366376625569917878304
  rectangle : C.Covers 172366376625707895808128
  triangle : C.Covers 342703611401927957422112
  square : C.Covers 515369747617316153073792

variable {C : ThreeLayers} (tests : C.EqualityTests)
include tests

/-- If the free key attains the bound of a certificate carrying the seven
tests, the conflicts form a ring when all weights are positive. -/
theorem EqualityTests.hasRing {V : Type*} [Fintype V] (G : ConflictGraph V (Fin 8))
    (loop : ∀ u v, G.row u = G.row v → G.c u v = 0) (pos : ∀ v, 0 < G.weight v)
    (eq : C.g * (Nat.factorial 8 : ℝ) = C.D * G.keyMean 8 C.free) : G.HasRing := by
  obtain ⟨r, mem, one⟩ := tests.row
  have tables := C.tables G loop
  have zero {key} (t : C.Covers key) : G.keyMean 8 key = 0 := by
    obtain ⟨s, hs, i, hi⟩ := t
    exact C.keyMean_eq_zero G loop eq hs hi
  exact hasRing_of_keyMean pos loop (Group.mass_eq_half one (tables.value_eq_zero eq mem) pos loop)
    (zero tests.star) (zero tests.closedStar) (zero tests.doubleEdge)
    (zero tests.rectangle) (zero tests.triangle) (zero tests.square)

open scoped Classical in
/-- Equality on eight rows of positive weights, given the checked data. -/
theorem EqualityTests.weighted_eq_iff {L : Fin 8 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 8 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing H A :=
  eq_two_div_iff_of_keyMean C.freeKey C.pos C.ratio (fun v ↦ (pos v).le) total H conflicts
    (tests.hasRing _ (loop_ofSimpleGraph _ _ _ _) pos)

open scoped Classical in
/-- Equality on eight rows allowing zero weights. Only the induced graph
on positive-weight labels is constrained by equality. -/
theorem EqualityTests.support_eq_iff {L : Fin 8 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (H : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 8 ↔
      ∃ A : ∀ i, Set (PositiveLabel w i),
        (∀ i, ∑ x with x ∈ A i, w (supportIncl w ⟨i, x⟩) = 1 / 2) ∧
        IsRing (H.comap (supportIncl w)) A :=
  eq_two_div_iff_on_support nonneg total H conflicts tests.weighted_eq_iff

/-- The counting specialization for every positive integer degree. -/
theorem EqualityTests.count_eq_iff {L : Fin 8 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (H : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ H.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ H.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 8 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing H A :=
  eq_two_mul_pow_iff_of_eq_two_div_iff hd size H degree fun w pos tot conf ↦
    tests.weighted_eq_iff w pos tot H conf

end ThreeLayers

end FewRows
