module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Abel

/-!
# The topological Hall theorem and Meshulam's theorem, with chains modulo 2

Let `G` be a graph on a finite set `V`. A chain of size `k` assigns a coefficient modulo `2` to
every independent set of size `k`. Its boundary assigns to `S` the sum of the coefficients of the
sets `S ∪ {v}` with `v ∉ S`. We say that a set `Z` of vertices *fills* size `k` if every chain of
size `k` on independent subsets of `Z` with boundary `0` is itself a boundary of such a chain of
size `k + 1`. In other words, the reduced homology of the independence complex of `G` on `Z`
vanishes in dimension `k - 1`, with coefficients modulo `2`.

* `Fills.of_edge` (after Meshulam): let `x y` be an edge in `Z`. If `Z` fills size `k + 1` in the
  graph without this edge, and `Z` without the neighbours of `x` and of `y` fills size `k`, then
  `Z` fills size `k + 1`.
* `exists_transversal_of_fills` (topological Hall theorem of Aharoni and Haxell, in homological
  form): let the vertices be divided into rows. If for every set `J` of `k + 1` rows the vertices
  in these rows fill size `k`, then there is an independent set with exactly one vertex in every
  row.

The proof of the first theorem changes a filling in the larger complex into one in the smaller
complex. For the second, one constructs chains `c J` with boundary `∑ i ∈ J, c (J \ {i})` and
shows that the number of transversals of `J` in `c J` is odd.
-/

@[expose] public section

namespace IndependenceComplex
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Z : Finset V} {k : ℕ}

/-- `z` is a chain on the independent subsets of `Z` of size `k`. -/
def ChainOn (G : SimpleGraph V) (Z : Finset V) (k : ℕ) (z : Finset V → ZMod 2) : Prop :=
  ∀ S, z S ≠ 0 → S ⊆ Z ∧ #S = k ∧ ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y

/-- The boundary of a chain. -/
def boundary (z : Finset V → ZMod 2) (S : Finset V) : ZMod 2 := ∑ v with v ∉ S, z (insert v S)

/-- Add the vertex `x` to all sets of a chain that do not contain it, and drop the others. -/
def cone (x : V) (z : Finset V → ZMod 2) (S : Finset V) : ZMod 2 :=
  if x ∈ S then z (S.erase x) else 0

/-- Every chain of size `k` on `Z` with boundary `0` is a boundary. -/
def Fills (G : SimpleGraph V) (Z : Finset V) (k : ℕ) : Prop :=
  ∀ z, ChainOn G Z k z → boundary z = 0 → ∃ b, ChainOn G Z (k + 1) b ∧ boundary b = z

theorem boundary_add (z z' : Finset V → ZMod 2) :
    boundary (z + z') = boundary z + boundary z' := by
  funext S
  simp [boundary, sum_add_distrib]

omit [Fintype V] in
theorem cone_zero (x : V) : cone x (0 : Finset V → ZMod 2) = 0 := by
  funext S
  simp [cone]

omit [Fintype V] [DecidableEq V] in
theorem add_self (z : Finset V → ZMod 2) : z + z = 0 := by
  funext S
  exact CharTwo.add_self_eq_zero (z S)

/-- The boundary of a cone. -/
theorem boundary_cone (x : V) (z : Finset V → ZMod 2) :
    boundary (cone x z) = z + cone x (boundary z) := by
  funext S
  by_cases hx : x ∈ S
  · have h1 : boundary (cone x z) S = ∑ v with v ∉ S, z (insert v (S.erase x)) := by
      refine sum_congr rfl fun v hv => ?_
      have hvx : x ≠ v := fun h => (mem_filter.1 hv).2 (h ▸ hx)
      rw [cone, ite_eq_left (mem_insert_of_mem hx), erase_insert_of_ne hvx.symm]
    have h2 : ({v | v ∉ S.erase x} : Finset V) = insert x ({v | v ∉ S} : Finset V) := by
      ext v
      by_cases h : v = x <;> simp [h]
    have h3 : boundary z (S.erase x) = z S + ∑ v with v ∉ S, z (insert v (S.erase x)) := by
      rw [boundary, h2, sum_insert (by simp [hx]), insert_erase hx]
    rw [h1, Pi.add_apply, cone, ite_eq_left hx, h3, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have h1 : boundary (cone x z) S = ∑ v with v ∉ S, if v = x then z S else 0 := by
      refine sum_congr rfl fun v hv => ?_
      by_cases h : v = x
      · subst h
        rw [cone, ite_eq_left (mem_insert_self _ _), erase_insert hx, ite_eq_left rfl]
      · rw [cone, ite_eq_right (by simp [hx, Ne.symm h]), ite_eq_right h]
    rw [h1, Pi.add_apply, cone, ite_eq_right hx, add_zero, sum_ite_eq']
    simp [hx]

omit [Fintype V] [DecidableEq V] in
theorem ChainOn.add {z z' : Finset V → ZMod 2} (h : ChainOn G Z k z) (h' : ChainOn G Z k z') :
    ChainOn G Z k (z + z') := fun S hS => by
  by_cases h0 : z S = 0
  · exact h' S fun h1 => hS (by simp [h0, h1])
  · exact h S h0

omit [Fintype V] in
/-- A cone with apex `x` over sets without neighbours of `x`. -/
theorem ChainOn.cone {Z' : Finset V} {d : Finset V → ZMod 2} (h : ChainOn G Z' k d) (hZ : Z' ⊆ Z)
    {x : V} (hx : x ∈ Z) (free : ∀ v ∈ Z', ¬G.Adj x v) : ChainOn G Z (k + 1) (cone x d) := by
  intro S hS
  by_cases hxS : x ∈ S
  · rw [IndependenceComplex.cone, ite_eq_left hxS] at hS
    obtain ⟨sub, card, indep⟩ := h _ hS
    refine ⟨fun v hv => ?_, by rw [← card_erase_add_one hxS, card], fun u hu v hv => ?_⟩
    · by_cases hvx : v = x
      · exact hvx ▸ hx
      · exact hZ (sub (mem_erase.2 ⟨hvx, hv⟩))
    · by_cases hux : u = x <;> by_cases hvx : v = x
      · rw [hux, hvx]
        exact G.loopless.irrefl x
      · exact hux ▸ free v (sub (mem_erase.2 ⟨hvx, hv⟩))
      · exact fun h => free u (sub (mem_erase.2 ⟨hux, hu⟩)) (hvx ▸ h.symm)
      · exact indep u (mem_erase.2 ⟨hux, hu⟩) v (mem_erase.2 ⟨hvx, hv⟩)
  · exact absurd (by rw [IndependenceComplex.cone, ite_eq_right hxS]) hS

/-- If some vertex of `Z` has no neighbour in `Z`, then `Z` fills every size. -/
theorem Fills.of_isolated {x : V} (hx : x ∈ Z) (free : ∀ v ∈ Z, ¬G.Adj x v) (k : ℕ) :
    Fills G Z k := fun z hz h0 =>
  ⟨cone x z, hz.cone Subset.rfl hx free, by rw [boundary_cone, h0, cone_zero, add_zero]⟩

/-- A set that is not empty fills size `0`. -/
theorem Fills.zero (hZ : Z.Nonempty) : Fills G Z 0 := by
  obtain ⟨x, hx⟩ := hZ
  intro z hz h0
  refine ⟨cone x z, ?_, by rw [boundary_cone, h0, cone_zero, add_zero]⟩
  have empty : ChainOn G ∅ 0 z := fun S hS => by
    obtain ⟨-, card, indep⟩ := hz S hS
    exact ⟨(card_eq_zero.1 card).le, card, indep⟩
  exact empty.cone (empty_subset Z) hx (by simp)

open scoped Classical in
/-- **Meshulam's theorem**, in homological form. Let `x y` be an edge in `Z`. If `Z` fills size
`k + 1` in the graph without this edge, and the vertices of `Z` that are neighbours neither of `x`
nor of `y` fill size `k`, then `Z` fills size `k + 1`. -/
theorem Fills.of_edge {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) (hxy : G.Adj x y)
    (h₁ : Fills (G.deleteEdges {s(x, y)}) Z (k + 1))
    (h₂ : Fills G {v ∈ Z | ¬G.Adj x v ∧ ¬G.Adj y v} k) : Fills G Z (k + 1) := by
  intro z hz h0
  have adj : ∀ u v, (G.deleteEdges {s(x, y)}).Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    simp [SimpleGraph.deleteEdges_adj]
  obtain ⟨b, hb, hbz⟩ := h₁ z (fun S hS => ⟨(hz S hS).1, (hz S hS).2.1, fun u hu v hv h =>
    (hz S hS).2.2 u hu v hv ((adj u v).1 h).1⟩) h0
  -- the part of `b` with both `x` and `y`
  let b₁ : Finset V → ZMod 2 := fun S =>
    if x ∉ S ∧ y ∉ S then b (insert x (insert y S)) else 0
  have hne : x ≠ y := hxy.ne
  have chain₁ : ChainOn G {v ∈ Z | ¬G.Adj x v ∧ ¬G.Adj y v} k b₁ := by
    intro S hS
    by_cases h : x ∉ S ∧ y ∉ S
    · simp only [b₁, ite_eq_left h] at hS
      obtain ⟨sub, card, indep⟩ := hb _ hS
      have hxS : x ∉ insert y S := by simp [hne, h.1]
      rw [card_insert_of_notMem hxS, card_insert_of_notMem h.2] at card
      have mem : ∀ {v}, v ∈ S → v ∈ insert x (insert y S) := fun hv =>
        mem_insert_of_mem (mem_insert_of_mem hv)
      have other : ∀ u v, v ∈ S → s(u, v) ≠ s(x, y) := by
        intro u v hv e
        obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := Sym2.eq_iff.1 e
        exacts [h.2 hv, h.1 hv]
      refine ⟨fun v hv => mem_filter.2 ⟨sub (mem hv), fun e => ?_, fun e => ?_⟩, by omega,
        fun u hu v hv e => indep u (mem hu) v (mem hv) ((adj u v).2 ⟨e, other u v hv⟩)⟩
      · exact indep x (mem_insert_self _ _) v (mem hv) ((adj x v).2 ⟨e, other x v hv⟩)
      · exact indep y (mem_insert_of_mem (mem_insert_self _ _)) v (mem hv)
          ((adj y v).2 ⟨e, other y v hv⟩)
    · exact absurd (by simp only [b₁, ite_eq_right h]) hS
  have closed₁ : boundary b₁ = 0 := by
    funext S
    by_cases h : x ∉ S ∧ y ∉ S
    · have hxS : x ∉ insert y S := by simp [hne, h.1]
      have h1 : boundary b (insert x (insert y S)) = 0 := by
        rw [hbz]
        by_contra h
        exact (hz _ h).2.2 x (mem_insert_self _ _) y (mem_insert_of_mem (mem_insert_self _ _)) hxy
      rw [Pi.zero_apply, ← h1, boundary, boundary]
      symm
      refine sum_subset_zero_on_sdiff (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_
      · have := (mem_filter.1 hv).2
        exact mem_filter.2 ⟨mem_univ v, fun h => this (mem_insert_of_mem (mem_insert_of_mem h))⟩
      · obtain ⟨hv, hv'⟩ := mem_sdiff.1 hv
        have : v = x ∨ v = y := by
          by_contra! e
          refine hv' (mem_filter.2 ⟨mem_univ v, ?_⟩)
          simp [e.1, e.2, (mem_filter.1 hv).2]
        obtain rfl | rfl := this <;> simp [b₁]
      · have := (mem_filter.1 hv).2
        simp only [mem_insert, not_or] at this
        have h' : x ∉ insert v S ∧ y ∉ insert v S := by
          simp [Ne.symm this.1, Ne.symm this.2.1, h.1, h.2]
        simp only [b₁, ite_eq_left h']
        rw [Finset.insert_comm v x, Finset.insert_comm v y]
    · refine sum_eq_zero fun v _ => ite_eq_right fun h' => h ?_
      exact ⟨fun e => h'.1 (mem_insert_of_mem e), fun e => h'.2 (mem_insert_of_mem e)⟩
  obtain ⟨d, hd, hdb⟩ := h₂ b₁ chain₁ closed₁
  have sub : ({v ∈ Z | ¬G.Adj x v ∧ ¬G.Adj y v} : Finset V) ⊆ Z := filter_subset _ _
  refine ⟨(b + cone x (cone y b₁)) + (cone x d + cone y d), ?_, ?_⟩
  · refine ChainOn.add (fun S hS => ?_) (ChainOn.add
      (hd.cone sub hx fun v hv => (mem_filter.1 hv).2.1)
      (hd.cone sub hy fun v hv => (mem_filter.1 hv).2.2))
    by_cases h : x ∈ S ∧ y ∈ S
    · refine absurd ?_ hS
      have hyS : y ∈ S.erase x := mem_erase.2 ⟨hne.symm, h.2⟩
      have hxS : x ∉ (S.erase x).erase y ∧ y ∉ (S.erase x).erase y := by simp
      rw [Pi.add_apply, cone, ite_eq_left h.1, cone, ite_eq_left hyS]
      simp only [b₁, ite_eq_left hxS]
      rw [insert_erase hyS, insert_erase h.1]
      exact CharTwo.add_self_eq_zero _
    · have h0 : cone x (cone y b₁) S = 0 := by
        by_cases hxS : x ∈ S
        · rw [cone, ite_eq_left hxS, cone, ite_eq_right fun e => h ⟨hxS, mem_of_mem_erase e⟩]
        · rw [cone, ite_eq_right hxS]
      rw [Pi.add_apply, h0, add_zero] at hS
      obtain ⟨hSZ, card, indep⟩ := hb S hS
      refine ⟨hSZ, card, fun u hu v hv e => indep u hu v hv ((adj u v).2 ⟨e, fun e' => h ?_⟩)⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e'
      exacts [⟨hu, hv⟩, ⟨hv, hu⟩]
  · simp only [boundary_add, boundary_cone, hdb, closed₁, cone_zero, add_zero, hbz]
    calc z + (cone y b₁ + cone x b₁) + (d + cone x b₁ + (d + cone y b₁))
        = z + (cone y b₁ + cone y b₁) + (cone x b₁ + cone x b₁) + (d + d) := by abel
      _ = z := by simp only [add_self, add_zero]

section Hall

variable {ι : Type*} [DecidableEq ι] {row : V → ι}

/-- Chains `c J` with boundary `∑ i ∈ J, c (J \ {i})`, for all sets `J` of at most `n` rows. -/
theorem exists_chains (n : ℕ)
    (fills : ∀ (J : Finset ι) (k : ℕ), #J = k + 1 → Fills G {v ∈ Z | row v ∈ J} k) :
    ∃ c : Finset ι → Finset V → ZMod 2, (c ∅ = fun S => if S = ∅ then 1 else 0) ∧
      ∀ J, #J ≤ n → ChainOn G {v ∈ Z | row v ∈ J} #J (c J) ∧
        (J.Nonempty → boundary (c J) = ∑ i ∈ J, c (J.erase i)) := by
  induction n with
  | zero =>
    refine ⟨fun _ S => if S = ∅ then 1 else 0, rfl, fun J hJ => ?_⟩
    obtain rfl : J = ∅ := card_eq_zero.1 (Nat.le_zero.1 hJ)
    refine ⟨fun S hS => ?_, fun h => absurd h not_nonempty_empty⟩
    obtain rfl : S = ∅ := by
      by_contra h
      exact hS (ite_eq_right h)
    simp
  | succ n ih =>
    obtain ⟨c, c0, hc⟩ := ih
    have next : ∀ J : Finset ι, #J = n + 1 → ∃ b, ChainOn G {v ∈ Z | row v ∈ J} (n + 1) b ∧
        boundary b = ∑ i ∈ J, c (J.erase i) := by
      intro J hJ
      have card : ∀ i ∈ J, #(J.erase i) = n := fun i hi => by rw [card_erase_of_mem hi, hJ]; rfl
      refine fills J n hJ _ (fun S hS => ?_) ?_
      · rw [Finset.sum_apply] at hS
        obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero hS
        obtain ⟨sub, h1, h2⟩ := (hc _ (card i hi).le).1 S h
        refine ⟨sub.trans fun v hv => ?_, h1.trans (card i hi), h2⟩
        obtain ⟨hv, hvJ⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨hv, mem_of_mem_erase hvJ⟩
      · -- every pair of rows occurs twice
        have b_sum : boundary (∑ i ∈ J, c (J.erase i)) = ∑ i ∈ J, boundary (c (J.erase i)) := by
          funext S
          simp only [boundary, Finset.sum_apply]
          exact sum_comm
        rw [b_sum]
        obtain rfl | hn := Nat.eq_zero_or_pos n
        · refine sum_eq_zero fun i hi => ?_
          rw [card_eq_zero.1 (card i hi), c0]
          funext S
          exact sum_eq_zero fun v _ => ite_eq_right (insert_nonempty v S).ne_empty
        · rw [sum_congr rfl fun i hi =>
            (hc _ (card i hi).le).2 (card_pos.1 (by rw [card i hi]; exact hn)),
            sum_sigma' J (fun i => J.erase i) fun i j => c ((J.erase i).erase j)]
          refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨i, j⟩ -
            dsimp only
            rw [erase_right_comm]
            exact add_self _
          · rintro ⟨i, j⟩ h - e
            simp only [mem_sigma, mem_erase] at h
            exact h.2.1 (congrArg Sigma.fst e)
          · rintro ⟨i, j⟩ h
            simp only [mem_sigma, mem_erase] at h ⊢
            exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩
          · rintro ⟨i, j⟩ -
            rfl
    choose! b hb using next
    refine ⟨fun J => if #J = n + 1 then b J else c J, by simp [c0], fun J hJ => ?_⟩
    by_cases h : #J = n + 1
    · have : ∀ i ∈ J, (if #(J.erase i) = n + 1 then b (J.erase i) else c (J.erase i)) =
          c (J.erase i) := fun i hi => by
        rw [card_erase_of_mem hi, h]
        simp
      simp only [ite_eq_left h]
      exact ⟨h.symm ▸ (hb J h).1, fun _ => (hb J h).2.trans (sum_congr rfl this).symm⟩
    · have hJ : #J ≤ n := by omega
      have : ∀ i ∈ J, (if #(J.erase i) = n + 1 then b (J.erase i) else c (J.erase i)) =
          c (J.erase i) := fun i _ =>
        ite_eq_right fun h' => by have := card_erase_le (s := J) (a := i); omega
      simp only [ite_eq_right h]
      exact ⟨(hc J hJ).1, fun h => ((hc J hJ).2 h).trans (sum_congr rfl this).symm⟩

omit [Fintype V] in
/-- Let `S` have the rows `K` and one more vertex than `K`. Then exactly two vertices of `S` can be
removed without losing a row. -/
theorem card_removable {S : Finset V} {K : Finset ι} (hS : S.image row = K) (card : #S = #K + 1) :
    #{v ∈ S | (S.erase v).image row = K} = 2 := by
  obtain ⟨u, hu, u', hu', hne, hrow⟩ : ∃ u ∈ S, ∃ u' ∈ S, u ≠ u' ∧ row u = row u' := by
    by_contra! h
    have := card_image_of_injOn (s := S) (f := row) fun x hx y hy e =>
      by_contra fun hne => h x hx y hy hne e
    rw [hS] at this
    omega
  have still : ∀ {a a' : V}, a ∈ S → a' ∈ S → a ≠ a' → row a = row a' →
      (S.erase a).image row = K := by
    intro a a' ha ha' hne hrow
    refine (hS ▸ image_subset_image (erase_subset a S)).antisymm fun i hi => ?_
    rw [← hS] at hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    by_cases h : x = a
    · exact mem_image.2 ⟨a', mem_erase.2 ⟨hne.symm, ha'⟩, by rw [h, hrow]⟩
    · exact mem_image_of_mem row (mem_erase.2 ⟨h, hx⟩)
  have inj : Set.InjOn row (S.erase u : Finset V) := by
    refine card_image_iff.1 ?_
    rw [still hu hu' hne hrow, card_erase_of_mem hu, card]
    rfl
  rw [show ({v ∈ S | (S.erase v).image row = K} : Finset V) = {u, u'} from ?_, card_pair hne]
  ext v
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hv, hvK⟩
    by_contra! h
    have : row v ∈ (S.erase v).image row := by
      rw [hvK, ← hS]
      exact mem_image_of_mem row hv
    obtain ⟨x, hx, hxv⟩ := mem_image.1 this
    obtain ⟨hxv', hx⟩ := mem_erase.1 hx
    have hvu : v ∈ (S.erase u : Finset V) := mem_erase.2 ⟨h.1, hv⟩
    by_cases hxu : x = u
    · exact h.2 (inj hvu (mem_erase.2 ⟨hne.symm, hu'⟩) (by rw [← hxv, hxu, hrow]))
    · exact hxv' (inj (mem_erase.2 ⟨hxu, hx⟩) hvu hxv)
  · rintro (rfl | rfl)
    exacts [⟨hu, still hu hu' hne hrow⟩, ⟨hu', still hu' hu hne.symm hrow.symm⟩]

/-- The number of transversals of `J` in the chain `c J` is odd. -/
theorem sum_transversals {n : ℕ} {c : Finset ι → Finset V → ZMod 2}
    (c0 : c ∅ = fun S => if S = ∅ then 1 else 0)
    (hc : ∀ J, #J ≤ n → ChainOn G {v ∈ Z | row v ∈ J} #J (c J) ∧
      (J.Nonempty → boundary (c J) = ∑ i ∈ J, c (J.erase i))) (J : Finset ι) (hJ : #J ≤ n) :
    ∑ S with S.image row = J, c J S = 1 := by
  induction J using Finset.induction_on with
  | empty =>
    have : ({S | S.image row = ∅} : Finset (Finset V)) = {∅} := by
      ext S
      simp [image_eq_empty]
    rw [this, sum_singleton, c0]
    simp
  | insert i K hi ih =>
    have hK : #K ≤ n := (card_le_card (subset_insert i K)).trans hJ
    rw [← ih hK]
    obtain ⟨chain, bd⟩ := hc _ hJ
    have bd := bd (insert_nonempty i K)
    have card : #(insert i K) = #K + 1 := card_insert_of_notMem hi
    -- the boundary, on the transversals of `K`
    have left : ∑ S with S.image row = K, boundary (c (insert i K)) S =
        ∑ S with S.image row = K, c K S := by
      refine sum_congr rfl fun S hS => ?_
      rw [bd, Finset.sum_apply, sum_eq_single i, erase_insert hi]
      · intro j hj hji
        by_contra h
        have hjK : j ∈ K := (mem_insert.1 hj).resolve_left hji
        obtain ⟨sub, -, -⟩ := (hc _ ((card_erase_le).trans hJ)).1 S h
        rw [← (mem_filter.1 hS).2] at hjK
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hjK
        exact (mem_erase.1 (mem_filter.1 (sub hv)).2).1 rfl
      · exact fun h => absurd (mem_insert_self i K) h
    -- the same sum, sorted by the larger set
    have right : ∑ S with S.image row = K, boundary (c (insert i K)) S =
        ∑ S, c (insert i K) S * (#{v ∈ S | (S.erase v).image row = K} : ZMod 2) := by
      simp only [boundary]
      rw [sum_sigma']
      have : ∀ S : Finset V, c (insert i K) S * (#{v ∈ S | (S.erase v).image row = K} : ZMod 2) =
          ∑ v ∈ S with (S.erase v).image row = K, c (insert i K) S := fun S => by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      simp only [this]
      rw [sum_sigma']
      refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S, v⟩ h
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
        exact ⟨mem_insert_self v S, by rw [erase_insert h.2, h.1]⟩
      · rintro ⟨S, v⟩ h
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at h ⊢
        exact ⟨h.2, notMem_erase v S⟩
      · rintro ⟨S, v⟩ h
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
        simp only [erase_insert h.2]
      · rintro ⟨S, v⟩ h
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at h
        simp only [insert_erase h.1]
      · rintro ⟨S, v⟩ -
        rfl
    rw [← left, right, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases h0 : c (insert i K) S = 0
    · simp [h0]
    obtain ⟨sub, hcard, -⟩ := chain S h0
    have himage : S.image row ⊆ insert i K := by
      intro j hj
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
      exact (mem_filter.1 (sub hv)).2
    by_cases h : S.image row = insert i K
    · -- a transversal of all rows: only the vertex in row `i` can be removed
      have inj : Set.InjOn row (S : Set V) := card_image_iff.1 (by rw [h, hcard])
      obtain ⟨u, hu, hui⟩ := mem_image.1 (h ▸ mem_insert_self i K)
      have : ({v ∈ S | (S.erase v).image row = K} : Finset V) = {u} := by
        ext v
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hv, hvK⟩
          by_contra hne
          refine hi (hvK ▸ mem_image.2 ⟨u, mem_erase.2 ⟨Ne.symm hne, hu⟩, hui⟩)
        · rintro rfl
          refine ⟨hu, Subset.antisymm (fun j hj => ?_) fun j hj => ?_⟩
          · obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
            obtain ⟨hxu, hx⟩ := mem_erase.1 hx
            refine (mem_insert.1 (himage (mem_image_of_mem row hx))).resolve_left fun e => ?_
            exact hxu (inj hx hu (e.trans hui.symm))
          · obtain ⟨x, hx, rfl⟩ := mem_image.1 (h ▸ mem_insert_of_mem hj)
            exact mem_image_of_mem row (mem_erase.2 ⟨fun e => hi (hui ▸ e ▸ hj), hx⟩)
      rw [ite_eq_left h, this]
      simp
    · rw [ite_eq_right h]
      by_cases hK' : S.image row = K
      · rw [card_removable hK' (hcard.trans card), show ((2 : ℕ) : ZMod 2) = 0 from rfl,
          mul_zero]
      · have : ({v ∈ S | (S.erase v).image row = K} : Finset V) = ∅ := by
          refine filter_eq_empty_iff.2 fun v hv hvK => ?_
          have hsub : K ⊆ S.image row := hvK ▸ image_subset_image (erase_subset v S)
          by_cases hiS : i ∈ S.image row
          · exact h (himage.antisymm (insert_subset hiS hsub))
          · refine hK' (Subset.antisymm (fun j hj => ?_) hsub)
            exact (mem_insert.1 (himage hj)).resolve_left fun e => hiS (e ▸ hj)
        rw [this]
        simp

/-- **Topological Hall theorem**, in homological form. Let the vertices be divided into rows by the
function `row`, and let `Z` be a set of vertices. If for every set `J` of `k + 1` rows the vertices
of `Z` in these rows fill size `k`, then `Z` contains an independent set with exactly one vertex in
every row. -/
theorem exists_transversal_of_fills [Fintype ι]
    (fills : ∀ (J : Finset ι) (k : ℕ), #J = k + 1 → Fills G {v ∈ Z | row v ∈ J} k) :
    ∃ S ⊆ Z, (∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) ∧ ∀ i, ∃! v, v ∈ S ∧ row v = i := by
  obtain ⟨c, c0, hc⟩ := exists_chains (Fintype.card ι) fills
  have odd := sum_transversals c0 hc univ card_univ.le
  obtain ⟨S, hS, h0⟩ := exists_ne_zero_of_sum_ne_zero (odd.trans_ne one_ne_zero)
  obtain ⟨sub, card, indep⟩ := (hc univ card_univ.le).1 S h0
  have hS : S.image row = univ := (mem_filter.1 hS).2
  have inj : Set.InjOn row (S : Set V) := card_image_iff.1 (by rw [hS, card])
  refine ⟨S, sub.trans (filter_subset _ _), indep, fun i => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 (hS ▸ mem_univ i)
  exact ⟨v, ⟨hv, rfl⟩, fun u hu => inj hu.1 hv hu.2⟩

end Hall

end IndependenceComplex
