module

public import EqualRows.Capacity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent sets of a claw-free graph

For the weighted numbers `i k` of independent sets of size `k` in a claw-free graph we prove
`(k + 2) * i (k + 2) * i k ≤ (k + 1) * i (k + 1) ^ 2`, so `k! * i k` is log-concave.

Let `A` and `B` be independent. In the graph on the symmetric difference `A ∆ B` a vertex has at
most two neighbours, since it has no neighbour in its own set and the graph is claw-free. A
connected component, called a piece, has at least `#C - 1` edges, so `#(A ∩ C)` and `#(B ∩ C)`
differ by at most one. If we exchange `A` and `B` inside one piece, both stay independent.

Let `#A = k + 2` and `#B = k`. If `h` pieces have more elements of `B` than of `A`, then `h + 2`
pieces have more elements of `A`. Exchange one of them. This gives two sets of size `k + 1`, with
`h + 1` pieces of each kind, and each of the `h + 1 ≤ k + 1` pieces with more elements of `B` leads
back. So a pair of the first kind is reached `h + 2` times, and one of the second kind `h + 1`
times.
-/

public section

namespace ClawFree

open EqualRows Finset
open scoped symmDiff

variable {V : Type*}

/-- No vertex has three neighbours without edges between them. -/
@[expose] def IsClawFree (G : SimpleGraph V) : Prop :=
  ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

variable {G : SimpleGraph V} {A B C C' D : Finset V} {u v : V}

/-- The edges inside `D`. -/
private def link (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := x ∈ D ∧ y ∈ D ∧ G.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2.2⟩

open scoped Classical in
/-- The connected component of `u` inside `D`. -/
private noncomputable def piece (G : SimpleGraph V) (D : Finset V) (u : V) : Finset V :=
  {v ∈ D | (link G D).Reachable u v}

open scoped Classical in
private noncomputable def pieces (G : SimpleGraph V) (D : Finset V) : Finset (Finset V) :=
  D.image (piece G D)

private theorem mem_piece : v ∈ piece G D u ↔ v ∈ D ∧ (link G D).Reachable u v := by
  classical
  simp [piece]

private theorem eq_piece (hC : C ∈ pieces G D) (hv : v ∈ C) : C = piece G D v := by
  classical
  obtain ⟨u, -, rfl⟩ := mem_image.mp hC
  have h := (mem_piece.mp hv).2
  ext w
  rw [mem_piece, mem_piece]
  exact and_congr_right fun _ ↦ ⟨h.symm.trans, h.trans⟩

private theorem subset_of_mem_pieces (hC : C ∈ pieces G D) : C ⊆ D := by
  classical
  obtain ⟨u, -, rfl⟩ := mem_image.mp hC
  exact fun _ hv ↦ (mem_piece.mp hv).1

private theorem mem_of_adj (hC : C ∈ pieces G D) (hv : v ∈ C) (hu : u ∈ D) (h : G.Adj v u) :
    u ∈ C := by
  rw [eq_piece hC hv, mem_piece]
  exact ⟨hu, SimpleGraph.Adj.reachable ⟨subset_of_mem_pieces hC hv, hu, h⟩⟩

open scoped Classical in
private theorem sum_card_inter (A D : Finset V) :
    ∑ C ∈ pieces G D, #(A ∩ C) = #(A ∩ D) := by
  rw [card_eq_sum_card_fiberwise (f := piece G D) (t := pieces G D) fun v hv ↦
    mem_image_of_mem _ (mem_inter.mp hv).2]
  refine sum_congr rfl fun C hC ↦ congrArg card ?_
  ext v
  simp only [mem_inter, mem_filter]
  refine ⟨fun ⟨hA, hv⟩ ↦ ⟨⟨hA, subset_of_mem_pieces hC hv⟩, (eq_piece hC hv).symm⟩,
    fun ⟨⟨hA, hD⟩, h⟩ ↦ ⟨hA, ?_⟩⟩
  rw [← h, mem_piece]
  exact ⟨hD, .rfl⟩

/-- In a connected graph with two sides, in which the vertices of the side `t` have degree at most
two, the side `s` has at most one vertex more than `t`. -/
private theorem card_le_card_add_one {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (hK : K.Connected) {s t : Finset W} (h : K.IsBipartiteWith s t)
    (hst : ∀ x, x ∈ s ∨ x ∈ t) (hdeg : ∀ x ∈ t, K.degree x ≤ 2) : #s ≤ #t + 1 := by
  classical
  have h1 := hK.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' h, ← card_univ,
    ← eq_univ_iff_forall.mpr fun x ↦ mem_union.mpr (hst x),
    card_union_of_disjoint (disjoint_coe.mp h.disjoint)] at h1
  have h2 := sum_le_card_nsmul t _ 2 hdeg
  rw [smul_eq_mul] at h2
  lia

open scoped Classical in
private theorem card_inter_le (hG : IsClawFree G) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (hC : C ∈ pieces G (A ∆ B)) : #(A ∩ C) ≤ #(B ∩ C) + 1 := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hC
  let K := (link G (A ∆ B)).connectedComponentMk u
  have hmem : ∀ x : V, x ∈ K.supp ↔ x ∈ piece G (A ∆ B) u := by
    intro x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, mem_piece]
    refine ⟨fun h ↦ ⟨?_, h.symm⟩, fun h ↦ h.2.symm⟩
    obtain ⟨p⟩ := h
    cases p with
    | nil => exact hu
    | cons h _ => exact h.1
  have : Fintype K.supp := Fintype.ofFinset _ fun x ↦ (hmem x).symm
  have hcard : ∀ S : Finset V, #{x : K.supp | x.1 ∈ S} = #(S ∩ piece G (A ∆ B) u) := by
    intro S
    refine card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_inter.mpr ⟨(mem_filter_univ x).mp hx,
      (hmem x).mp x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
    exact ⟨⟨x, (hmem x).mpr (mem_inter.mp hx).2⟩, (mem_filter_univ _).mpr (mem_inter.mp hx).1, rfl⟩
  have hside : ∀ x : K.supp, x.1 ∈ A ∧ x.1 ∉ B ∨ x.1 ∈ B ∧ x.1 ∉ A := fun x ↦
    mem_symmDiff.mp (mem_piece.mp ((hmem x).mp x.2)).1
  have hadj : ∀ {x y : K.supp}, K.toSimpleGraph.Adj x y → G.Adj x.1 y.1 := fun h ↦ h.2.2
  have hAB : ∀ {x y : K.supp}, K.toSimpleGraph.Adj x y → x.1 ∈ A → y.1 ∈ B := fun {x y} h hx ↦
    (hside y).elim (fun hy ↦ (hA hx hy.1 (hadj h).ne (hadj h)).elim) And.left
  have hBA : ∀ {x y : K.supp}, K.toSimpleGraph.Adj x y → x.1 ∈ B → y.1 ∈ A := fun {x y} h hx ↦
    (hside y).elim And.left fun hy ↦ (hB hx hy.1 (hadj h).ne (hadj h)).elim
  rw [← hcard, ← hcard]
  refine card_le_card_add_one K.connected_toSimpleGraph ⟨?_, fun x y h ↦ ?_⟩ (fun x ↦ ?_)
    fun x hx ↦ ?_
  · rw [disjoint_coe, disjoint_left]
    intro x h1 h2
    rw [mem_filter_univ] at h1 h2
    exact (hside x).elim (fun h ↦ h.2 h2) fun h ↦ h.2 h1
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact (hside x).imp (fun hx ↦ ⟨hx.1, hAB h hx.1⟩) fun hx ↦ ⟨hx.1, hBA h hx.1⟩
  · rw [mem_filter_univ, mem_filter_univ]
    exact (hside x).imp And.left And.left
  · by_contra! h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, two_lt_card] at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h
    rw [SimpleGraph.mem_neighborFinset] at ha hb hc
    have hx := (mem_filter_univ x).mp hx
    have hab := Subtype.coe_injective.ne hab
    have hac := Subtype.coe_injective.ne hac
    have hbc := Subtype.coe_injective.ne hbc
    rcases hG x a b c (hadj ha) (hadj hb) (hadj hc) hab hac hbc with h | h | h
    · exact hA (hBA ha hx) (hBA hb hx) hab h
    · exact hA (hBA ha hx) (hBA hc hx) hac h
    · exact hA (hBA hb hx) (hBA hc hx) hbc h

open scoped Classical in
/-- The pieces with more elements of `A` than of `B`. -/
private noncomputable def plus (G : SimpleGraph V) (A B : Finset V) : Finset (Finset V) :=
  {C ∈ pieces G (A ∆ B) | #(A ∩ C) = #(B ∩ C) + 1}

open scoped Classical in
private theorem mem_plus :
    C ∈ plus G A B ↔ C ∈ pieces G (A ∆ B) ∧ #(A ∩ C) = #(B ∩ C) + 1 := mem_filter

open scoped Classical in
private theorem card_plus_add (hG : IsClawFree G) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    #(plus G A B) + #B = #(plus G B A) + #A := by
  have h : ∑ C ∈ pieces G (A ∆ B), (#(A ∩ C) + if #(B ∩ C) = #(A ∩ C) + 1 then 1 else 0) =
      ∑ C ∈ pieces G (A ∆ B), (#(B ∩ C) + if #(A ∩ C) = #(B ∩ C) + 1 then 1 else 0) := by
    refine sum_congr rfl fun C hC ↦ ?_
    have h1 := card_inter_le hG hA hB hC
    have h2 := card_inter_le hG hB hA (symmDiff_comm A B ▸ hC)
    split_ifs <;> lia
  rw [sum_add_distrib, sum_add_distrib, sum_card_inter, sum_card_inter, ← card_filter,
    ← card_filter] at h
  have h1 : A ∩ A ∆ B = A \ B := by ext; simp [mem_symmDiff]; tauto
  have h2 : B ∩ A ∆ B = B \ A := by ext; simp [mem_symmDiff]; tauto
  rw [h1, h2] at h
  have h3 := card_sdiff_add_card A B
  have h4 := card_sdiff_add_card B A
  rw [union_comm] at h4
  have h5 : plus G B A = {C ∈ pieces G (A ∆ B) | #(B ∩ C) = #(A ∩ C) + 1} := by
    rw [plus, symmDiff_comm]
  rw [h5, plus]
  lia

open scoped Classical in
private theorem card_plus_le : #(plus G A B) ≤ #A :=
  calc #(plus G A B) = ∑ _C ∈ plus G A B, 1 := card_eq_sum_ones _
    _ ≤ ∑ C ∈ plus G A B, #(A ∩ C) := sum_le_sum fun C hC ↦ by
      rw [(mem_plus.mp hC).2]
      exact Nat.le_add_left _ _
    _ ≤ ∑ C ∈ pieces G (A ∆ B), #(A ∩ C) := sum_le_sum_of_subset (filter_subset _ _)
    _ = #(A ∩ A ∆ B) := sum_card_inter _ _
    _ ≤ #A := card_le_card inter_subset_left

open scoped Classical in
private theorem symmDiff_inter_self (hC : C ∈ pieces G (A ∆ B)) : A ∆ C ∩ C = B ∩ C := by
  ext v
  have h : v ∈ C → v ∈ A ∆ B := fun h ↦ subset_of_mem_pieces hC h
  simp only [mem_inter, mem_symmDiff] at h ⊢
  tauto

open scoped Classical in
private theorem symmDiff_inter_of_ne (hC : C ∈ pieces G (A ∆ B)) (hC' : C' ∈ pieces G (A ∆ B))
    (h : C' ≠ C) : A ∆ C ∩ C' = A ∩ C' := by
  ext v
  have h : v ∈ C' → v ∉ C := fun h1 h2 ↦ h ((eq_piece hC' h1).trans (eq_piece hC h2).symm)
  simp only [mem_inter, mem_symmDiff]
  tauto

open scoped Classical in
private theorem symmDiff_symmDiff_symmDiff : (A ∆ C) ∆ (B ∆ C) = A ∆ B := by
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self]
  exact symmDiff_bot _

open scoped Classical in
private theorem isIndepSet_symmDiff (hC : C ∈ pieces G (A ∆ B)) (hA : G.IsIndepSet A)
    (hB : G.IsIndepSet B) : G.IsIndepSet (A ∆ C : Finset V) := by
  have key : ∀ {x y}, x ∈ A → x ∉ C → y ∈ C → y ∉ A → ¬ G.Adj x y := by
    intro x y hx hxC hy hyA h
    have hyB : y ∈ B := (mem_symmDiff.mp (subset_of_mem_pieces hC hy)).elim
      (fun h ↦ (hyA h.1).elim) And.left
    by_cases hxB : x ∈ B
    · exact hB hxB hyB h.ne h
    · exact hxC (mem_of_adj hC hy (mem_symmDiff.mpr (.inl ⟨hx, hxB⟩)) h.symm)
  intro x hx y hy hxy
  rcases mem_symmDiff.mp hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
    rcases mem_symmDiff.mp hy with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
  · exact hA hx hy hxy
  · exact key hx hx' hy hy'
  · exact fun h ↦ key hy hy' hx hx' h.symm
  · have hB' : ∀ {z}, z ∈ C → z ∉ A → z ∈ B := fun h h' ↦
      (mem_symmDiff.mp (subset_of_mem_pieces hC h)).elim (fun h ↦ (h' h.1).elim) And.left
    exact hB (hB' hx hx') (hB' hy hy') hxy

open scoped Classical in
private theorem prod_symmDiff_mul (hC : C ∈ pieces G (A ∆ B)) (ν : V → ℝ) :
    (∏ v ∈ A ∆ C, ν v) * ∏ v ∈ B ∆ C, ν v = (∏ v ∈ A, ν v) * ∏ v ∈ B, ν v := by
  have hC' : C ∈ pieces G (B ∆ A) := symmDiff_comm A B ▸ hC
  have h : ∀ S : Finset V, S ∆ C \ C = S \ C := fun S ↦ by
    ext v
    simp only [mem_sdiff, mem_symmDiff]
    tauto
  rw [← prod_inter_mul_prod_sdiff (A ∆ C) C, ← prod_inter_mul_prod_sdiff (B ∆ C) C,
    ← prod_inter_mul_prod_sdiff A C, ← prod_inter_mul_prod_sdiff B C, symmDiff_inter_self hC,
    symmDiff_inter_self hC', h, h]
  ring

open scoped Classical in
private theorem card_symmDiff_add (hC : C ∈ pieces G (A ∆ B)) :
    #(A ∆ C) + #(A ∩ C) = #A + #(B ∩ C) := by
  have h : A ∆ C \ C = A \ C := by
    ext v
    simp only [mem_sdiff, mem_symmDiff]
    tauto
  have h1 := card_inter_add_card_sdiff (A ∆ C) C
  have h2 := card_inter_add_card_sdiff A C
  rw [symmDiff_inter_self hC, h] at h1
  lia

open scoped Classical in
/-- After the exchange of a piece with more elements of `A`, one such piece less is left. -/
private theorem plus_symmDiff (hC : C ∈ plus G A B) :
    plus G (A ∆ C) (B ∆ C) = (plus G A B).erase C := by
  obtain ⟨hC, hcard⟩ := mem_plus.mp hC
  have hC₂ : C ∈ pieces G (B ∆ A) := symmDiff_comm A B ▸ hC
  ext C'
  rw [mem_erase, mem_plus, mem_plus, symmDiff_symmDiff_symmDiff]
  by_cases h : C' = C
  · subst h
    rw [symmDiff_inter_self hC, symmDiff_inter_self hC₂]
    refine ⟨fun h ↦ ?_, fun h ↦ (h.1 rfl).elim⟩
    lia
  · refine ⟨fun h' ↦ ⟨h, h'.1, ?_⟩, fun h' ↦ ⟨h'.2.1, ?_⟩⟩
    · rw [← symmDiff_inter_of_ne hC h'.1 h, h'.2,
        symmDiff_inter_of_ne hC₂ (symmDiff_comm A B ▸ h'.1) h]
    · rw [symmDiff_inter_of_ne hC h'.2.1 h, h'.2.2,
        symmDiff_inter_of_ne hC₂ (symmDiff_comm A B ▸ h'.2.1) h]

open scoped Classical in
private theorem mem_plus_symmDiff (hC : C ∈ plus G A B) : C ∈ plus G (B ∆ C) (A ∆ C) := by
  obtain ⟨hC, hcard⟩ := mem_plus.mp hC
  have hC₂ : C ∈ pieces G (B ∆ A) := symmDiff_comm A B ▸ hC
  rw [mem_plus, symmDiff_symmDiff_symmDiff, symmDiff_inter_self hC, symmDiff_inter_self hC₂]
  exact ⟨hC₂, hcard⟩

variable [Fintype V]

open scoped Classical in
/-- **Log-concavity for claw-free graphs.** -/
theorem indepSum_mul_le (hG : IsClawFree G) {ν : V → ℝ} (hν : ∀ v, 0 ≤ ν v) (k : ℕ) :
    (k + 2) * (indepSum G (k + 2) ν * indepSum G k ν) ≤ (k + 1) * indepSum G (k + 1) ν ^ 2 := by
  let I : ℕ → Finset (Finset V) := fun k ↦ {S | G.IsNIndepSet k S}
  have hI : ∀ {k S}, S ∈ I k ↔ G.IsIndepSet S ∧ #S = k := fun {k S} ↦ by
    rw [mem_filter_univ, SimpleGraph.isNIndepSet_iff]
  let W : Finset V × Finset V → ℝ := fun p ↦ (∏ v ∈ p.1, ν v) * ∏ v ∈ p.2, ν v
  have hW : ∀ p, 0 ≤ W p := fun p ↦
    mul_nonneg (prod_nonneg fun v _ ↦ hν v) (prod_nonneg fun v _ ↦ hν v)
  have hmul : ∀ k l, indepSum G k ν * indepSum G l ν = ∑ p ∈ I k ×ˢ I l, W p := fun k l ↦ by
    rw [indepSum, indepSum, sum_mul_sum, sum_product]
  -- Exchange one piece.
  have key : ∑ p ∈ I (k + 2) ×ˢ I k, W p =
      ∑ p ∈ I (k + 1) ×ˢ I (k + 1), #(plus G p.2 p.1) * (W p / (#(plus G p.2 p.1) + 1)) := by
    have h1 : ∀ p ∈ I (k + 2) ×ˢ I k,
        W p = ∑ _C ∈ plus G p.1 p.2, W p / #(plus G p.1 p.2) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      have h := card_plus_add hG (hI.mp hp1).1 (hI.mp hp2).1
      rw [(hI.mp hp1).2, (hI.mp hp2).2] at h
      have h' : (#(plus G p.1 p.2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h']
    have h2 : ∀ p ∈ I (k + 1) ×ˢ I (k + 1),
        #(plus G p.2 p.1) * (W p / (#(plus G p.2 p.1) + 1)) =
          ∑ _C ∈ plus G p.2 p.1, W p / (#(plus G p.2 p.1) + 1) := fun p _ ↦ by
      rw [sum_const, nsmul_eq_mul]
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_sigma', sum_sigma']
    let ex : (_ : Finset V × Finset V) × Finset V → (_ : Finset V × Finset V) × Finset V :=
      fun x ↦ ⟨(x.1.1 ∆ x.2, x.1.2 ∆ x.2), x.2⟩
    have hex : ∀ x, ex (ex x) = x := by
      rintro ⟨⟨A, B⟩, C⟩
      simp [ex]
    refine sum_nbij' ex ex ?_ ?_ (fun x _ ↦ hex x) (fun x _ ↦ hex x) ?_
    · rintro ⟨⟨A, B⟩, C⟩ hx
      obtain ⟨hp, hC⟩ := mem_sigma.mp hx
      obtain ⟨hA, hB⟩ := mem_product.mp hp
      obtain ⟨hA, hA'⟩ := hI.mp hA
      obtain ⟨hB, hB'⟩ := hI.mp hB
      dsimp only at hA hA' hB hB' hC
      obtain ⟨hC₁, hcard⟩ := mem_plus.mp hC
      have hC₂ : C ∈ pieces G (B ∆ A) := symmDiff_comm A B ▸ hC₁
      have h1 := card_symmDiff_add hC₁
      have h2 := card_symmDiff_add hC₂
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨hI.mpr ⟨isIndepSet_symmDiff hC₁ hA hB, by lia⟩,
        hI.mpr ⟨isIndepSet_symmDiff hC₂ hB hA, by lia⟩⟩, mem_plus_symmDiff hC⟩
    · rintro ⟨⟨A, B⟩, C⟩ hx
      obtain ⟨hp, hC⟩ := mem_sigma.mp hx
      obtain ⟨hA, hB⟩ := mem_product.mp hp
      obtain ⟨hA, hA'⟩ := hI.mp hA
      obtain ⟨hB, hB'⟩ := hI.mp hB
      dsimp only at hA hA' hB hB' hC
      obtain ⟨hC₂, hcard⟩ := mem_plus.mp hC
      have hC₁ : C ∈ pieces G (A ∆ B) := symmDiff_comm B A ▸ hC₂
      have h1 := card_symmDiff_add hC₁
      have h2 := card_symmDiff_add hC₂
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨hI.mpr ⟨isIndepSet_symmDiff hC₁ hA hB, by lia⟩,
        hI.mpr ⟨isIndepSet_symmDiff hC₂ hB hA, by lia⟩⟩, mem_plus_symmDiff hC⟩
    · rintro ⟨⟨A, B⟩, C⟩ hx
      obtain ⟨hp, hC⟩ := mem_sigma.mp hx
      obtain ⟨hA, hB⟩ := mem_product.mp hp
      obtain ⟨hA, hA'⟩ := hI.mp hA
      obtain ⟨hB, hB'⟩ := hI.mp hB
      dsimp only at hA hA' hB hB' hC
      obtain ⟨hC₁, hcard⟩ := mem_plus.mp hC
      have hC₂ : C ∈ pieces G (B ∆ A) := symmDiff_comm A B ▸ hC₁
      have h1 := card_symmDiff_add hC₁
      have h2 := card_symmDiff_add hC₂
      have h3 := card_plus_add hG (isIndepSet_symmDiff hC₁ hA hB) (isIndepSet_symmDiff hC₂ hB hA)
      have h4 := card_erase_add_one hC
      rw [← plus_symmDiff hC] at h4
      have h5 : #(plus G A B) = #(plus G (B ∆ C) (A ∆ C)) + 1 := by lia
      dsimp only [ex, W]
      rw [prod_symmDiff_mul hC₁, h5]
      push_cast
      rfl
  rw [hmul, sq, hmul, key, mul_sum, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have h : (#(plus G p.2 p.1) : ℝ) ≤ k + 1 := by
    have h := (card_plus_le (G := G) (A := p.2) (B := p.1))
    rw [(hI.mp (mem_product.mp hp).2).2] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ #(plus G p.2 p.1) := Nat.cast_nonneg _
  rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (hW p) (sub_nonneg.mpr h)]

end ClawFree
