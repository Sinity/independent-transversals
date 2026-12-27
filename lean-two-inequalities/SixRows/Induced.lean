import PairMom
import WedgeMom
import StarMom
import PathMom
import Arithmetic

noncomputable section
namespace Six.Arithmetic
open Finset TwoInequalities
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {m : (Σ i, L i) → ℝ} {S : Finset R}

/-- The enumeration used in the graph inequality is internal to the proof of (2). -/
theorem expansion_five (sys : IsSystem G m) (hn : S.card = 5) :
    Wedge.Expansion G m S := by
  obtain ⟨a, A, _, ha, hA⟩ := (card_eq_succ (n := 4)).mp hn
  obtain ⟨c, C, _, hc, hC⟩ := (card_eq_succ (n := 3)).mp hA
  obtain ⟨d, D, _, hd, hD⟩ := (card_eq_succ (n := 2)).mp hC
  obtain ⟨e, F, _, he, hF⟩ := (card_eq_succ (n := 1)).mp hD
  obtain ⟨f, hf⟩ := card_eq_one.mp hF
  have hs : S = {a,c,d,e,f} := by rw [← ha, ← hc, ← hd, ← he, hf]
  exact PathMom.expansion sys a c d e f hs hn
    (PairMom.hb sys a c d e f hs hn) (PairMom.hm sys a c d e f hs hn)
    (WedgeMom.hw sys a c d e f hs hn) (WedgeMom.hj sys a c d e f hs hn)
    (StarMom.ht sys a c d e f hs hn)

/-- First line of (3) on any five rows, using half the ordered off-diagonal sums. -/
theorem five (sys : IsSystem G m) (hn : S.card = 5) :
    let e := link G m
    let E := pairs S e
    32 - 9*E + E^2 - (∑ i ∈ S, (∑ j ∈ S.erase i, e i j)^2)/2 +
      pairs S (fun i j ↦ (τ (e i j))^2) ≤ count G m 0 S := by
  dsimp only
  have row (i : R) (hi : i ∈ S) :
      ∑ j ∈ S.erase i, link G m i j = Five.d (link G m) S i := by
    rw [sum_erase_eq_sub hi, link_self, sub_zero]
    rfl
  have total : pairs S (link G m) = Five.E (link G m) S := by
    unfold pairs Five.E
    rw [sum_congr rfl row]
  rw [total, sum_congr rfl (fun i hi ↦ congrArg (fun z : ℝ ↦ z^2) (row i hi))]
  exact Wedge.single sys hn (expansion_five sys hn)

/-- Every deletion leaves a set to which the first line of (3) applies. -/
theorem induced_of_system (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    Induced (fun r ↦ count G m 0 (univ.erase r)) (link G m) := by
  intro r
  exact five sys (S := univ.erase r) (by rw [card_erase_of_mem (mem_univ r), card_univ, hc])

/-- Second line of (3), with the same deficit and total as the grouped estimate. -/
theorem single_of_system (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    Single (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2) :=
  single_of_induced hc (fun i j ↦ link_symm i j)
    (fun i ↦ by unfold deficit; ring) (by ring) (induced_of_system sys hc)

/-- Formula (4) is the only remaining estimate. -/
theorem six_of_grouped (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (many : Grouped (fun r ↦ count G m 0 (univ.erase r))
      (deficit (link G m)) (link G m) ((∑ i, deficit (link G m) i)/2)) :
    SecondInequality G m :=
  six_induced sys hc (induced_of_system sys hc) many

namespace Free
/-- In the conflict-free example every deletion attains the five-row bound. -/
theorem sharp (r : Fin 6) :
    let S := univ.erase r
    let e := link ⊥ mass
    32 - 9*pairs S e + (pairs S e)^2 - (∑ i ∈ S, (∑ j ∈ S.erase i, e i j)^2)/2 +
      pairs S (fun i j ↦ (τ (e i j))^2) = count ⊥ mass 0 S := by
  have he : link ⊥ mass = fun _ _ ↦ 0 := by
    funext a b; simp [link,FreeLabel.conflict]
  norm_num [he,pairs,τ,deletions]

/-- Exercise the new reduction with both sizes of grouped estimate. -/
theorem via_grouped : SecondInequality ⊥ mass := by
  apply six_of_grouped system (by simp)
  have he : link ⊥ mass = fun _ _ ↦ 0 := by
    funext a b; simp [link,FreeLabel.conflict]
  have hx : deficit (link ⊥ mass) = fun _ ↦ 2 := by
    funext i; simp [deficit,he]
  rw [hx,he]
  intro J hJ
  rcases hJ with h|h <;>
    norm_num [count_eq_count,allCounts,card_erase_of_mem,h,X,w,light,heavy,pairs,τ,sum_const,nsmul_eq_mul]
end Free

#check @expansion_five
#check @five
#check @induced_of_system
#check @single_of_system
#check @six_of_grouped
#print axioms expansion_five
#print axioms five
#print axioms induced_of_system
#print axioms single_of_system
#print axioms six_of_grouped
#print axioms Free.sharp
#print axioms Free.via_grouped
end Six.Arithmetic
