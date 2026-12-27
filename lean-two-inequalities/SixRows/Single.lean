import Wedge
import Slack
noncomputable section
namespace Wedge
open Finset Five TwoInequalities
open FreeLabel hiding count
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ} {S : Finset R} {e : R → R → ℝ}

/-- Mark either edge and orient it. The residual E counts the other edge once. -/
def M (e : R → R → ℝ) (S : Finset R) :=
  (∑ i ∈ S, ∑ j ∈ S.erase i, e i j * E e ((S.erase i).erase j)) / 4

lemma dropE (sym : ∀ i j, e i j = e j i) (diag0 : ∀ i, e i i = 0)
    {i : R} (hi : i ∈ S) : E e (S.erase i) = E e S - d e S i := by
  unfold E d
  simp only [sum_erase_eq_sub hi,sum_sub_distrib,diag0]
  rw [sum_congr rfl (fun j (_ : j ∈ S) ↦ sym j i)]
  ring

lemma allE (diag0 : ∀ i, e i i = 0) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, e i j) = 2*E e S := by
  unfold E d
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact sum_congr rfl fun i hi ↦ by rw [sum_erase_eq_sub hi,diag0,sub_zero]

theorem matching (sym : ∀ i j, e i j = e j i) (diag0 : ∀ i, e i i = 0) (S : Finset R) :
    2*M e S = E e S ^ 2 + (∑ i ∈ S, ∑ j ∈ S.erase i, e i j ^ 2)/2 -
      ∑ i ∈ S, d e S i ^ 2 := by
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, e i j * d e S i) =
      ∑ i ∈ S, d e S i ^ 2 := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← sum_mul, sum_erase_eq_sub hi, diag0, sub_zero, sq]
    rfl
  have h2 : (∑ i ∈ S, ∑ j ∈ S.erase i, e i j * d e S j) =
      ∑ i ∈ S, d e S i ^ 2 := by
    rw [swap S (fun i j ↦ e i j * d e S j), ← h1]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [sym j i]
  have exp : (∑ i ∈ S, ∑ j ∈ S.erase i, e i j * E e ((S.erase i).erase j)) =
      ∑ i ∈ S, ∑ j ∈ S.erase i,
        (e i j * E e S - e i j * d e S i - e i j * d e S j + e i j^2) := by
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    rw [dropE sym diag0 hj,dropE sym diag0 hi]
    unfold d
    rw [sum_erase_eq_sub hi,sym j i]
    ring
  unfold M
  rw [exp]
  simp only [sum_add_distrib,sum_sub_distrib,h1,h2]
  rw [show (∑ i ∈ S, ∑ j ∈ S.erase i, e i j * E e S) = 2*E e S * E e S by
    simp only [← sum_mul, allE diag0]]
  ring

def Expansion (G : SimpleGraph (V L)) (m : V L → ℝ) (S : Finset R) : Prop :=
  32 - 8*E (link G m) S + 2*M (link G m) S +
    (∑ i ∈ S, ∑ j ∈ S.erase i, corr G m S i j)/2 + 2/3*D G m S ≤ count G m 0 S

lemma bonus (z : ℝ) : z * max 0 (z-1) = max 0 (z-1) + (max 0 (z-1))^2 := by
  rcases le_total z 1 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h)]; ring

theorem single (sys : IsSystem G m) (h : S.card = 5) (input : Expansion G m S) :
    32 - 9*E (link G m) S + E (link G m) S ^ 2 -
      (∑ i ∈ S, d (link G m) S i ^ 2)/2 +
      (∑ i ∈ S, ∑ j ∈ S.erase i, (max 0 (link G m i j - 1))^2)/2 ≤ count G m 0 S := by
  have cr := SixSlack.summed sys S
  simp only [c,bonus,sum_add_distrib,sum_sub_distrib,← sum_div,allE link_self] at cr
  have hd : (∑ i ∈ S, d (link G m) S i) = 2*E (link G m) S := by unfold E; ring
  unfold Expansion at input
  rw [matching link_symm link_self] at input
  linarith only [cr, hd, input, cost sys h]

theorem deletion (sys : IsSystem G m) (six : Fintype.card R = 6) (o : R)
    (input : Expansion G m (univ.erase o)) :
    let e := link G m
    let x := fun i ↦ 2-d e univ i
    let y := (6-E e univ)-x o
    let S := univ.erase o
    6+5*y+y^2-(∑ i ∈ S, (x i+e o i)^2)/2+
      (∑ i ∈ S, ∑ j ∈ S.erase i, (max 0 (e i j-1))^2)/2 ≤ count G m 0 S := by
  intro e x y S
  have hc : S.card = 5 := by rw [show S = univ.erase o from rfl,card_erase_of_mem (mem_univ o),card_univ,six]
  have he : E e S = 4-y := by
    unfold S y x
    rw [dropE (e := e) link_symm link_self (mem_univ o)]
    ring
  have row (i : R) : (x i+e o i)^2 = 4-4*d e S i + d e S i ^ 2 := by
    unfold x d S
    rw [sum_erase_eq_sub (mem_univ o), show e o i = e i o from link_symm _ _]
    ring
  have hd : (∑ i ∈ S, d e S i) = 2*E e S := by unfold E; ring
  simp only [row,sum_add_distrib,sum_sub_distrib,sum_const,hc,← mul_sum,hd,he]
  norm_num
  have hs := single sys hc input
  rw [he] at hs
  unfold e at *
  linarith only [hs]

#print axioms matching
#print axioms single
#print axioms deletion
end Wedge

namespace Wedge
open Finset Five TwoInequalities SixSlack.Boundary
open scoped Classical

lemma emptyMoment (i : Fin 6) {A : Finset (Fin 6)} (h : A.Nonempty) :
    moment ⊥ mass i A = 0 := by
  obtain ⟨j,hj⟩ := h
  unfold moment I
  apply sum_eq_zero
  intro z _
  apply mul_eq_zero_of_right
  apply prod_eq_zero hj
  simp [r,I,FreeLabel.conflict]

local instance : DecidableEq (Fin 6) := fun a b ↦ Classical.propDecidable (a = b)

/-- Every deletion of the free six-row law attains equality in cost. -/
theorem freeCost (o : Fin 6) :
    IsSystem ⊥ mass ∧ D ⊥ mass (univ.erase o) = 0 ∧
      (∑ a ∈ univ.erase o, ∑ b ∈ (univ.erase o).erase a, excess (link ⊥ mass a b)) = 0 := by
  refine ⟨(free o).1, ?_, ?_⟩
  · apply sum_eq_zero
    intro i hi
    have hc : ((univ.erase o).erase i).card = 4 := by
      rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ o),card_univ]; rfl
    unfold stars bill
    have hz (a) (ha : a ∈ (univ.erase o).erase i) :
        (((univ.erase o).erase i).erase a).card = 3 := by rw [card_erase_of_mem ha,hc]
    rw [sum_eq_zero (fun a ha ↦ sum_eq_zero fun b hb ↦ mul_eq_zero_of_right _
      (emptyMoment i (card_pos.mp (by rw [card_erase_of_mem hb,hz a ha]; norm_num)))),
      sum_eq_zero (fun a ha ↦ emptyMoment i (card_pos.mp (by rw [hz a ha]; norm_num)))]
    norm_num
  · norm_num [link,FreeLabel.conflict,excess]

theorem heavyEndpoint : excess 2 = 1 ∧ (2:ℝ)*excess 2 - excess 2 = (excess 2)^2 := by
  norm_num [excess, max_def]
#print axioms freeCost
#print axioms heavyEndpoint
end Wedge
