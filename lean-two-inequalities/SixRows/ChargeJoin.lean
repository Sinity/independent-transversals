import GroupMu
import Light
import SystemPrice

noncomputable section
namespace ChargeJoin
open Finset Five TwoInequalities Six.Arithmetic GroupMu
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ}

def Funding (G : SimpleGraph (V L)) (m : V L → ℝ) : Prop :=
  ∀ P : Finset R, P.card = 4 ∨ P.card = 5 →
    Price.pairs univ (fun a b ↦ Price.net P (link G m) (Wedge.moment G m) a b
      ((univ.erase a).erase b)) ≤ ∑ z ∈ P, Wedge.D G m (univ.erase z)

def reserve (P : Finset R) (e : R → R → ℝ) (i j : R) :=
  ((P.card : ℝ) - 2 * Price.u P i j) * (e i j * Price.tau (e i j))

/-- Sum the pointwise light bound before replacing the actual loss by a row bound. -/
theorem retention (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (P : Finset R) (hk : P.card = 4 ∨ P.card = 5) :
    pairs univ (light P (link G m)) + pairs univ (reserve P (link G m)) -
      3 * pairs univ (loss G m univ) ≤
    pairs univ (signed P (link G m)) + pairs univ (retained G m P) := by
  have entry (i j : R) (hne : i ≠ j) :
      light P (link G m) i j + reserve P (link G m) i j - 3 * loss G m univ i j ≤
      signed P (link G m) i j + retained G m P i j :=
    SixLight.both sys hc P hk hne
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ.erase i)
    fun j hj ↦ entry i j (mem_erase.mp hj).1.symm
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  unfold pairs
  linarith only [h]

theorem charge (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (fund : Funding G m) : Charge G m := by
  intro P hk
  have pay := Price.systemAggregate sys (S := univ) (by rw [card_univ,hc]) hk
  have h : (if P.card = 5 then heavy (link G m) else 0) ≤
      pairs univ (reserve P (link G m)) + 2/3*(∑ z ∈ P, Wedge.D G m (univ.erase z)) := by
    rw [ite_mul, one_mul, zero_mul] at pay
    exact pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fund P hk) (by norm_num)))
  linarith only [retention sys hc P hk, h]

theorem six_of_funding (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (fund : Funding G m) : SecondInequality G m :=
  six_of_charge sys hc (charge sys hc fund)

#check @six_of_funding
#print Funding
#print axioms retention
#print axioms charge
#print axioms six_of_funding

namespace Boundary
open SixSlack.Boundary
local instance : DecidableEq (Fin 6) := fun a b ↦ Classical.propDecidable (a = b)

theorem freeFunding : Funding ⊥ mass := by
  intro P _
  have hd (z : Fin 6) : Wedge.D ⊥ mass (univ.erase z) = 0 := (Wedge.freeCost z).2.1
  have hb (a b : Fin 6) : Price.bump P (link ⊥ mass) a b = 0 := by
    norm_num [Price.bump_eq, Price.tau, link, FreeLabel.conflict]
  simp only [Price.pairs, Price.net, hb, zero_mul, sub_zero, hd, sum_const_zero]
  apply le_of_eq
  rw [div_eq_zero_iff]
  left
  refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb' ↦ sum_eq_zero fun i hi ↦ ?_
  apply mul_eq_zero_of_right
  exact Wedge.emptyMoment i (card_pos.mp (by
    rw [card_erase_of_mem hi, card_erase_of_mem hb', card_erase_of_mem ha, card_univ]
    decide))

theorem freeSix : SecondInequality ⊥ mass :=
  six_of_funding (free 0).1 (by simp) freeFunding
#print axioms freeSix
end Boundary
end ChargeJoin
