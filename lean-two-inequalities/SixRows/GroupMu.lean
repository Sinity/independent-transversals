import Induced

noncomputable section
namespace GroupMu
open Finset Five TwoInequalities Six Six.Arithmetic
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} [Fintype R] {e : R → R → ℝ}

def μ (e : R → R → ℝ) (r : R) :=
  32 - 8*E e (univ.erase r) + 2*Wedge.M e (univ.erase r)

def δ (e : R → R → ℝ) := (∑ i, deficit e i)/2
def C₀ (e : R → R → ℝ) (i j : R) := c (e i j)

lemma dx (hz : ∀ i, e i i = 0) (i : R) :
    d e univ i = 2 - deficit e i := by
  unfold d deficit
  rw [sum_erase_eq_sub (mem_univ i), hz]
  ring

lemma totalE (hc : Fintype.card R = 6) (hz : ∀ i, e i i = 0) :
    E e univ = 6 - δ e := by
  unfold E δ
  simp only [dx hz, sum_sub_distrib, sum_const, card_univ, hc, nsmul_eq_mul]
  norm_num
  ring

lemma squarePairs (hz : ∀ i, e i i = 0) (S : Finset R) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, e i j ^ 2)/2 = E e S - E (C₀ e) S := by
  have hh : (∑ i ∈ S, ∑ j ∈ S.erase i, e i j ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, e i j ^ 2 := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_erase_eq_sub hi,hz]; ring
  rw [hh]
  simp only [E,d,C₀,c,sum_sub_distrib]
  ring

lemma rowSquares (hs : ∀ i j, e i j = e j i) (hz : ∀ i, e i i = 0)
    (r : R) :
    (∑ i ∈ univ.erase r, d e (univ.erase r) i ^ 2) =
      4*((univ.erase r).card : ℝ) - 4*(2*δ e - deficit e r + d e univ r) +
      (X (deficit e) - deficit e r ^ 2) + 2*w (deficit e) e r +
      (d e univ r - d (C₀ e) univ r) := by
  have h (i : R) : d e (univ.erase r) i ^ 2 =
      4 - 4*(deficit e i + e r i) + deficit e i ^ 2 +
      2*(e r i * deficit e i) + e r i ^ 2 := by
    rw [show d e (univ.erase r) i = d e univ i - e i r from
      sum_erase_eq_sub (mem_univ r),dx hz,hs i r]
    ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold w X δ d C₀ c
  simp only [sum_erase_eq_sub (mem_univ r), hz, sum_sub_distrib]
  ring

/-- Twice the signed incidence at the deleted vertex, less the global pair sum. -/
theorem deletion (hc : Fintype.card R = 6) (hs : ∀ i j, e i j = e j i)
    (hz : ∀ i, e i i = 0) (r : R) :
    μ e r = 6 + 7*δ e - (6+2*δ e)*deficit e r + 2*deficit e r ^ 2 +
      δ e ^ 2 - X (deficit e) - 2*w (deficit e) e r +
      (2*d (C₀ e) univ r - E (C₀ e) univ) := by
  have cs (i j : R) : C₀ e i j = C₀ e j i := by unfold C₀; rw [hs i j]
  have cz (i : R) : C₀ e i i = 0 := by simp [C₀,c,hz]
  unfold μ
  rw [Wedge.matching hs hz, squarePairs hz, rowSquares hs hz r,
      Wedge.dropE hs hz (mem_univ r), Wedge.dropE cs cz (mem_univ r),
      totalE hc hz, dx hz, card_erase_of_mem (mem_univ r), card_univ,hc]
  norm_num
  ring

#print axioms deletion

def p (P : Finset R) (i : R) : ℝ := if i ∈ P then 1 else 0
def signed (P : Finset R) (e : R → R → ℝ) (i j : R) :=
  (2*(p P i + p P j) - P.card)*C₀ e i j

lemma incidence (P : Finset R) (f : R → R → ℝ) (hz : ∀ i, f i i = 0) :
    (∑ i, ∑ j ∈ univ.erase i, p P i * f i j) = ∑ i ∈ P, d f univ i := by
  have hf : univ.filter (fun i ↦ i ∈ P) = P := by ext; simp
  simp only [← mul_sum,sum_erase_eq_sub (mem_univ _),hz,mul_zero,sub_zero]
  simp only [p,ite_mul,one_mul,
    zero_mul,← sum_filter,hf,d]

lemma signedPairs (P : Finset R) (hs : ∀ i j, e i j = e j i)
    (hz : ∀ i, e i i = 0) :
    pairs univ (signed P e) = 2*(∑ i ∈ P, d (C₀ e) univ i) - P.card*E (C₀ e) univ := by
  have cz (i : R) : C₀ e i i = 0 := by simp [C₀,c,hz]
  have hr : (∑ i, ∑ j ∈ univ.erase i, p P j * C₀ e i j) =
      ∑ i ∈ P, d (C₀ e) univ i := by
    rw [Wedge.swap univ (fun i j ↦ p P j * C₀ e i j), ← incidence P _ cz]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by unfold C₀; rw [hs j i]
  have ex (i j : R) : signed P e i j =
      2*(p P i * C₀ e i j + p P j * C₀ e i j) - P.card*C₀ e i j := by
    unfold signed; ring
  unfold pairs
  have hl := incidence P _ cz
  simp only [← mul_sum] at hl
  simp only [ex, sum_sub_distrib, ← mul_sum, sum_add_distrib, hr, hl,
    Wedge.allE cz]
  ring

theorem summed (hc : Fintype.card R = 6) (hs : ∀ i j, e i j = e j i)
    (hz : ∀ i, e i i = 0) (P : Finset R) :
    let k : ℝ := P.card
    let x := deficit e
    ∑ r ∈ P, μ e r = 6*k + 7*k*δ e - (6+2*δ e)*(∑ r ∈ P, x r) +
      2*(∑ r ∈ P, x r ^ 2) + k*δ e ^ 2 - k*X x -
      2*(∑ r ∈ P, w x e r) + pairs univ (signed P e) := by
  intro k x
  rw [signedPairs P hs hz]
  unfold k x
  simp only [deletion hc hs hz,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

lemma totalW (hs : ∀ i j, e i j = e j i) :
    ∑ i, w (deficit e) e i = 4*δ e - X (deficit e) := by
  unfold w
  rw [Wedge.swap univ (fun i j ↦ e i j * deficit e j)]
  have row (j : R) : (∑ i ∈ univ.erase j, e i j * deficit e j) =
      2*deficit e j - deficit e j ^ 2 := by
    rw [← sum_mul, sum_congr rfl (fun i (_ : i ∈ univ.erase j) ↦ hs i j)]
    unfold deficit; ring
  simp only [row,sum_sub_distrib,← mul_sum,δ,X]
  ring

variable {L : R → Type*} [∀ i, Fintype (L i)] {G : SimpleGraph (V L)} {m : V L → ℝ}

lemma totalLoss (sys : IsSystem G m) :
    pairs univ (loss G m univ) ≤ 2*δ (link G m) - X (deficit (link G m))/2 := by
  have h := (SixSlack.one sys univ).2
  rw [linkMass_eq] at h
  have hd (i : R) : 2 - d (link G m) univ i = deficit (link G m) i := by
    rw [dx link_self]; ring
  simp only [hd,sum_sub_distrib,← sum_div] at h
  have he : (∑ i, ∑ j ∈ univ.erase i, loss G m univ i j) =
      ∑ i, ∑ j, loss G m univ i j := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_erase_eq_sub hi,(diag i).2,sub_zero]
  unfold pairs δ X
  rw [he]
  linarith only [h]

#print axioms summed
#print axioms totalLoss

lemma flipErase (A B : Finset R) (f : R → R → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B.erase a, f a b) = ∑ b ∈ B, ∑ a ∈ A.erase b, f a b := by
  have he (S : Finset R) (a : R) : S.erase a = S.filter (fun b ↦ b ≠ a) := by
    ext; simp [and_comm]
  simp only [he,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by split_ifs <;> first | rfl | grind

def retained (G : SimpleGraph (V L)) (m : V L → ℝ) (P : Finset R) (i j : R) :=
  ∑ z ∈ rest P i j, corr G m (univ.erase z) i j

theorem collect (P : Finset R) :
    (∑ z ∈ P, pairs (univ.erase z) (corr G m (univ.erase z))) =
      pairs univ (retained G m P) := by
  unfold pairs retained rest
  rw [← sum_div,flipErase P univ (fun z i ↦
    ∑ j ∈ (univ.erase z).erase i, corr G m (univ.erase z) i j)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [erase_right_comm (s := univ) (b := i)]
  exact flipErase (P.erase i) (univ.erase i) (fun z j ↦ corr G m (univ.erase z) i j)

/-- Remaining charge after grouping. Each term uses the same unordered-pair normalization. -/
def Charge (G : SimpleGraph (V L)) (m : V L → ℝ) : Prop :=
  ∀ P : Finset R, P.card = 4 ∨ P.card = 5 →
    pairs univ (light P (link G m)) + (if P.card = 5 then heavy (link G m) else 0) -
      3*pairs univ (loss G m univ) ≤
    pairs univ (signed P (link G m)) + pairs univ (retained G m P) +
      2/3*(∑ z ∈ P, Wedge.D G m (univ.erase z))

theorem expanded (sys : IsSystem G m) (hc : Fintype.card R = 6) (P : Finset R) :
    (∑ z ∈ P, μ (link G m) z) + pairs univ (retained G m P) +
      2/3*(∑ z ∈ P, Wedge.D G m (univ.erase z)) ≤
      ∑ z ∈ P, count G m 0 (univ.erase z) := by
  rw [← collect, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun z _ ↦ expansion_five sys (by
    rw [card_erase_of_mem (mem_univ z),card_univ,hc])

theorem grouped (sys : IsSystem G m) (hc : Fintype.card R = 6) (charge : Charge G m) :
    Grouped (fun r ↦ count G m 0 (univ.erase r)) (deficit (link G m)) (link G m)
      (δ (link G m)) := by
  intro P hP k
  have h := expanded sys hc P
  rw [summed hc link_symm link_self] at h
  have hw := sum_sdiff (f := w (deficit (link G m)) (link G m)) (subset_univ P)
  rw [totalW link_symm] at hw
  unfold k
  linarith only [h,hw,charge P hP,totalLoss sys]

theorem six_of_charge (sys : IsSystem G m) (hc : Fintype.card R = 6) (charge : Charge G m) :
    SecondInequality G m :=
  six_of_grouped sys hc (grouped sys hc charge)

#check @six_of_charge
#print axioms collect
#print axioms grouped
#print axioms six_of_charge

namespace Boundary
open SixSlack.Boundary
local instance : DecidableEq (Fin 6) := fun a b ↦ Classical.propDecidable (a = b)

theorem freeCharge : Charge ⊥ mass := by
  intro P _
  have hD (z : Fin 6) : Wedge.D ⊥ mass (univ.erase z) = 0 := (Wedge.freeCost z).2.1
  simp [pairs,light,heavy,signed,C₀,c,retained,loss,corr,J,I,link,FreeLabel.conflict,hD]

theorem freeSix : SecondInequality ⊥ mass :=
  six_of_charge (free 0).1 (by simp) freeCharge
#print axioms freeSix
end Boundary
end GroupMu
