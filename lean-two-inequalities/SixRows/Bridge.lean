import Engine
import Four

noncomputable section
namespace Survivors
open Finset Function TwoInequalities Five
open FreeLabel hiding count
open scoped Classical

theorem pointwise (g : Graph) :
    1 - (b g : ℝ) + m g + ((w g : ℝ) - ℓ g)/2 +
      ((w g : ℝ) - 4*j g - 2*s g)/6 ≤ z g := by
  have h : (6:ℝ) + 6*m g + 4*w g ≤ 6*z g + 6*b g + 3*ℓ g + 4*j g + 2*s g := by
    exact_mod_cast graph g
  linarith only [h]

/-- Unnormalised moment. Repeated graphs and zero masses are allowed. -/
def moment {α : Type*} [Fintype α] (p : α → ℝ) (H : α → Graph) (f : Graph → Nat) :=
  ∑ x, p x * (f (H x) : ℝ)

theorem expectation {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (H : α → Graph) :
    (∑ x, p x) - moment p H b + moment p H m + (moment p H w - moment p H ℓ)/2 +
      (moment p H w - 4*moment p H j - 2*moment p H s)/6 ≤ moment p H z := by
  have h := sum_le_sum (s := (univ : Finset α)) fun x _ ↦
    mul_le_mul_of_nonneg_left (pointwise (H x)) (hp x)
  simp only [mul_add,mul_sub,← mul_div_assoc,mul_one,mul_left_comm (p _) (4:ℝ),
    mul_left_comm (p _) (2:ℝ),sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum] at h
  exact h

variable {R : Type*} {L : R → Type*}
    {G : SimpleGraph (V L)} {μ : V L → ℝ} {S : Finset R}

def bit (G : SimpleGraph (V L)) (x : Pick L) (i k : R) :=
  decide (edge G x i k ≠ 0)

variable [Fintype R] [∀ i, Fintype (L i)]

lemma bit_cast (x : Pick L) (i k : R) : ((bit G x i k).toNat : ℝ) = edge G x i k := by
  unfold bit
  rcases eb (G := G) x i k with h | h <;> simp [h]

def induced (G : SimpleGraph (V L)) (a c d e f : R) (x : Pick L) : Graph :=
  ⟨bit G x a c, bit G x a d, bit G x a e, bit G x a f, bit G x c d,
   bit G x c e, bit G x c f, bit G x d e, bit G x d f, bit G x e f⟩

lemma zero_iff (a c d e f : R) (x : Pick L)
    (hx : ∀ i ∉ ({a,c,d,e,f} : Finset R), x i = none) :
    b (induced G a c d e f x) = 0 ↔ Compatible G x := by
  have self : ∀ i, edge G x i i = 0 := by
    intro i; unfold edge; cases x i <;> simp [Option.elim,conflict]
  have ez (i k : R) : (bit G x i k).toNat = 0 ↔ edge G x i k = 0 := by
    by_cases h : edge G x i k = 0 <;> simp [bit,h]
  simp only [b,induced,Nat.add_eq_zero_iff,ez]
  constructor
  · intro h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩ := h
    have hz : ∀ i ∈ ({a,c,d,e,f} : Finset R), ∀ k ∈ ({a,c,d,e,f} : Finset R),
        edge G x i k = 0 := by
      simp only [forall_mem_insert,mem_singleton,forall_eq,self,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
        es (G := G) x c a,es (G := G) x d a,es (G := G) x e a,es (G := G) x f a,
        es (G := G) x d c,es (G := G) x e c,es (G := G) x f c,
        es (G := G) x e d,es (G := G) x f d,es (G := G) x f e,true_and]
    intro i k hik u hu v hv hadj
    have hi : i ∈ ({a,c,d,e,f} : Finset R) := by by_contra hn; simp [hx i hn] at hu
    have hk : k ∈ ({a,c,d,e,f} : Finset R) := by by_contra hn; simp [hx k hn] at hv
    have he := hz i hi k hk
    simp only [Option.mem_def] at hu hv
    simp [edge,hu,hv,Option.elim,conflict,hik.symm,hadj] at he
  · intro hc
    have hz (i k : R) : edge G x i k = 0 := by
      by_cases h : i = k
      · subst k; exact self _
      unfold edge
      cases hi : x i <;> cases hk : x k <;> simp [Option.elim,conflict]
      exact fun _ ↦ hc i k h _ hi _ hk
    simp only [hz,true_and]


def weight (μ : V L → ℝ) (S : Finset R) (x : Pick L) :=
  ∏ i, factor μ 0 S i (x i)

lemma as_sum (F : Pick L → ℝ) : U μ S F = ∑ x, weight μ S x * F x := by
  simp [U,total,Compatible,weight]

lemma mass (rows : ∀ i, ∑ t, μ ⟨i,t⟩ = 2) (S : Finset R) :
    ∑ x, weight μ S x = 2 ^ #S := by
  suffices U μ S (fun _ ↦ 1) = 2 ^ #S by simpa [as_sum] using this
  induction S using Finset.induction_on with
  | empty => simp [U,total_empty]
  | @insert i S hi ih =>
    rw [Ustep (mem_insert_self i S),erase_insert hi,card_insert_of_notMem hi]
    simp only [ih,← sum_mul,rows,pow_succ]
    exact mul_comm _ _

theorem labels (nonneg : ∀ v, 0 ≤ μ v) (rows : ∀ i, ∑ t, μ ⟨i,t⟩ = 2)
    (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    let I := moment (weight μ S) (induced G a c d e f)
    32 - I b + I m + (I w - I ℓ)/2 + (I w - 4*I j - 2*I s)/6 ≤ count G μ 0 S := by
  subst S
  let A : Finset R := {a,c,d,e,f}
  have hw : ∀ x, 0 ≤ weight μ A x := prod_factor_nonneg nonneg (fun _ ↦ le_rfl)
  have he := expectation hw (induced G a c d e f)
  rw [mass rows,show #A = 5 from hn] at he
  norm_num only [Nat.reducePow, show (2:ℝ)^5 = 32 by norm_num] at he
  refine he.trans_eq ?_
  have hc : count G μ 0 A = U μ A (fun x ↦ if Compatible G x then 1 else 0) := by
    rw [count_eq_count]; simp [U,FreeLabel.count,total,Compatible,mul_ite]
  change _ = count G μ 0 A
  rw [hc]
  unfold moment
  rw [← as_sum]
  apply total_congr
  intro x hx
  simp [z,zero_iff a c d e f x hx]

/-- Conditional conversion to (2). W is the wedge sum, J the same sum
weighted by complementary links, T the star sum. F is the marked-edge
correction. The only path requirement is the one-sided estimate. -/
theorem of_moments (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) (M W J T : ℝ)
    (hb : moment (weight μ S) (induced G a c d e f) b = 8 * E (link G μ) S)
    (hm : moment (weight μ S) (induced G a c d e f) m = 2 * M)
    (hw : moment (weight μ S) (induced G a c d e f) w = 4 * W)
    (hj : moment (weight μ S) (induced G a c d e f) j = J)
    (ht : moment (weight μ S) (induced G a c d e f) s = 2 * T)
    (hF : (∑ i ∈ S, ∑ k ∈ S, corr G μ S i k)/2 ≤
      (moment (weight μ S) (induced G a c d e f) w -
       moment (weight μ S) (induced G a c d e f) ℓ)/2) :
    32 - 8 * E (link G μ) S + 2*M + (∑ i ∈ S, ∑ k ∈ S, corr G μ S i k)/2 +
      (2/3)*(W - J - T) ≤ count G μ 0 S := by
  have h := labels (G := G) sys.nonneg sys.rows a c d e f hs hn
  dsimp only at h
  linarith only [h,hb,hm,hw,hj,ht,hF]

#check pointwise
#check labels
#print axioms pointwise
#print axioms expectation
#print axioms bit_cast
#print axioms labels
#print axioms of_moments
end Survivors
