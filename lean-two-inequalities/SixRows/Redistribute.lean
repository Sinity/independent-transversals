import SystemPrice

noncomputable section
namespace Redistribute
open Finset Five TwoInequalities Price Wedge
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ} {S J B : Finset R}

def tri (B : Finset R) (F : R → R → R → Finset R → ℝ) :=
  ∑ a ∈ B, ∑ b ∈ B.erase a, ∑ c ∈ (B.erase a).erase b, F a b c (((B.erase a).erase b).erase c)

lemma rotate (B : Finset R) (F : R → R → R → Finset R → ℝ) :
    tri B F = tri B (fun a b c A ↦ F c a b A) := by
  unfold tri
  rw [Wedge.swap B (fun a b ↦ ∑ c ∈ (B.erase a).erase b, F a b c (((B.erase a).erase b).erase c))]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [show ∀ c, (B.erase c).erase a = (B.erase a).erase c from fun _ ↦ erase_right_comm]
  rw [Wedge.swap (B.erase a) (fun c b ↦ F c a b (((B.erase a).erase c).erase b))]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by rw [erase_right_comm (s := (B.erase a))]

lemma extend3 (sys : IsSystem G m) (i : R) {a b c : R}
    (ha : a ∈ B) (hb : b ∈ B.erase a) (hc : c ∈ (B.erase a).erase b) :
    moment G m i ((B.erase a).erase b) + moment G m i ((B.erase b).erase c) +
      moment G m i ((B.erase c).erase a) ≤ moment G m i (((B.erase a).erase b).erase c) := by
  obtain ⟨ba,hb'⟩ := mem_erase.mp hb
  obtain ⟨cb,hc'⟩ := mem_erase.mp hc
  obtain ⟨ca,hc''⟩ := mem_erase.mp hc'
  have ha' : a ∈ (B.erase b).erase c := mem_erase.mpr ⟨ca.symm,mem_erase.mpr ⟨ba.symm,ha⟩⟩
  have hb'' : b ∈ (B.erase c).erase a := mem_erase.mpr ⟨ba,mem_erase.mpr ⟨cb.symm,hb'⟩⟩
  unfold moment
  rw [← Iadd, ← Iadd]
  apply Imono sys
  intro z
  let x : V L := ⟨i,z⟩
  have h := deg1 sys {c,a,b} x
  rw [deg, sum_insert (by simp [ca,cb]), sum_pair ba.symm] at h
  rw [← mul_prod_erase _ _ hc, ← mul_prod_erase _ _ ha', ← mul_prod_erase _ _ hb'']
  have rot : ∀ a b c : R, ((B.erase b).erase c).erase a = ((B.erase a).erase b).erase c := by
    intro a b c
    rw [erase_right_comm (s := B.erase b), erase_right_comm (s := B) (a := b) (b := a)]
  rw [rot b c a, rot a b c, ← add_mul, ← add_mul, add_assoc]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ r0 sys _ _) h

#print axioms rotate
#print axioms extend3

lemma cycleSum (B : Finset R) (F : R → R → R → Finset R → ℝ) :
    tri B (fun a b c A ↦ F a b c A + F b c a A + F c a b A) = 3 * tri B F := by
  have h := rotate B F
  have h' := rotate B (fun a b c A ↦ F c a b A)
  unfold tri at *
  simp only [sum_add_distrib]
  linarith only [h,h']

lemma clipSym (J : Finset R) (a b : R) :
    clip J (link G m) a b = clip J (link G m) b a := by
  unfold clip u
  rw [link_symm a b, add_comm]

lemma kRot (J : Finset R) (a b c : R) :
    K J (link G m) b c a = K J (link G m) a b c := by
  unfold K
  rw [clipSym J c a, clipSym J b a]
  ring

/-- At one centre, all star receipts are covered by the clipped bills. -/
theorem receipts (sys : IsSystem G m) (i : R) (B J : Finset R) :
    tri B (fun a b c _ ↦ K J (link G m) a b c * moment G m i ((B.erase a).erase b)) ≤
    tri B (fun a b c A ↦ p J c * clip J (link G m) a b * moment G m i A) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
  rw [← cycleSum, ← cycleSum B (fun a b c A ↦ p J c * clip J (link G m) a b * moment G m i A)]
  refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun c hc ↦ ?_
  dsimp only
  rw [kRot J b c a, kRot J a b c, ← mul_add, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (extend3 sys i ha hb hc)
    (K_nonneg (systemCaps sys B) J ha hb hc)).trans_eq ?_
  unfold K
  rw [clipSym J c a]
  ring

#print axioms receipts

lemma starCost (J B : Finset R) (i : R) :
    (∑ a ∈ B, ∑ b ∈ B.erase a, u J a b * moment G m i ((B.erase a).erase b)) =
    2 * ∑ a ∈ B, p J a * Wedge.stars G m i (B.erase a) := by
  simp only [u, add_mul, sum_add_distrib, Wedge.stars, mul_sum, two_mul]
  congr 1
  rw [Wedge.swap B (fun a b ↦ p J b * moment G m i ((B.erase a).erase b))]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [erase_right_comm]

lemma wedgeCost (J B : Finset R) (i : R) :
    tri B (fun a b c A ↦ p J c * clip J (link G m) a b * moment G m i A) -
    (∑ a ∈ B, ∑ b ∈ B.erase a, bump J (link G m) a b *
      ∑ c ∈ (B.erase a).erase b, p J c * moment G m i (((B.erase a).erase b).erase c)) =
    2 * ∑ c ∈ B, p J c * bill G m i (B.erase c) (fun a b ↦ 1 - link G m a b) := by
  have rot := rotate B (fun c a b A ↦ p J c * (1 - link G m a b) * moment G m i A)
  rw [← show tri B (fun c a b A ↦ p J c * (1 - link G m a b) * moment G m i A) =
      2 * ∑ c ∈ B, p J c * bill G m i (B.erase c) (fun a b ↦ 1 - link G m a b) from by
    unfold tri bill
    rw [mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [mul_assoc, ← mul_sum]
    ring]
  rw [rot]
  unfold tri
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  unfold bump
  ring

def part (J : Finset R) (e : R → R → ℝ) (M : R → Finset R → ℝ)
    (a b i : R) (F : Finset R) :=
  ((∑ c ∈ F, K J e a b c) - u J a b) * M i F -
    bump J e a b * ∑ c ∈ F, p J c * M i (F.erase c)

theorem centrePay (sys : IsSystem G m) (i : R) (B J : Finset R) :
    (∑ a ∈ B, ∑ b ∈ B.erase a, part J (link G m) (moment G m) a b i ((B.erase a).erase b)) ≤
    2 * ∑ c ∈ B, p J c * (bill G m i (B.erase c) (fun a b ↦ 1 - link G m a b) -
      Wedge.stars G m i (B.erase c)) := by
  have h := receipts sys i B J
  have w := wedgeCost (G := G) (m := m) J B i
  have s := starCost (G := G) (m := m) J B i
  unfold tri at h w
  simp only [part, sub_mul, sum_mul, mul_sub, sum_sub_distrib]
  linarith only [h,w,s]

#print axioms centrePay

lemma netSum (S J : Finset R) (e : R → R → ℝ) (M : R → Finset R → ℝ) :
    pairs S (fun a b ↦ net J e M a b ((S.erase a).erase b)) =
    (∑ i ∈ S, ∑ a ∈ S.erase i, ∑ b ∈ (S.erase i).erase a,
      part J e M a b i (((S.erase i).erase a).erase b)) / 2 := by
  have h := rotate S (fun i a b A ↦ part J e M a b i A)
  unfold pairs
  rw [← show tri S (fun a b i A ↦ part J e M a b i A) =
      ∑ a ∈ S, ∑ b ∈ S.erase a, net J e M a b ((S.erase a).erase b) from by
    unfold tri part net wedges
    simp only [sum_sub_distrib, mul_sum]]
  rw [← h]
  rfl

lemma select (hJ : J ⊆ S) (f : R → ℝ) :
    (∑ c ∈ J, f c) = ∑ c ∈ S, p J c * f c := by
  have he : S.filter (· ∈ J) = J := by
    ext x
    simp only [mem_filter, and_iff_right_of_imp (show x ∈ J → x ∈ S from fun hx ↦ hJ hx)]
  simp only [p, ite_mul, one_mul, zero_mul, ← sum_filter, he]

/-- Grouped deletion funding, with no cardinality restrictions. -/
theorem funding (sys : IsSystem G m) (hJ : J ⊆ S) :
    pairs S (fun a b ↦ net J (link G m) (moment G m) a b ((S.erase a).erase b)) ≤
      ∑ c ∈ J, D G m (S.erase c) := by
  rw [netSum, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, select hJ]
  unfold D
  simp only [mul_sum]
  rw [Wedge.swap S (fun c i ↦ 2 * (p J c * (bill G m i ((S.erase c).erase i)
    (fun a b ↦ 1 - link G m a b) - Wedge.stars G m i ((S.erase c).erase i))))]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [show ∀ c, (S.erase c).erase i = (S.erase i).erase c from fun _ ↦ erase_right_comm,
    ← mul_sum]
  exact centrePay sys i (S.erase i) J

#print axioms netSum
#print axioms funding

/-- The heavy-link part of §2 after paying for all grouped deletions. -/
theorem heavy (sys : IsSystem G m) (hJ : J ⊆ S) (hs : S.card = 6)
    (hk : J.card = 4 ∨ J.card = 5) :
    (if J.card = 5 then 1 else 0 : ℝ) *
      pairs S (fun a b ↦ link G m a b * tau (link G m a b)) ≤
    pairs S (fun a b ↦ ((J.card : ℝ) - 2 * u J a b) * (link G m a b * tau (link G m a b))) +
      2/3 * ∑ c ∈ J, D G m (S.erase c) := by
  exact (systemAggregate sys hs hk).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (funding sys hJ) (by norm_num)))

/-- Empty selection gives equality, even if some prices were clipped. -/
theorem emptySelection (S : Finset R) :
    pairs S (fun a b ↦ net ∅ (link G m) (moment G m) a b ((S.erase a).erase b)) =
      ∑ c ∈ (∅ : Finset R), D G m (S.erase c) := by
  simp [pairs, net, K, u, p, wedges]

#print funding
#print axioms heavy
#print axioms emptySelection
end Redistribute
