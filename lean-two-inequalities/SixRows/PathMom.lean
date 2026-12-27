import Bridge
import Single

noncomputable section
namespace PathMom
open Finset Function TwoInequalities Five Survivors
open FreeLabel hiding count
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {μ : V L → ℝ} {S : Finset R}

/-- Charge half of each incident wedge and subtract each path with this middle edge. -/
def charge (b u v w p q t : ℝ) :=
  b * ((u + v + w + p + q + t) * (1/2) -
    (u*q + u*t + v*p + v*t + w*p + w*q))

def marked (G : SimpleGraph (V L)) (i j k l n : R) (x : Pick L) :=
  charge (edge G x i j) (edge G x i k) (edge G x i l) (edge G x i n)
    (edge G x j k) (edge G x j l) (edge G x j n)

set_option maxHeartbeats 1000000 in
/- Exact slack comes from independent extensions into the same row. -/
theorem integrate (sys : IsSystem G μ) (x y : V L) (k l n : R) :
    I μ k (fun z ↦ I μ l fun h ↦ I μ n fun u ↦
      charge (conflict G x y) (conflict G x z) (conflict G x h) (conflict G x u)
        (conflict G y z) (conflict G y h) (conflict G y u)) =
    conflict G x y * (2 * C (r G μ x k + (r G μ x l + r G μ x n))
      (r G μ y k + (r G μ y l + r G μ y n)) +
      2 * (r G μ x k * r G μ y k + r G μ x l * r G μ y l + r G μ x n * r G μ y n)) := by
  simp only [charge,Iadd,Isub,Il,Ir,Ic sys,C,r]
  ring

set_option maxHeartbeats 1200000 in
theorem local_bound (sys : IsSystem G μ) {i j k l n : R} (hs : S = {i,j,k,l,n})
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hin : i ≠ n)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjn : j ≠ n) (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) :
    2 * corr G μ S i j ≤ U μ S (marked G i j k l n) := by
  subst S
  have hi : i ∉ ({j,k,l,n} : Finset R) := by simp [hij,hik,hil,hin]
  have hj : j ∉ ({k,l,n} : Finset R) := by simp [hjk,hjl,hjn]
  rw [Ustep (mem_insert_self i _),erase_insert hi]
  simp only [Ufour hjk hjl hjn hkl hkn hln,marked,edge,update_self,update_of_ne hij.symm,
    update_of_ne hik.symm,update_of_ne hil.symm,update_of_ne hin.symm,update_of_ne hjk.symm,
    update_of_ne hjl.symm,update_of_ne hjn.symm,update_of_ne hkl.symm,update_of_ne hkn.symm,
    update_of_ne hln.symm,Option.elim]
  let A := ({k,l,n} : Finset R)
  have hr : rest ({i,j,k,l,n} : Finset R) i j = A := by
    unfold rest; rw [erase_insert hi,erase_insert hj]
  change _ ≤ I μ i (fun x ↦ I μ j fun y ↦ I μ k fun z ↦ I μ l fun h ↦ I μ n fun u ↦
    charge (conflict G x y) (conflict G x z) (conflict G x h) (conflict G x u)
      (conflict G y z) (conflict G y h) (conflict G y u))
  unfold corr J
  rw [hr,← Il]
  refine Imono sys i fun a ↦ ?_
  rw [← Il]
  refine Imono sys j fun b ↦ ?_
  let x : V L := ⟨i,a⟩
  let y : V L := ⟨j,b⟩
  refine le_trans ?_ (integrate sys x y k l n).ge
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (conflict_nonneg _ _)
  simp only [deg,A,sum_insert (show k ∉ ({l,n} : Finset R) by simp [hkl,hkn]),sum_pair hln]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (mul_nonneg (r0 sys x k) (r0 sys y k)) (mul_nonneg (r0 sys x l) (r0 sys y l)))
    (mul_nonneg (r0 sys x n) (r0 sys y n))))

#print axioms integrate
#print axioms local_bound

set_option maxHeartbeats 4000000 in
theorem decomposition (G : SimpleGraph (V L)) (a c d e f : R) (x : Pick L) :
    (w (induced G a c d e f x) : ℝ) - ℓ (induced G a c d e f x) =
      marked G a c d e f x +
      marked G a d c e f x +
      marked G a e c d f x +
      marked G a f c d e x +
      marked G c d a e f x +
      marked G c e a d f x +
      marked G c f a d e x +
      marked G d e a c f x +
      marked G d f a c e x +
      marked G e f a c d x := by
  simp only [w,ℓ,induced,Nat.cast_add,Nat.cast_mul,bit_cast,marked,
    es (G := G) x c a,
    es (G := G) x d a,
    es (G := G) x e a,
    es (G := G) x f a,
    es (G := G) x d c,
    es (G := G) x e c,
    es (G := G) x f c,
    es (G := G) x e d,
    es (G := G) x f d,
    es (G := G) x f e]
  unfold charge
  ring

lemma distinct (a c d e f : R) (hn : #({a,c,d,e,f} : Finset R) = 5) :
    a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  simp only [card_insert_eq_ite,card_singleton] at hn
  split_ifs at hn <;> try contradiction
  simp_all only [mem_insert,mem_singleton,not_or]
  tauto

set_option maxHeartbeats 3000000 in
theorem hF (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    (∑ i ∈ S, ∑ k ∈ S, corr G μ S i k)/2 ≤
      (moment (weight μ S) (induced G a c d e f) w -
       moment (weight μ S) (induced G a c d e f) ℓ)/2 := by
  obtain ⟨hac,had,hae,haf,hcd,hce,hcf,hde,hdf,hef⟩ := distinct a c d e f (hs ▸ hn)
  have sum5 (F : R → ℝ) : ∑ t ∈ S, F t = F a + (F c + (F d + (F e + F f))) := by
    rw [hs,sum_insert (by simp [hac,had,hae,haf]),sum_insert (by simp [hcd,hce,hcf]),
      sum_insert (by simp [hde,hdf]),sum_pair hef]
  have zero (u : R) : corr G μ S u u = 0 := (diag u).1
  have total : moment (weight μ S) (induced G a c d e f) w -
      moment (weight μ S) (induced G a c d e f) ℓ =
      U μ S (fun x ↦ marked G a c d e f x +
        marked G a d c e f x +
        marked G a e c d f x +
        marked G a f c d e x +
        marked G c d a e f x +
        marked G c e a d f x +
        marked G c f a d e x +
        marked G d e a c f x +
        marked G d f a c e x +
        marked G e f a c d x) := by
    unfold moment
    rw [as_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [← mul_sub,decomposition]
  rw [total]
  simp only [Uadd,sum5,zero,
    corr_symm (G := G) (m := μ) S c a,
    corr_symm (G := G) (m := μ) S d a,
    corr_symm (G := G) (m := μ) S e a,
    corr_symm (G := G) (m := μ) S f a,
    corr_symm (G := G) (m := μ) S d c,
    corr_symm (G := G) (m := μ) S e c,
    corr_symm (G := G) (m := μ) S f c,
    corr_symm (G := G) (m := μ) S e d,
    corr_symm (G := G) (m := μ) S f d,
    corr_symm (G := G) (m := μ) S f e]
  have pac := local_bound sys (S := S) hs
    hac had hae haf hcd hce hcf hde hdf hef
  have pad := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_left_comm])
    had hac hae haf hcd.symm hde hdf hce hcf hef
  have pae := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_left_comm])
    hae hac had haf hce.symm hde.symm hef hcd hcf hdf
  have paf := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm])
    haf hac had hae hcf.symm hdf.symm hef.symm hcd hce hde
  have pcd := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_left_comm])
    hcd hac.symm hce hcf had.symm hde hdf hae haf hef
  have pce := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_left_comm])
    hce hac.symm hcd hcf hae.symm hde.symm hef had haf hdf
  have pcf := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm])
    hcf hac.symm hcd hce haf.symm hdf.symm hef.symm had hae hde
  have pde := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_left_comm])
    hde had.symm hcd.symm hdf hae.symm hce.symm hef hac haf hcf
  have pdf := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm])
    hdf had.symm hcd.symm hde haf.symm hcf.symm hef.symm hac hae hce
  have pef := local_bound sys (S := S) (by rw [hs]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm])
    hef hae.symm hce.symm hde.symm haf.symm hcf.symm hdf.symm hac had hcd
  linarith only [pac,pad,pae,paf,pcd,pce,pcf,pde,pdf,pef]

#print axioms decomposition
#print axioms hF

/-- Plug the path bound directly into the survivor bridge. -/
theorem expansion (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5)
    (hb : moment (weight μ S) (induced G a c d e f) b = 8 * E (link G μ) S)
    (hm : moment (weight μ S) (induced G a c d e f) m = 2 * Wedge.M (link G μ) S)
    (hw : moment (weight μ S) (induced G a c d e f) w =
      4 * ∑ i ∈ S, Wedge.bill G μ i (S.erase i) (fun _ _ ↦ 1))
    (hj : moment (weight μ S) (induced G a c d e f) j =
      ∑ i ∈ S, Wedge.bill G μ i (S.erase i) (link G μ))
    (ht : moment (weight μ S) (induced G a c d e f) s =
      2 * ∑ i ∈ S, Wedge.stars G μ i (S.erase i)) :
    Wedge.Expansion G μ S := by
  have H := of_moments sys a c d e f hs hn _ _ _ _ hb hm hw hj ht (hF sys a c d e f hs hn)
  have hc : (∑ i ∈ S, ∑ k ∈ S.erase i, corr G μ S i k) =
      ∑ i ∈ S, ∑ k ∈ S, corr G μ S i k := by
    refine sum_congr rfl fun i hi ↦ ?_
    simpa only [(diag (G := G) (m := μ) (S := S) i).1,add_zero] using
      sum_erase_add _ (corr G μ S i) hi
  unfold Wedge.Expansion
  rw [hc]
  simp only [Wedge.D,Wedge.bill,sub_mul,sum_sub_distrib,sub_div] at H ⊢
  exact H

theorem extremes : charge 0 1 1 1 1 1 1 = 0 ∧ charge 1 1 1 1 1 1 1 = -3 := by
  norm_num [charge]

#print axioms expansion
#print axioms extremes

open SixSlack.Boundary in
/-- The free six-row system attains equality after any deletion. -/
theorem free_equality (o a c d e f : Fin 6) :
    let S := univ.erase o
    IsSystem ⊥ mass ∧ #S = 5 ∧
    (∑ i ∈ S, ∑ k ∈ S, corr ⊥ mass S i k)/2 =
      (moment (weight mass S) (induced ⊥ a c d e f) w -
       moment (weight mass S) (induced ⊥ a c d e f) ℓ)/2 := by
  intro S
  refine ⟨(free o).1, by simp [S], ?_⟩
  have he (x : Pick Lab) (i j : Fin 6) : bit ⊥ x i j = false := by
    unfold bit edge
    cases x i <;> cases x j <;> simp [Option.elim,conflict]
  have hc (i k : Fin 6) : corr ⊥ mass S i k = 0 := ((free o).2 i k).2.1
  simp [hc,moment,w,ℓ,induced,he]

#print axioms free_equality
#check hF
#check expansion
end PathMom
