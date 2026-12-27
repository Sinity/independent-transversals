module
public import Base
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}

abbrev Pick (L : R → Type*) := ∀ i, Option (L i)
def edge (G : SimpleGraph (V L)) (x : Pick L) (i j : R) :=
  (x i).elim (0 : ℝ) fun a ↦ (x j).elim 0 fun b ↦ conflict G ⟨i,a⟩ ⟨j,b⟩
lemma es (x : Pick L) (i j : R) : edge G x i j = edge G x j i := by
  unfold edge; cases x i <;> cases x j <;> simp [Option.elim,conflict_symm]
lemma eb (x : Pick L) (i j : R) : edge G x i j = 0 ∨ edge G x i j = 1 := by
  unfold edge; cases x i <;> cases x j <;> simp [Option.elim,conflict]; tauto

/-- Contribution of one marked edge. The two negative products extend it
to a path in the two possible directions. -/
def T (a b c d e f : ℝ) :=
  a * (-1 + f*(1/2) + (b+c+d+e)*(1/4) - (b*e+c*d)*(1/2))
def term (G : SimpleGraph (V L)) (i j k l : R) (x : Pick L) :=
  T (edge G x i j) (edge G x i k) (edge G x i l)
    (edge G x j k) (edge G x j l) (edge G x k l)

set_option maxHeartbeats 2000000 in
lemma graph (a b c d e f : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) (he : e=0 ∨ e=1) (hf : f=0 ∨ f=1) :
    1 + T a b c d e f + T b a c d f e + T c a b e f d +
      T d a e b f c + T e a d c f b + T f b d c e a ≤
    if a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 then (1:ℝ) else 0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    norm_num [T]

def U (m : V L → ℝ) (S : Finset R) := total ⊥ m 0 S
lemma Uadd (f g : Pick L → ℝ) :
    U m S (fun x ↦ f x + g x) = U m S f + U m S g := total_add f g
lemma Ustep {i : R} (hi : i ∈ S) (f : Pick L → ℝ) :
    U m S f = ∑ a, m ⟨i,a⟩ * U m (S.erase i) (fun x ↦ f (update x i (some a))) := by
  unfold U; rw [total_eq hi]; simp [Free]
lemma Ufour {i j k l : R} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (f : Pick L → ℝ) :
    U m {i,j,k,l} f = ∑ a, m ⟨i,a⟩ * ∑ b, m ⟨j,b⟩ * ∑ u, m ⟨k,u⟩ * ∑ v, m ⟨l,v⟩ *
      f (update (update (update (update (fun _ ↦ none) l (some v)) k (some u)) j (some b)) i (some a)) := by
  simp only [Ustep (mem_insert_self i ({j,k,l} : Finset R)), erase_insert (show i ∉ ({j,k,l} : Finset R) by simp [hij,hik,hil]),
    Ustep (mem_insert_self j ({k,l} : Finset R)), erase_insert (show j ∉ ({k,l} : Finset R) by simp [hjk,hjl]),
    Ustep (mem_insert_self k ({l} : Finset R)), erase_insert (show k ∉ ({l} : Finset R) by simp [hkl]),
    Ustep (mem_singleton_self l), erase_singleton]
  simp only [U,total_empty]

lemma inner (sys : IsSystem G m) (x y : V L) (k l : R) :
    I m k (fun z ↦ I m l fun w ↦ T (conflict G x y) (conflict G x z) (conflict G x w)
      (conflict G y z) (conflict G y w) (conflict G z w)) ≥
    conflict G x y * (-4 + link G m k l * (1/2) +
      C (r G m x k + r G m x l) (r G m y k + r G m y l)*(1/2)) := by
  have h : I m k (fun z ↦ I m l (conflict G z)) = link G m k l := Ilink k l
  simp only [T,Iadd,Isub,Il,Ir,Ic sys,h]
  apply mul_le_mul_of_nonneg_left _ (conflict_nonneg _ _)
  have h1 := mul_nonneg (r0 sys x k) (r0 sys y k)
  have h2 := mul_nonneg (r0 sys x l) (r0 sys y l)
  unfold C; unfold r at h1 h2 ⊢
  linarith only [h1,h2]

lemma evalTerm (sys : IsSystem G m) {i j k l : R} (hs : S = {i,j,k,l})
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    U m S (term G i j k l) ≥
      -4 * link G m i j + link G m i j * link G m k l / 2 + corr G m S i j / 2 := by
  subst S
  rw [Ufour hij hik hil hjk hjl hkl]
  simp only [term,edge,update_self,update_of_ne hij.symm,update_of_ne hik.symm,
    update_of_ne hil.symm,update_of_ne hjk.symm,update_of_ne hjl.symm,update_of_ne hkl.symm,Option.elim]
  have hr : rest ({i,j,k,l} : Finset R) i j = {k,l} := by
    unfold rest; rw [erase_insert (by simp [hij,hik,hil]),erase_insert (by simp [hjk,hjl])]
  have hh := Imono sys i (f := fun x ↦ I m j fun y ↦ conflict G x y * (-4 + link G m k l * (1/2) +
      C (r G m x k + r G m x l) (r G m y k + r G m y l)*(1/2)))
    (g := fun x ↦ I m j fun y ↦ I m k fun z ↦ I m l fun w ↦
      T (conflict G x y) (conflict G x z) (conflict G x w)
        (conflict G y z) (conflict G y w) (conflict G z w))
    (fun a ↦ Imono sys j fun b ↦ inner sys _ _ k l)
  refine le_trans ?_ hh
  have hl : I m i (fun x ↦ I m j (conflict G x)) = link G m i j := Ilink i j
  simp only [corr,J,hr,deg,sum_pair hkl,mul_add,← mul_assoc,Iadd,Ir,hl]
  exact le_of_eq (by ring)

lemma point {i j k l : R} (x : Pick L) (hx : ∀ t ∉ ({i,j,k,l} : Finset R), x t = none) :
    1 + term G i j k l x + term G i k j l x + term G i l j k x +
      term G j k i l x + term G j l i k x + term G k l i j x ≤
    if Compatible G x then (1:ℝ) else 0 := by
  unfold term
  rw [es x k j,es x l j,es x l k,es x j i,es x k i,es x l i]
  refine (graph _ _ _ _ _ _ (eb x i j) (eb x i k) (eb x i l)
    (eb x j k) (eb x j l) (eb x k l)).trans ?_
  split
  next h =>
    obtain ⟨a,b,c,d,e,f⟩ := h
    have hz : ∀ s ∈ ({i,j,k,l} : Finset R), ∀ t ∈ ({i,j,k,l} : Finset R), edge G x s t = 0 := by
      have self : ∀ s, edge G x s s = 0 := by
        intro s; unfold edge; cases x s <;> simp [Option.elim,conflict]
      simp only [forall_mem_insert,mem_singleton,forall_eq,self,a,b,c,d,e,f,
        es (G := G) x j i,es (G := G) x k i,es (G := G) x l i,
        es (G := G) x k j,es (G := G) x l j,es (G := G) x l k,true_and]
    have hc : Compatible G x := by
      intro s t hst u hu v hv hadj
      have hs : s ∈ ({i,j,k,l} : Finset R) := by by_contra hn; simp [hx s hn] at hu
      have ht : t ∈ ({i,j,k,l} : Finset R) := by by_contra hn; simp [hx t hn] at hv
      have he := hz s hs t ht
      simp only [Option.mem_def] at hu hv
      simp [edge,hu,hv,Option.elim,conflict,hst.symm,hadj] at he
    simp [hc]
  next => split <;> norm_num

def mu (e : R → R → ℝ) (S : Finset R) :=
  16 - 4*E e S + ((E e S)^2 + (∑ i ∈ S, ∑ j ∈ S, (e i j)^2)/2 -
    ∑ i ∈ S, (d e S i)^2)/2

set_option maxHeartbeats 1000000 in
theorem four (sys : IsSystem G m) (hs : #S = 4) :
    16 - 4*E (link G m) S ≤ mu (link G m) S ∧
    mu (link G m) S + (∑ i ∈ S, ∑ j ∈ S, corr G m S i j)/4 ≤ count G m 0 S := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp hs
  let A : Finset R := {i,j,k,l}
  have sum4 (f : R → ℝ) : ∑ t ∈ A, f t = f i + (f j + (f k + f l)) := by
    unfold A; rw [sum_insert (by simp [hij,hik,hil]),sum_insert (by simp [hjk,hjl]),sum_pair hkl]
  let e := link G m
  have hm : mu e A = 16 - 4*E e A + (e i j * e k l + e i k * e j l + e i l * e j k) := by
    unfold mu E d
    simp only [sum4,e,link_self,link_symm j i,link_symm k i,link_symm l i,link_symm k j,
      link_symm l j,link_symm l k]
    ring
  change _ ≤ mu e A ∧ mu e A + (∑ a ∈ A, ∑ b ∈ A, corr G m A a b)/4 ≤ count G m 0 A
  rw [hm]
  constructor
  · have hn := link_nonneg (G := G) sys.nonneg
    unfold e; exact le_add_of_nonneg_right (add_nonneg (add_nonneg
      (mul_nonneg (hn _ _) (hn _ _)) (mul_nonneg (hn _ _) (hn _ _))) (mul_nonneg (hn _ _) (hn _ _)))
  have ht : U m A (fun x ↦ 1 + term G i j k l x + term G i k j l x + term G i l j k x +
      term G j k i l x + term G j l i k x + term G k l i j x) ≤ count G m 0 A := by
    have he : count G m 0 A = U m A (fun x ↦ if Compatible G x then 1 else 0) := by
      rw [count_eq_count]; simp [U,FreeLabel.count,total,Compatible, mul_ite]
    rw [he]; exact total_mono_of_support sys.nonneg (fun x hx ↦ point x hx)
  have hc : U m A (fun _ ↦ 1) = 16 := by
    unfold A; rw [Ufour hij hik hil hjk hjl hkl]
    simp only [← sum_mul,sys.rows]; norm_num
  simp only [Uadd,hc] at ht
  have a := evalTerm sys (S := A) rfl hij hik hil hjk hjl hkl
  have b := evalTerm sys (S := A) (by unfold A; ext; simp; tauto) hik hij hil hjk.symm hkl hjl
  have cc := evalTerm sys (S := A) (by unfold A; ext; simp; tauto) hil hij hik hjl.symm hkl.symm hjk
  have dd := evalTerm sys (S := A) (by unfold A; ext; simp; tauto) hjk hij.symm hjl hik.symm hkl hil
  have ee := evalTerm sys (S := A) (by unfold A; ext; simp; tauto) hjl hij.symm hjk hil.symm hkl.symm hik
  have ff := evalTerm sys (S := A) (by unfold A; ext; simp; tauto) hkl hik.symm hjk.symm hil.symm hjl.symm hij
  have zero (u : R) : corr G m A u u = 0 := (diag u).1
  unfold E d
  simp only [sum4,e,link_self,link_symm j i,link_symm k i,link_symm l i,link_symm k j,
    link_symm l j,link_symm l k,zero,corr_symm A j i,corr_symm A k i,corr_symm A l i,
    corr_symm A k j,corr_symm A l j,corr_symm A l k]
  linarith only [a,b,cc,dd,ee,ff,ht]
end Five
