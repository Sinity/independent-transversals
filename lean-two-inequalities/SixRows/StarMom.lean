import Bridge
import Wedge

noncomputable section
namespace StarMom
open Finset Function TwoInequalities Five Survivors
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (V L)} {μ : V L → ℝ} {S : Finset R}

/-- Integrate a product of one-coordinate observables on the active rows. -/
lemma separate (μ : V L → ℝ) (S : Finset R) (F : ∀ j, Option (L j) → ℝ) :
    U μ S (fun x ↦ ∏ j ∈ S, F j (x j)) =
      ∏ j ∈ S, ∑ t, μ ⟨j,t⟩ * F j (some t) := by
  induction S using Finset.induction_on with
  | empty => simp [U, FreeLabel.total_empty]
  | @insert i S hi ih =>
    rw [Ustep (mem_insert_self i S), erase_insert hi, prod_insert hi, ← ih, sum_mul]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc]
    congr 1
    have hu (x : Pick L) :
        (∏ j ∈ insert i S, F j (update x i (some t) j)) =
        F i (some t) * ∏ j ∈ S, F j (x j) := by
      rw [prod_insert hi, update_self]
      congr 1
      exact prod_congr rfl fun j hj ↦ by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp only [hu, as_sum, mul_sum, mul_left_comm (weight μ S _) (F i (some t))]

/-- Every leaf contributes its conditional conflict mass. -/
lemma star (G : SimpleGraph (V L)) (μ : V L → ℝ) (i : R) (A : Finset R) (hi : i ∉ A) :
    U μ (insert i A) (fun x ↦ ∏ j ∈ A, edge G x i j) = Wedge.moment G μ i A := by
  rw [Ustep (mem_insert_self i A), erase_insert hi]
  unfold Wedge.moment I
  refine sum_congr rfl fun t _ ↦ congrArg (μ ⟨i,t⟩ * ·) ?_
  let F : ∀ j, Option (L j) → ℝ := fun j y ↦
    y.elim 0 fun b ↦ FreeLabel.conflict G ⟨i,t⟩ ⟨j,b⟩
  refine Eq.trans ?_ (separate μ A F)
  apply congrArg (U μ A)
  funext x
  refine prod_congr rfl fun j hj ↦ ?_
  simp only [edge, update_self, update_of_ne (show j ≠ i by rintro rfl; contradiction),
    F, Option.elim]

lemma marked (sys : IsSystem G μ) {i a : R} (hi : i ∈ S) (ha : a ∈ S.erase i) :
    U μ S (fun x ↦ ∏ j ∈ (S.erase i).erase a, edge G x i j) =
      2 * Wedge.moment G μ i ((S.erase i).erase a) := by
  obtain ⟨hai,haS⟩ := mem_erase.mp ha
  have he : S.erase a = insert i ((S.erase i).erase a) := by
    rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨hai.symm,hi⟩)]
  rw [Ustep haS]
  have hu (t : L a) (x : Pick L) :
      (∏ j ∈ (S.erase i).erase a, edge G (update x a (some t)) i j) =
      ∏ j ∈ (S.erase i).erase a, edge G x i j := by
    exact prod_congr rfl fun j hj ↦ by
      simp only [edge,update_of_ne hai.symm,update_of_ne (ne_of_mem_erase hj)]
  simp only [hu, ← sum_mul, sys.rows]
  rw [he, star G μ i _ (by simp)]

#print axioms separate
#print axioms star
#print axioms marked

lemma peel {a : R} {A : Finset R} {n : ℕ} (h : #(insert a A) = n+1)
    (bound : #A ≤ n) : a ∉ A ∧ #A = n := by
  have ha : a ∉ A := by
    intro ha
    rw [card_insert_of_mem ha] at h
    omega
  rw [card_insert_of_notMem ha] at h
  exact ⟨ha,Nat.succ.inj h⟩

set_option maxHeartbeats 1200000 in
lemma expand (G : SimpleGraph (V L)) (x : Pick L) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    (s (induced G a c d e f x) : ℝ) =
      ∑ i ∈ S, ∑ k ∈ S.erase i, ∏ j ∈ (S.erase i).erase k, edge G x i j := by
  subst S
  have h2 : #({e,f} : Finset R) ≤ 2 := card_insert_le e {f} |>.trans (by simp)
  have h3 : #({d,e,f} : Finset R) ≤ 3 := (card_insert_le d _).trans (Nat.add_le_add_right h2 1)
  have h4 : #({c,d,e,f} : Finset R) ≤ 4 := (card_insert_le c _).trans (Nat.add_le_add_right h3 1)
  obtain ⟨ha,hc'⟩ := peel hn h4
  obtain ⟨hc,hd'⟩ := peel hc' h3
  obtain ⟨hd,he'⟩ := peel hd' h2
  obtain ⟨he,_⟩ := peel he' (by simp)
  simp only [mem_insert, mem_singleton, not_or] at ha hc hd he
  obtain ⟨ac,ad,ae,af⟩ := ha
  obtain ⟨cd,ce,cf⟩ := hc
  obtain ⟨de,df⟩ := hd
  simp [sum_insert,prod_insert,s,induced,bit_cast,ac,ad,ae,af,cd,ce,cf,de,df,he,
    erase_insert_of_ne ac,erase_insert_of_ne ad,erase_insert_of_ne ae,erase_insert_of_ne af,
    erase_insert_of_ne cd,erase_insert_of_ne ce,erase_insert_of_ne cf,
    erase_insert_of_ne de,erase_insert_of_ne df,erase_insert_of_ne he,
    es (G := G) x c a,es (G := G) x d a,es (G := G) x e a,es (G := G) x f a,
    es (G := G) x d c,es (G := G) x e c,es (G := G) x f c,
    es (G := G) x e d,es (G := G) x f d,es (G := G) x f e]
  ring

lemma integrate_sum (A : Finset R) (F : R → Pick L → ℝ) :
    U μ S (fun x ↦ ∑ i ∈ A, F i x) = ∑ i ∈ A, U μ S (F i) := by
  simp only [as_sum, mul_sum]
  exact sum_comm

theorem ht (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    moment (weight μ S) (induced G a c d e f) s =
      2 * ∑ i ∈ S, Wedge.stars G μ i (S.erase i) := by
  unfold moment
  simp only [expand G _ a c d e f hs hn]
  rw [← as_sum, integrate_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [integrate_sum, Wedge.stars, mul_sum]
  exact sum_congr rfl fun k hk ↦ marked sys hi hk

-- With no leaves, only the central row contributes mass.
example (sys : IsSystem G μ) (i : R) : U μ {i} (fun _ ↦ 1) = 2 := by
  simpa [Wedge.moment, I, sys.rows] using star G μ i ∅ (by simp)

#check Survivors.of_moments
#check ht
#print axioms expand
#print axioms ht

end StarMom
