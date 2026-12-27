import Bridge
import Single

noncomputable section
namespace WedgeMom
open Finset Function TwoInequalities Five Survivors
open FreeLabel hiding count
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (V L)} {μ : V L → ℝ} {S : Finset R}

lemma five {i a b c d : R} (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hid : i ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (F : Pick L → ℝ) :
    U μ {i,a,b,c,d} F = ∑ t, μ ⟨i,t⟩ * ∑ u, μ ⟨a,u⟩ * ∑ v, μ ⟨b,v⟩ *
      ∑ y, μ ⟨c,y⟩ * ∑ z, μ ⟨d,z⟩ *
      F (update (update (update (update (update (fun _ ↦ none) d (some z)) c (some y))
        b (some v)) a (some u)) i (some t)) := by
  rw [Ustep (mem_insert_self i _), erase_insert (by simp [hia,hib,hic,hid])]
  simp only [Ufour hab hac had hbc hbd hcd]

theorem marked (sys : IsSystem G μ) {i a b c d : R} (hs : S = {i,a,b,c,d})
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hid : i ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    U μ S (fun x ↦ edge G x i a * edge G x i b) = 4 * Wedge.moment G μ i {a,b} ∧
    U μ S (fun x ↦ edge G x i a * edge G x i b * edge G x c d) =
      link G μ c d * Wedge.moment G μ i {a,b} := by
  subst S
  simp only [five hia hib hic hid hab hac had hbc hbd hcd,edge,update_self,
    update_of_ne hia.symm,update_of_ne hib.symm,update_of_ne hic.symm,update_of_ne hid.symm,
    update_of_ne hab.symm,update_of_ne hac.symm,update_of_ne had.symm,
    update_of_ne hbc.symm,update_of_ne hbd.symm,update_of_ne hcd.symm,Option.elim,
    Wedge.moment,prod_pair hab]
  have hl : I μ c (fun x ↦ I μ d (conflict G x)) = link G μ c d := Ilink c d
  constructor
  · change I μ i (fun x ↦ I μ a fun y ↦ I μ b fun z ↦ I μ c fun _ ↦ I μ d fun _ ↦
      conflict G x y * conflict G x z) = _
    simp only [Ic sys,Il,Ir,r]
    ring
  · change I μ i (fun x ↦ I μ a fun y ↦ I μ b fun z ↦ I μ c fun u ↦ I μ d fun v ↦
      conflict G x y * conflict G x z * conflict G u v) = _
    simp only [Il,Ir,hl,r]
    ring

#print axioms marked

lemma bill_four (i : R) (p : R → R → ℝ) (sym : ∀ a b, p a b = p b a)
    {a b c d : R} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Wedge.bill G μ i {a,b,c,d} p =
      p c d * Wedge.moment G μ i {a,b} + p b d * Wedge.moment G μ i {a,c} +
      p b c * Wedge.moment G μ i {a,d} + p a d * Wedge.moment G μ i {b,c} +
      p a c * Wedge.moment G μ i {b,d} + p a b * Wedge.moment G μ i {c,d} := by
  simp [Wedge.bill,erase_insert_of_ne,hab,hac,had,hbc,hbd,hcd,
    sym b a,sym c a,sym d a,sym c b,sym d b,sym d c]
  ring

lemma distinct {i a b c d : R} (hn : #({i,a,b,c,d} : Finset R) = 5) :
    i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hi : i ∉ ({a,b,c,d} : Finset R) := by
    intro h
    rw [insert_eq_of_mem h] at hn
    have := card_insert_le a ({b,c,d} : Finset R)
    have := card_insert_le b ({c,d} : Finset R)
    have := card_insert_le c ({d} : Finset R)
    have := card_singleton d
    omega
  rw [card_insert_of_notMem hi] at hn
  have ha : a ∉ ({b,c,d} : Finset R) := by
    intro h
    rw [insert_eq_of_mem h] at hn
    have := card_insert_le b ({c,d} : Finset R)
    have := card_insert_le c ({d} : Finset R)
    have := card_singleton d
    omega
  rw [card_insert_of_notMem ha] at hn
  have hb : b ∉ ({c,d} : Finset R) := by
    intro h
    rw [insert_eq_of_mem h] at hn
    have := card_insert_le c ({d} : Finset R)
    have := card_singleton d
    omega
  rw [card_insert_of_notMem hb] at hn
  have hc : c ≠ d := by rintro rfl; simp at hn
  simp only [mem_insert,mem_singleton,not_or] at hi ha hb
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,ha.1,ha.2.1,ha.2.2,hb.1,hb.2,hc⟩

def bare (G : SimpleGraph (V L)) (i a b c d : R) (x : Pick L) : ℝ :=
  edge G x i a * edge G x i b +
  edge G x i a * edge G x i c +
  edge G x i a * edge G x i d +
  edge G x i b * edge G x i c +
  edge G x i b * edge G x i d +
  edge G x i c * edge G x i d

lemma bare_centre (sys : IsSystem G μ) {i a b c d : R} (hs : S = {i,a,b,c,d})
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hid : i ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    U μ S (bare G i a b c d) = 4 * Wedge.bill G μ i (S.erase i) (fun _ _ ↦ 1) := by
  subst S
  rw [erase_insert (by simp [hia,hib,hic,hid]),
    bill_four i (fun _ _ ↦ 1) (fun _ _ ↦ rfl) hab hac had hbc hbd hcd]
  have p0 := (marked sys rfl hia hib hic hid hab hac had hbc hbd hcd).1
  have p1 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,a,c,b,d} by ext; simp only [mem_insert,mem_singleton]; tauto) hia hic hib hid hac hab had hbc.symm hcd hbd).1
  have p2 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,a,d,b,c} by ext; simp only [mem_insert,mem_singleton]; tauto) hia hid hib hic had hab hac hbd.symm hcd.symm hbc).1
  have p3 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,b,c,a,d} by ext; simp only [mem_insert,mem_singleton]; tauto) hib hic hia hid hbc hab.symm hbd hac.symm hcd had).1
  have p4 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,b,d,a,c} by ext; simp only [mem_insert,mem_singleton]; tauto) hib hid hia hic hbd hab.symm hbc had.symm hcd.symm hac).1
  have p5 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,c,d,a,b} by ext; simp only [mem_insert,mem_singleton]; tauto) hic hid hia hib hcd hac.symm hbc.symm had.symm hbd.symm hab).1
  unfold bare
  simp only [Uadd,p0,p1,p2,p3,p4,p5,one_mul,mul_add]

def full (G : SimpleGraph (V L)) (i a b c d : R) (x : Pick L) : ℝ :=
  edge G x i a * edge G x i b * edge G x c d +
  edge G x i a * edge G x i c * edge G x b d +
  edge G x i a * edge G x i d * edge G x b c +
  edge G x i b * edge G x i c * edge G x a d +
  edge G x i b * edge G x i d * edge G x a c +
  edge G x i c * edge G x i d * edge G x a b

lemma full_centre (sys : IsSystem G μ) {i a b c d : R} (hs : S = {i,a,b,c,d})
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hid : i ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    U μ S (full G i a b c d) = Wedge.bill G μ i (S.erase i) (link G μ) := by
  subst S
  rw [erase_insert (by simp [hia,hib,hic,hid]),
    bill_four i (link G μ) (fun u v ↦ link_symm u v) hab hac had hbc hbd hcd]
  have p0 := (marked sys rfl hia hib hic hid hab hac had hbc hbd hcd).2
  have p1 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,a,c,b,d} by ext; simp only [mem_insert,mem_singleton]; tauto) hia hic hib hid hac hab had hbc.symm hcd hbd).2
  have p2 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,a,d,b,c} by ext; simp only [mem_insert,mem_singleton]; tauto) hia hid hib hic had hab hac hbd.symm hcd.symm hbc).2
  have p3 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,b,c,a,d} by ext; simp only [mem_insert,mem_singleton]; tauto) hib hic hia hid hbc hab.symm hbd hac.symm hcd had).2
  have p4 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,b,d,a,c} by ext; simp only [mem_insert,mem_singleton]; tauto) hib hid hia hic hbd hab.symm hbc had.symm hcd.symm hac).2
  have p5 := (marked sys (show ({i,a,b,c,d} : Finset R) = {i,c,d,a,b} by ext; simp only [mem_insert,mem_singleton]; tauto) hic hid hia hib hcd hac.symm hbc.symm had.symm hbd.symm hab).2
  unfold full
  simp only [Uadd,p0,p1,p2,p3,p4,p5]

lemma bare_bits (G : SimpleGraph (V L)) (a c d e f : R) (x : Pick L) :
    (w (induced G a c d e f x) : ℝ) =
      bare G a c d e f x +
      bare G c a d e f x +
      bare G d a c e f x +
      bare G e a c d f x +
      bare G f a c d e x := by
  simp only [w,induced,Nat.cast_add,Nat.cast_mul,bit_cast,bare,add_assoc,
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

theorem hw (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    moment (weight μ S) (induced G a c d e f) w =
      4 * (∑ i ∈ S, Wedge.bill G μ i (S.erase i) (fun _ _ ↦ 1)) := by
  obtain ⟨hac,had,hae,haf,hcd,hce,hcf,hde,hdf,hef⟩ := distinct (hs ▸ hn : #({a,c,d,e,f} : Finset R) = 5)
  have sum5 (F : R → ℝ) : ∑ i ∈ S, F i = F a + (F c + (F d + (F e + F f))) := by
    rw [hs,sum_insert (by simp [hac,had,hae,haf]),sum_insert (by simp [hcd,hce,hcf]),
      sum_insert (by simp [hde,hdf]),sum_pair hef]
  have p0 := bare_centre sys hs hac had hae haf hcd hce hcf hde hdf hef
  have p1 := bare_centre sys (show S = {c,a,d,e,f} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) hac.symm hcd hce hcf had hae haf hde hdf hef
  have p2 := bare_centre sys (show S = {d,a,c,e,f} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) had.symm hcd.symm hde hdf hac hae haf hce hcf hef
  have p3 := bare_centre sys (show S = {e,a,c,d,f} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) hae.symm hce.symm hde.symm hef hac had haf hcd hcf hdf
  have p4 := bare_centre sys (show S = {f,a,c,d,e} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) haf.symm hcf.symm hdf.symm hef.symm hac had hae hcd hce hde
  unfold moment
  rw [← as_sum (fun x ↦ (w (induced G a c d e f x) : ℝ)),sum5]
  simp only [bare_bits,Uadd,p0,p1,p2,p3,p4,mul_add,add_assoc]
#check hw
#print axioms hw

lemma full_bits (G : SimpleGraph (V L)) (a c d e f : R) (x : Pick L) :
    (j (induced G a c d e f x) : ℝ) =
      full G a c d e f x +
      full G c a d e f x +
      full G d a c e f x +
      full G e a c d f x +
      full G f a c d e x := by
  simp only [j,induced,Nat.cast_add,Nat.cast_mul,bit_cast,full,add_assoc,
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

theorem hj (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    moment (weight μ S) (induced G a c d e f) j =
      (∑ i ∈ S, Wedge.bill G μ i (S.erase i) (link G μ)) := by
  obtain ⟨hac,had,hae,haf,hcd,hce,hcf,hde,hdf,hef⟩ := distinct (hs ▸ hn : #({a,c,d,e,f} : Finset R) = 5)
  have sum5 (F : R → ℝ) : ∑ i ∈ S, F i = F a + (F c + (F d + (F e + F f))) := by
    rw [hs,sum_insert (by simp [hac,had,hae,haf]),sum_insert (by simp [hcd,hce,hcf]),
      sum_insert (by simp [hde,hdf]),sum_pair hef]
  have p0 := full_centre sys hs hac had hae haf hcd hce hcf hde hdf hef
  have p1 := full_centre sys (show S = {c,a,d,e,f} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) hac.symm hcd hce hcf had hae haf hde hdf hef
  have p2 := full_centre sys (show S = {d,a,c,e,f} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) had.symm hcd.symm hde hdf hac hae haf hce hcf hef
  have p3 := full_centre sys (show S = {e,a,c,d,f} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) hae.symm hce.symm hde.symm hef hac had haf hcd hcf hdf
  have p4 := full_centre sys (show S = {f,a,c,d,e} by rw [hs]; ext; simp only [mem_insert,mem_singleton]; tauto) haf.symm hcf.symm hdf.symm hef.symm hac had hae hcd hce hde
  unfold moment
  rw [← as_sum (fun x ↦ (j (induced G a c d e f x) : ℝ)),sum5]
  simp only [full_bits,Uadd,p0,p1,p2,p3,p4,add_assoc]
#check hj
#print axioms hj

/-- The remaining four inputs suffice for the exact expansion consumed by Wedge.single. -/
theorem expansion (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5)
    (hb : moment (weight μ S) (induced G a c d e f) b = 8 * E (link G μ) S)
    (hm : moment (weight μ S) (induced G a c d e f) m = 2 * Wedge.M (link G μ) S)
    (ht : moment (weight μ S) (induced G a c d e f) s =
      2 * (∑ i ∈ S, Wedge.stars G μ i (S.erase i)))
    (hF : (∑ i ∈ S, ∑ k ∈ S, corr G μ S i k)/2 ≤
      (moment (weight μ S) (induced G a c d e f) w -
       moment (weight μ S) (induced G a c d e f) ℓ)/2) :
    Wedge.Expansion G μ S := by
  have h := Survivors.of_moments sys a c d e f hs hn _ _ _ _ hb hm
    (hw sys a c d e f hs hn) (hj sys a c d e f hs hn) ht hF
  have hc : (∑ i ∈ S, ∑ k ∈ S.erase i, corr G μ S i k) =
      ∑ i ∈ S, ∑ k ∈ S, corr G μ S i k := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_erase_eq_sub hi,(Five.diag i).1,sub_zero]
  unfold Wedge.Expansion
  rw [hc]
  simp only [Wedge.D,Wedge.bill,sub_mul,sum_sub_distrib,sub_div] at h ⊢
  exact h

/-- On the edgeless six-row system the two unnormalised moments vanish. -/
theorem free_case (a c d e f : Fin 6) (A : Finset (Fin 6)) :
    let μ := SixSlack.Boundary.mass
    IsSystem ⊥ μ ∧ moment (weight μ A) (induced ⊥ a c d e f) w = 0 ∧
      moment (weight μ A) (induced ⊥ a c d e f) j = 0 := by
  refine ⟨(SixSlack.Boundary.free a).1, ?_, ?_⟩
  all_goals
    have hz (x : Pick SixSlack.Boundary.Lab) (i k : Fin 6) : edge ⊥ x i k = 0 := by
      unfold edge
      cases x i <;> cases x k <;> simp [Option.elim,conflict]
    simp [moment,induced,bit,hz,w,j]

#check expansion
#print axioms expansion
#print axioms free_case
end WedgeMom
