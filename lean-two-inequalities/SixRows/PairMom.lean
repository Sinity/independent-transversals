import Bridge
import Single

noncomputable section
namespace PairMom
open Finset Function TwoInequalities Five Survivors
open FreeLabel hiding count
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {μ : V L → ℝ} {S : Finset R}

/-- A marked edge factors out whenever the observable ignores its endpoints. -/
lemma factorEdge {i j : R} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (F : Pick L → ℝ)
    (hF : ∀ (x : Pick L) (u : L i) (v : L j),
      F (update (update x j (some v)) i (some u)) = F x) :
    U μ S (fun x ↦ edge G x i j * F x) =
      link G μ i j * U μ ((S.erase i).erase j) F := by
  rw [Ustep hi]
  have hj' := mem_erase.mpr ⟨hij.symm,hj⟩
  simp only [Ustep hj',edge,update_self,update_of_ne hij.symm,Option.elim,hF]
  have scale (t : ℝ) : U μ ((S.erase i).erase j) (fun x ↦ t * F x) =
      t * U μ ((S.erase i).erase j) F := by
    simp only [as_sum,mul_sum,mul_left_comm t]
  simp only [scale]
  change I μ i (fun x ↦ I μ j fun y ↦ conflict G x y * U μ ((S.erase i).erase j) F) = _
  rw [← Ilink]
  simp only [Ir,r]

lemma oneEdge (sys : IsSystem G μ) {i j : R} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    U μ S (fun x ↦ edge G x i j) = 2 ^ (#S - 2) * link G μ i j := by
  have h := factorEdge (G := G) (μ := μ) hi hj hij (fun _ ↦ 1) (by intros; rfl)
  simp only [mul_one] at h
  rw [h,as_sum]
  simp only [mul_one,mass sys.rows,card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),
    card_erase_of_mem hi,Nat.sub_sub]
  exact mul_comm _ _

lemma twoEdges (sys : IsSystem G μ) (hn : #S = 5) {i j k l : R}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    U μ S (fun x ↦ edge G x i j * edge G x k l) =
      2 * (link G μ i j * link G μ k l) := by
  rw [factorEdge hi hj hij (fun x ↦ edge G x k l) (by
    intros; simp only [edge,update_of_ne hik.symm,update_of_ne hil.symm,
      update_of_ne hjk.symm,update_of_ne hjl.symm])]
  rw [oneEdge sys (mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,hk⟩⟩)
    (mem_erase.mpr ⟨hjl.symm,mem_erase.mpr ⟨hil.symm,hl⟩⟩) hkl,
    card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi,hn]
  norm_num
  ring

omit [Fintype R] in
private lemma distinct (a c d e f : R) (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
    d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  subst S
  have b1 := card_insert_le e ({f} : Finset R)
  have b2 := card_insert_le d ({e,f} : Finset R)
  have b3 := card_insert_le c ({d,e,f} : Finset R)
  have b4 := card_insert_le a ({c,d,e,f} : Finset R)
  rw [card_singleton] at b1
  have ha : a ∉ ({c,d,e,f} : Finset R) := by
    intro h; rw [insert_eq_of_mem h] at hn; omega
  have hc : c ∉ ({d,e,f} : Finset R) := by
    intro h; have t : #({c,d,e,f} : Finset R) = 4 := by omega
    rw [insert_eq_of_mem h] at t; omega
  have hd : d ∉ ({e,f} : Finset R) := by
    intro h; have t : #({d,e,f} : Finset R) = 3 := by omega
    rw [insert_eq_of_mem h] at t; omega
  have he : e ∉ ({f} : Finset R) := by
    intro h; have t : #({e,f} : Finset R) = 2 := by omega
    rw [insert_eq_of_mem h,card_singleton] at t; omega
  simp only [mem_insert,mem_singleton,not_or] at ha hc hd he
  exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hc.1,hc.2.1,hc.2.2,hd.1,hd.2,he⟩

omit [Fintype R] in
private lemma sum5 (a c d e f : R) (hs : S = {a,c,d,e,f}) (hn : #S = 5)
    (F : R → ℝ) : ∑ i ∈ S, F i = F a + (F c + (F d + (F e + F f))) := by
  obtain ⟨ac,ad,ae,af,cd,ce,cf,de,df,ef⟩ := distinct a c d e f hs hn
  rw [hs,sum_insert (by simp [ac,ad,ae,af]),sum_insert (by simp [cd,ce,cf]),
    sum_insert (by simp [de,df]),sum_pair ef]

private lemma matching (S : Finset R) :
    2 * Wedge.M (link G μ) S = E (link G μ) S ^ 2 +
      (∑ i ∈ S, ∑ j ∈ S, link G μ i j ^ 2)/2 - ∑ i ∈ S, d (link G μ) S i ^ 2 := by
  rw [Wedge.matching link_symm link_self]
  have h (i : R) (hi : i ∈ S) :
      (∑ j ∈ S.erase i, link G μ i j ^ 2) = ∑ j ∈ S, link G μ i j ^ 2 := by
    rw [sum_erase_eq_sub hi,link_self]; norm_num
  rw [sum_congr rfl h]

theorem hb (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    moment (Survivors.weight μ S) (induced G a c d e f) b = 8 * E (link G μ) S := by
  obtain ⟨ac,ad,ae,af,cd,ce,cf,de,df,ef⟩ := distinct a c d e f hs hn
  have ha : a ∈ S := by simp [hs]
  have hc : c ∈ S := by simp [hs]
  have hd : d ∈ S := by simp [hs]
  have he : e ∈ S := by simp [hs]
  have hf : f ∈ S := by simp [hs]
  unfold moment
  rw [← as_sum]
  simp only [b,induced,Nat.cast_add,bit_cast,Uadd]
  simp only [oneEdge sys ha hc ac,
    oneEdge sys ha hd ad,
    oneEdge sys ha he ae,
    oneEdge sys ha hf af,
    oneEdge sys hc hd cd,
    oneEdge sys hc he ce,
    oneEdge sys hc hf cf,
    oneEdge sys hd he de,
    oneEdge sys hd hf df,
    oneEdge sys he hf ef,hn]
  simp only [E,Five.d,sum5 a c d e f hs hn,link_self,
    link_symm c a,link_symm d a,link_symm e a,link_symm f a,link_symm d c,link_symm e c,link_symm f c,link_symm e d,link_symm f d,link_symm f e]
  ring

set_option maxHeartbeats 1500000 in
theorem hm (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) :
    moment (Survivors.weight μ S) (induced G a c d e f) m = 2 * Wedge.M (link G μ) S := by
  obtain ⟨ac,ad,ae,af,cd,ce,cf,de,df,ef⟩ := distinct a c d e f hs hn
  have ha : a ∈ S := by simp [hs]
  have hc : c ∈ S := by simp [hs]
  have hd : d ∈ S := by simp [hs]
  have he : e ∈ S := by simp [hs]
  have hf : f ∈ S := by simp [hs]
  unfold moment
  rw [← as_sum]
  simp only [m,induced,Nat.cast_add,Nat.cast_mul,bit_cast,Uadd]
  simp only [twoEdges sys hn ha hc hd he ac ad ae cd ce de,
    twoEdges sys hn ha hc hd hf ac ad af cd cf df,
    twoEdges sys hn ha hc he hf ac ae af ce cf ef,
    twoEdges sys hn ha hd hc he ad ac ae cd.symm de ce,
    twoEdges sys hn ha hd hc hf ad ac af cd.symm df cf,
    twoEdges sys hn ha hd he hf ad ae af de df ef,
    twoEdges sys hn ha he hc hd ae ac ad ce.symm de.symm cd,
    twoEdges sys hn ha he hc hf ae ac af ce.symm ef cf,
    twoEdges sys hn ha he hd hf ae ad af de.symm ef df,
    twoEdges sys hn ha hf hc hd af ac ad cf.symm df.symm cd,
    twoEdges sys hn ha hf hc he af ac ae cf.symm ef.symm ce,
    twoEdges sys hn ha hf hd he af ad ae df.symm ef.symm de,
    twoEdges sys hn hc hd he hf cd ce cf de df ef,
    twoEdges sys hn hc he hd hf ce cd cf de.symm ef df,
    twoEdges sys hn hc hf hd he cf cd ce df.symm ef.symm de]
  rw [matching]
  simp only [E,Five.d,sum5 a c d e f hs hn,link_self,
    link_symm c a,link_symm d a,link_symm e a,link_symm f a,link_symm d c,link_symm e c,link_symm f c,link_symm e d,link_symm f d,link_symm f e]
  ring

/-- Apply the original bridge with both pair inputs discharged. -/
theorem bridge (sys : IsSystem G μ) (a c d e f : R)
    (hs : S = {a,c,d,e,f}) (hn : #S = 5) (W J T : ℝ)
    (hw : moment (Survivors.weight μ S) (induced G a c d e f) w = 4 * W)
    (hj : moment (Survivors.weight μ S) (induced G a c d e f) j = J)
    (ht : moment (Survivors.weight μ S) (induced G a c d e f) s = 2 * T)
    (hF : (∑ i ∈ S, ∑ k ∈ S, corr G μ S i k)/2 ≤
      (moment (Survivors.weight μ S) (induced G a c d e f) w -
       moment (Survivors.weight μ S) (induced G a c d e f) ℓ)/2) :
    32 - 8 * E (link G μ) S + 2 * Wedge.M (link G μ) S +
      (∑ i ∈ S, ∑ k ∈ S, corr G μ S i k)/2 + (2/3)*(W - J - T) ≤ count G μ 0 S :=
  Survivors.of_moments sys a c d e f hs hn _ W J T
    (hb sys a c d e f hs hn) (hm sys a c d e f hs hn) hw hj ht hF

local instance : DecidableEq (Fin 6) := fun a b ↦ Classical.propDecidable (a = b)

open SixSlack.Boundary in
theorem freeCase :
    let S : Finset (Fin 6) := {0,1,2,3,4}
    let H := induced ⊥ (0 : Fin 6) 1 2 3 4 (L := Lab)
    moment (Survivors.weight SixSlack.Boundary.mass S) H b = 0 ∧
    moment (Survivors.weight SixSlack.Boundary.mass S) H m = 0 := by
  intro S H
  have hn : #S = 5 := by
    unfold S
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  have sys := (Wedge.freeCost 5).1
  unfold H
  rw [hb (S := S) sys 0 1 2 3 4 rfl hn, hm (S := S) sys 0 1 2 3 4 rfl hn]
  simp [Wedge.M,E,Five.d,link,conflict]

#check hb
#check hm
#check bridge
#print axioms hb
#print axioms hm
#print axioms bridge
#print axioms freeCase
end PairMom
