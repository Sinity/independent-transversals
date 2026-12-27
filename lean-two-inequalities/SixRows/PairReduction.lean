import Single
import Equality
import FreeLabel.Restrict
import FreeLabel.Split
import TwoInequalities.EqualitySystems

/-!
# A pair of rows with link mass 2

Such a pair has no conflicts with the other rows. If one of its rows is removed, the other one is
free. The deletion counts of the remaining rows do not change, and the two reciprocals of the pair
become one. So equality for six rows gives equality for five.
-/

noncomputable section
namespace SixEq
open Finset Five TwoInequalities
open FreeLabel hiding count
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ}

lemma link_of_adj (sys : IsSystem G m) {u v : V L} (h : (support G m).Adj u v) (hne : v.1 ≠ u.1) :
    link G m u.1 v.1 ≠ 0 :=
  link_ne_zero sys.nonneg ((sys.nonneg _).lt_of_ne' h.2.1) ((sys.nonneg _).lt_of_ne' h.2.2) hne h.1

/-- Rows without links between them are independent. -/
lemma count_union (sys : IsSystem G m) {A B : Finset R} (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, link G m a b = 0) :
    count G m 0 (A ∪ B) = count G m 0 A * count G m 0 B := by
  have ht := total_union (G := support G m) (m := m) (z := 0) hd (fun r hr s hs a b hadj ↦
    link_of_adj sys hadj.symm (fun e ↦ disjoint_left.mp hd hr (show r ∈ B from (show s = r from e) ▸ hs)) (h r hr s hs)) fun _ _ ↦ 1
  simp only [count_eq_count]
  rw [← count_support (A := A ∪ B),← count_support (A := A),← count_support (A := B)]
  unfold FreeLabel.count
  rw [ht,mul_comm,← total_const_mul]
  simp

lemma count_one (sys : IsSystem G m) (i : R) : count G m 0 {i} = 2 := by
  rw [count_eq_count,count_eq_of_card_le sys.rows (by simp),matchingSum_singleton]

lemma count_two (sys : IsSystem G m) {i j : R} (hij : i ≠ j) :
    count G m 0 {i,j} = 4 - link G m i j := by
  rw [count_eq_count,count_eq_of_card_le sys.rows card_le_two,matchingSum_pair link_symm hij]
  norm_num

lemma only (sys : IsSystem G m) {i j : R} (h : link G m i j = 2) (k : R) (hk : k ≠ j) :
    link G m i k = 0 := by
  refine onlyLink (link_nonneg sys.nonneg) (le_antisymm ((d2 sys univ i).trans h.ge) ?_) k hk
  exact single_le_sum (fun k _ ↦ link_nonneg sys.nonneg i k) (mem_univ j)

variable {i j : R}

/-- Without links to the other rows of the set, a row doubles the count. -/
lemma free_drop (sys : IsSystem G m) {A : Finset R} (hi : i ∈ A)
    (h : ∀ k ∈ A.erase i, link G m i k = 0) :
    count G m 0 A = 2 * count G m 0 (A.erase i) := by
  have he : {i} ∪ A.erase i = A := by rw [← insert_eq,insert_erase hi]
  have hc := count_union sys (A := {i}) (B := A.erase i) (by simp) (by simpa using h)
  rw [he,count_one sys] at hc
  exact hc

/-- One row of the pair can be left out if the other one stays. -/
lemma pair_drop (sys : IsSystem G m) (hij : i ≠ j) (h : link G m i j = 2) {A : Finset R}
    (hi : i ∈ A) (hj : j ∈ A) : count G m 0 A = count G m 0 (A.erase j) := by
  have h' : link G m j i = 2 := (link_symm j i).trans h
  have hj' : j ∈ A.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hi' : i ∈ A.erase j := mem_erase.mpr ⟨hij,hi⟩
  have he : ({i,j} : Finset R) ∪ (A.erase i).erase j = A := by
    rw [insert_union,← insert_eq,insert_erase hj',insert_erase hi]
  have hc := count_union sys (A := {i,j}) (B := (A.erase i).erase j)
    (by rw [disjoint_left]; grind) (by
      intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha
      simp only [mem_erase] at hb
      rcases ha with rfl|rfl
      · exact only sys h b hb.1
      · exact only sys h' b hb.2.1)
  rw [he,count_two sys hij,h] at hc
  rw [hc,free_drop sys hi' fun k hk ↦ only sys h k (mem_erase.mp (mem_erase.mp hk).2).1,
    erase_right_comm]
  norm_num

section Sub
variable {A : Finset R}

abbrev Sub (L : R → Type*) (A : Finset R) (r : {r // r ∈ A}) := L r

lemma sub_system (sys : IsSystem G m) :
    IsSystem (L := Sub L A) (G.comap (FreeLabel.inner L A)) (m ∘ FreeLabel.inner L A) := by
  refine ⟨fun v ↦ sys.nonneg _,fun r ↦ sys.rows r,fun v ↦ ?_⟩
  rw [← sum_conflict]
  exact (sum_conflict_inner sys.nonneg v).trans (sys.load _)

lemma sub_count (_ : DecidableEq {r // r ∈ A}) (k : {r // r ∈ A}) :
    count (L := Sub L A) (G.comap (FreeLabel.inner L A)) (m ∘ FreeLabel.inner L A) 0 (univ.erase k) =
      count G m 0 (A.erase k) := by
  rw [count_eq_count,count_eq_count]
  refine (count_map (G := G) (m := m) (z := 0) (A := A) _).symm.trans ?_
  congr 1
  ext r
  simp [and_comm]

lemma sub_link (a b : {r // r ∈ A}) :
    link (L := Sub L A) (G.comap (FreeLabel.inner L A)) (m ∘ FreeLabel.inner L A) a b = link G m a b := by
  have h : (b ≠ a) ↔ (b : R) ≠ a := not_congr Subtype.ext_iff
  simp only [link,conflict,FreeLabel.inner,h,SimpleGraph.comap_adj,Function.comp_apply]

lemma sub_sum (a : {r // r ∈ A}) :
    d (link (L := Sub L A) (G.comap (FreeLabel.inner L A)) (m ∘ FreeLabel.inner L A)) univ a = d (link G m) A a := by
  unfold d
  simp only [sub_link]
  exact sum_coe_sort A (link G m a)
end Sub

/-- Equality with a pair: every label has its partners in one row, and there is a link of mass 1. -/
theorem pair_case (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (eq : ∑ r, 1 / count G m 0 (univ.erase r) = 1) (hs : ∀ r, d (link G m) univ r = 2)
    (h : link G m i j = 2) :
    OnePartnerRow (support G m) ∧ ∃ p q, link G m p q = 1 := by
  have hij : i ≠ j := by rintro rfl; rw [link_self] at h; norm_num at h
  have h' : link G m j i = 2 := (link_symm j i).trans h
  let A := univ.erase j
  have hiA : i ∈ A := mem_erase.mpr ⟨hij,mem_univ _⟩
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have five : Fintype.card {r // r ∈ A} = 5 := by
    rw [Fintype.card_coe]; unfold A; rw [card_erase_of_mem (mem_univ j),card_univ,hc]
  have key : ∑ r ∈ A, 1 / count G m 0 (A.erase r) = 1 := by
    refine Eq.trans ?_ eq
    rw [← add_sum_erase univ _ (mem_univ j)]
    change _ = _ + ∑ r ∈ A, _
    rw [← add_sum_erase A _ hiA,← add_sum_erase A _ hiA,← add_assoc]
    congr 1
    · have h1 : count G m 0 (univ.erase j) = 2 * count G m 0 (A.erase i) :=
        free_drop sys hiA fun k hk ↦ only sys h k (mem_erase.mp (mem_erase.mp hk).2).1
      have h2 : count G m 0 (univ.erase i) = 2 * count G m 0 (A.erase i) := by
        rw [free_drop sys hj fun k hk ↦ only sys h' k (mem_erase.mp (mem_erase.mp hk).2).1,
          erase_right_comm]
      rw [h1,h2]
      ring
    · refine sum_congr rfl fun k hk ↦ ?_
      have hk1 := mem_erase.mp hk
      have hk2 := mem_erase.mp hk1.2
      rw [pair_drop (A := univ.erase k) sys hij h (mem_erase.mpr ⟨hk1.1.symm,mem_univ _⟩)
        (mem_erase.mpr ⟨hk2.1.symm,mem_univ _⟩),erase_right_comm]
  have ext := (Five.equality (L := Sub L A) (sub_system sys) five).mp (by
    simp only [sub_count]
    exact (sum_coe_sort A fun r ↦ 1 / count G m 0 (A.erase r)).trans key)
  unfold Extremal at ext
  rw [linkMass_eq] at ext
  simp only [sub_sum,sub_link] at ext
  have dA (k : R) : d (link G m) A k = 2 - link G m k j := by
    unfold d A
    rw [sum_erase_eq_sub (mem_univ j)]
    exact congrArg (· - _) (hs k)
  obtain ⟨one,ext⟩ := ext
  have le1 : ∀ a ∈ A, ∀ b ∈ A, link G m a b ≤ 1 := by
    rcases ext with ext|⟨-,-,-,ext⟩
    · have := ext ⟨i,hiA⟩
      rw [dA,h] at this
      norm_num at this
    · exact fun a ha b hb ↦ ext ⟨a,ha⟩ ⟨b,hb⟩
  -- The labels of the pair have partners only there.
  have oneR : OnePartnerRow (support G m) := by
    intro u v w huv huw hv hw
    have l1 := link_of_adj sys huv hv
    have l2 := link_of_adj sys huw hw
    by_cases hu : u.1 = j
    · rw [hu] at l1 l2
      rw [not_imp_comm.mp (only sys h' v.1) l1,not_imp_comm.mp (only sys h' w.1) l2]
    have back {x : R} (hx : link G m u.1 x ≠ 0) (e : x = j) : u.1 = i :=
      not_imp_comm.mp (only sys h' u.1) (by rw [link_symm,← e]; exact hx)
    by_cases hvj : v.1 = j
    · rw [back l1 hvj] at l2
      rw [hvj,not_imp_comm.mp (only sys h w.1) l2]
    by_cases hwj : w.1 = j
    · rw [back l2 hwj] at l1
      rw [hwj,not_imp_comm.mp (only sys h v.1) l1]
    have mem {x : R} (hx : x ≠ j) : x ∈ A := mem_erase.mpr ⟨hx,mem_univ _⟩
    exact congrArg Subtype.val (one ⟨⟨u.1,mem hu⟩,u.2⟩ ⟨⟨v.1,mem hvj⟩,v.2⟩ ⟨⟨w.1,mem hwj⟩,w.2⟩
      huv huw (fun e ↦ hv (congrArg Subtype.val e)) (fun e ↦ hw (congrArg Subtype.val e)))
  refine ⟨oneR,?_⟩
  obtain ⟨p,hp⟩ : (A.erase i).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hiA]; unfold A; rw [card_erase_of_mem (mem_univ j),card_univ,hc]; norm_num)
  have hpA := (mem_erase.mp hp).2
  have hp0 : link G m p j = 0 := by
    rw [link_symm]; exact only sys h' p (mem_erase.mp hp).1
  have hd := dA p
  rw [hp0,sub_zero] at hd
  obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero (s := A) (f := link G m p)
    (by change d (link G m) A p ≠ 0; rw [hd]; norm_num)
  refine ⟨p,q,?_⟩
  rcases (links_of_equality oneR sys.nonneg sys.rows sys.load (fun b ↦ Or.inr (hs b)) p q).1 with e|e|e
  · exact absurd e hne
  · exact e
  · linarith [le1 p hpA q hq]
#print axioms pair_case
end SixEq
