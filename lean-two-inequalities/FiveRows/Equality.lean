module
public import Rigidity
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}

/-- Under one-partner support the matching expansion is exact. -/
lemma exactMu (sys : IsSystem G m) (one : OnePartnerRow (support G m)) (h : #S = 4) :
    count G m 0 S = mu (link G m) S := by
  rw [count_eq_count,← count_support,count_eq_matchingSum (one.onePartnerIn _) sys.rows,
    matchingSum_zero,link_support]
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp h
  have sum4 (f : R → ℝ) : ∑ t ∈ ({i,j,k,l} : Finset R), f t = f i + (f j + (f k + f l)) := by
    rw [sum_insert (by simp [hij,hik,hil]),sum_insert (by simp [hjk,hjl]),sum_pair hkl]
  rw [matchingSum_quad link_symm hij hik hil hjk hjl hkl]
  simp only [mu,E,d,sum4,link_self,link_symm j i,link_symm k i,link_symm l i,link_symm k j,
    link_symm l j,link_symm l k]
  ring

lemma exactZ (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (one : OnePartnerRow (support G m)) (k : R) :
    let e := link G m
    Z G m k = 5+9*δ e/2 - (4+δ e)*x e k + x e k^2 + (δ e^2-X e)/2 - w e k +
      charge e k - (∑ i, charge e i)/4 := by
  intro e
  rw [Z,exactMu sys one (card4 hR k),expand hR link_symm link_self]

variable {e : R → R → ℝ}

lemma onlyLink (hn : ∀ i j, 0 ≤ e i j) {i j : R}
    (hi : d e univ i = e i j) (k : R) (hk : k ≠ j) : e i k = 0 := by
  have h : ∑ z ∈ univ.erase j, e i z = 0 := by
    rw [sum_erase_eq_sub (mem_univ j)]; unfold d at hi; rw [hi, sub_self]
  exact (sum_eq_zero_iff_of_nonneg fun z _ ↦ hn i z).mp h k (mem_erase.mpr ⟨hk,mem_univ _⟩)

lemma triangle (sym : ∀ i j, e i j = e j i) (self : ∀ i, e i i = 0)
    (hs : #S = 3) (hd : ∀ i ∈ S, d e S i = 2) :
    ∀ i ∈ S, ∑ j ∈ S, c (e i j) = 0 := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  have sum3 (f : R → ℝ) : ∑ t ∈ ({i,j,k} : Finset R), f t = f i + (f j + f k) := by
    rw [sum_insert (by simp [hij,hik]),sum_pair hjk]
  have hi := hd i (by simp)
  have hj := hd j (by simp)
  have hk := hd k (by simp)
  simp only [d,sum3,self,sym j i,sym k i,sym k j] at hi hj hk
  have a : e i j = 1 := by linarith
  have b : e i k = 1 := by linarith
  have f : e j k = 1 := by linarith
  simp only [forall_mem_insert,mem_singleton,forall_eq,sum3,self,sym j i,sym k i,sym k j,a,b,f]
  norm_num [c]

lemma saturatedCounts (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (one : OnePartnerRow (support G m)) (hs : ∀ i, d (link G m) univ i = 2) :
    (∀ i, Z G m i = 5) ∨ ∃ i j, i ≠ j ∧ Z G m i = 4 ∧ Z G m j = 4 ∧
      ∀ k ∈ rest univ i j, Z G m k = 6 := by
  let e := link G m
  have hx (i : R) : x e i = 0 := sub_eq_zero.mpr (hs i).symm
  have hd : δ e = 0 := by have h := sx (e := e) hR; simp [hx] at h; linarith
  have hz (k : R) : Z G m k = 5 + charge e k - (∑ i, charge e i)/4 := by
    have h := exactZ sys hR one k
    unfold e at *
    simpa [hd,hx,X,w] using h
  by_cases h : ∃ i j, e i j = 2
  · right
    obtain ⟨i,j,hij⟩ := h
    have hji : e j i = 2 := (link_symm _ _).trans hij
    have hne : i ≠ j := by rintro rfl; unfold e at hij; rw [link_self] at hij; norm_num at hij
    have fi := onlyLink (e := e) (link_nonneg sys.nonneg) ((hs i).trans hij.symm)
    have fj := onlyLink (e := e) (link_nonneg sys.nonneg) ((hs j).trans hji.symm)
    have ci : charge e i = -2 := by
      unfold charge; rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk ↦ by simp [fi k hk,c]),hij]; norm_num [c]
    have cj : charge e j = -2 := by
      unfold charge; rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk ↦ by simp [fj k hk,c]),hji]; norm_num [c]
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
    have hc : #(rest univ i j) = 3 := by unfold rest; rw [card_erase_of_mem hj,card4 hR]
    have off (k : R) (hk : k ∈ rest univ i j) : e k i = 0 ∧ e k j = 0 :=
      ⟨(link_symm _ _).trans (fi k (ne_of_mem_erase hk)),
       (link_symm _ _).trans (fj k (ne_of_mem_erase (mem_of_mem_erase hk)))⟩
    have ht (k : R) (hk : k ∈ rest univ i j) : d e (rest univ i j) k = 2 := by
      unfold d rest; rw [sum_erase_eq_sub hj,sum_erase_eq_sub (mem_univ i),
        (off k hk).1,(off k hk).2,sub_zero,sub_zero]; exact hs k
    have ck (k : R) (hk : k ∈ rest univ i j) : charge e k = 0 := by
      have hh := triangle (e := e) link_symm link_self hc ht k hk
      unfold rest at hh
      rw [sum_erase_eq_sub hj,sum_erase_eq_sub (mem_univ i),(off k hk).1,(off k hk).2,
        show c 0 = 0 by norm_num [c],sub_zero,sub_zero] at hh
      exact hh
    have sum : ∑ k, charge e k = -4 := by
      have hh := sum_eq_zero ck
      unfold rest at hh; rw [sum_erase_eq_sub hj,sum_erase_eq_sub (mem_univ i),ci,cj] at hh
      linarith
    refine ⟨i,j,hne,?_,?_,fun k hk ↦ ?_⟩
    · rw [hz,ci,sum]; norm_num
    · rw [hz,cj,sum]; norm_num
    · rw [hz,ck k hk,sum]; norm_num
  · left
    push Not at h
    have hc (i : R) : charge e i = 0 := by
      apply sum_eq_zero
      intro j _
      have ht : e i j = 0 ∨ e i j = 1 ∨ e i j = 2 :=
        (links_of_equality one sys.nonneg sys.rows sys.load (fun b ↦ Or.inr (hs b)) i j).1
      rcases ht with hh|hh|hh
      · norm_num [hh,c]
      · norm_num [hh,c]
      · exact absurd hh (h i j)
    intro k; simp [hz,hc]

lemma isolatedCounts (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (one : OnePartnerRow (support G m)) {i : R} (hi : d (link G m) univ i = 0)
    (hs : ∀ j, j ≠ i → d (link G m) univ j = 2) :
    (Z G m i = 2 ↔ ∀ j k, link G m j k ≤ 1) ∧
    ((∀ j k, link G m j k ≤ 1) → ∀ j, j ≠ i → Z G m j = 8) := by
  let e := link G m
  have hx (j : R) (h : j ≠ i) : x e j = 0 := sub_eq_zero.mpr (hs j h).symm
  have hxi : x e i = 2 := by unfold x e; rw [hi,sub_zero]
  have hd : δ e = 1 := by
    have hh := sx (e := e) hR
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj ↦ hx j hj),hxi] at hh
    linarith
  have hX : X e = 4 := by
    unfold X; rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj ↦ by rw [hx j hj]; norm_num),hxi]
    norm_num
  have he (j : R) : e i j = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ ↦ link_nonneg (G := G) sys.nonneg i k).mp hi j (mem_univ _)
  have hw (j : R) : w e j = 0 := by
    unfold w
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk ↦ by rw [hx k hk,mul_zero]),
      show e j i = 0 from (link_symm _ _).trans (he j),zero_mul]
  have hz (k : R) : Z G m k = 8-5*x e k+x e k^2 + charge e k - (∑ j, charge e j)/4 := by
    rw [exactZ sys hR one k]; change 5+9*δ e/2 - (4+δ e)*x e k + x e k^2 + (δ e^2-X e)/2 - w e k +
      charge e k - (∑ j, charge e j)/4 = _
    rw [hd,hX,hw]; ring
  have disc (j k : R) : e j k = 0 ∨ e j k = 1 ∨ e j k = 2 := by
    refine (links_of_equality one sys.nonneg sys.rows sys.load ?_ j k).1
    intro b; by_cases h : b = i
    · subst b; exact Or.inl hi
    · exact Or.inr (hs b h)
  have hc (j k : R) : c (e j k) ≤ 0 ∧ (c (e j k) = 0 ↔ e j k ≤ 1) := by
    rcases disc j k with h|h|h <;> norm_num [c,h]
  have hz0 (h : ∀ j k, e j k ≤ 1) (j : R) : charge e j = 0 :=
    sum_eq_zero fun k _ ↦ (hc j k).2.mpr (h j k)
  refine ⟨⟨fun h j k ↦ ?_,fun h ↦ ?_⟩,fun h j hj ↦ ?_⟩
  · have ci : charge e i = 0 := by simp [charge,he,c]
    have hm := hz i
    rw [hxi,ci,h] at hm
    have ht : ∑ j, charge e j = 0 := by linarith
    have hj := (sum_eq_zero_iff_of_nonpos fun a _ ↦ sum_nonpos fun b _ ↦ (hc a b).1).mp ht j (mem_univ _)
    exact (hc j k).2.mp ((sum_eq_zero_iff_of_nonpos fun b _ ↦ (hc j b).1).mp hj k (mem_univ _))
  · rw [hz,hxi]; norm_num [hz0 h]
  · rw [hz,hx j hj]; norm_num [hz0 h]

/-- The two saturated possibilities (including a possible isolated pair),
or four saturated rows with unit links and one free row. -/
def Extremal (G : SimpleGraph (V L)) (m : V L → ℝ) :=
  OnePartnerRow (support G m) ∧
  ((∀ i, d (linkMass G m) univ i = 2) ∨
    ∃ i, d (linkMass G m) univ i = 0 ∧ (∀ j, j ≠ i → d (linkMass G m) univ j = 2) ∧
      ∀ j k, linkMass G m j k ≤ 1)

def Vectors (f : R → ℝ) :=
  (∀ i, f i = 5) ∨ (∃ i j, i ≠ j ∧ f i = 4 ∧ f j = 4 ∧ ∀ k ∈ rest univ i j, f k = 6) ∨
    ∃ i, f i = 2 ∧ ∀ j, j ≠ i → f j = 8

theorem necessary (sys : IsSystem G m) (hR : Fintype.card R = 5) (hh : H G m = 1) :
    Extremal G m := by
  unfold Extremal; rw [linkMass_eq]
  by_cases hs : ∀ i, t (link G m) i ≤ 1/2
  · have hd := (smallCase sys hR hs hh.ge).2
    exact ⟨rigid sys hR hh hd, Or.inl (fun i ↦ (sub_eq_zero.mp (saturated sys hR hd i)).symm)⟩
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  obtain ⟨one,ha,hb,hc⟩ := exception sys hR hh hi.le
  have he : d (link G m) univ i = 0 := by unfold x at ha; linarith
  have hd : ∀ j, j ≠ i → d (link G m) univ j = 2 := fun j h ↦ (sub_eq_zero.mp (hb j h)).symm
  exact ⟨one,Or.inr ⟨i,he,hd,(isolatedCounts sys hR one he hd).1.mp hc⟩⟩

theorem vectors (sys : IsSystem G m) (hR : Fintype.card R = 5) (h : Extremal G m) :
    Vectors (Z G m) := by
  unfold Extremal at h; rw [linkMass_eq] at h
  obtain ⟨one,hs|⟨i,hi,hs,hl⟩⟩ := h
  · exact (saturatedCounts sys hR one hs).imp_right Or.inl
  · obtain ⟨a,b⟩ := isolatedCounts sys hR one hi hs
    exact Or.inr (Or.inr ⟨i,a.mpr hl,b hl⟩)

theorem vectors_sum (hR : Fintype.card R = 5) {f : R → ℝ} (h : Vectors f) :
    ∑ i, 1/f i = 1 := by
  rcases h with h|⟨i,j,hij,hi,hj,hk⟩|⟨i,hi,hj⟩
  · norm_num [h,hR]
  · have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj',hi,hj,
      sum_congr rfl fun k h ↦ by rw [hk k h],sum_const,card_erase_of_mem hj',card4 hR]
    norm_num
  · rw [← add_sum_erase _ _ (mem_univ i),hi,
      sum_congr rfl fun j h ↦ by rw [hj j (ne_of_mem_erase h)],sum_const,card4 hR]
    norm_num

theorem equality (sys : IsSystem G m) (hR : Fintype.card R = 5) :
    (∑ i, 1 / count G m 0 (univ.erase i)) = 1 ↔ Extremal G m :=
  ⟨necessary sys hR,fun h ↦ vectors_sum hR (vectors sys hR h)⟩

theorem equality_vectors (sys : IsSystem G m) (hR : Fintype.card R = 5) :
    (∑ i, 1 / count G m 0 (univ.erase i)) = 1 ↔ Vectors (Z G m) :=
  ⟨fun h ↦ vectors sys hR (necessary sys hR h),vectors_sum hR⟩

#check @equality
#print axioms equality
#print axioms equality_vectors
end Five
