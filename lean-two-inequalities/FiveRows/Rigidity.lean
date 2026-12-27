module
public import Five
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}

/-- A positive label with partners in two distinct rows forces a strict correction. -/
lemma mixed (sys : IsSystem G m) {u v z : V L}
    (huv : (support G m).Adj u v) (huz : (support G m).Adj u z)
    (hv : v.1 ≠ u.1) (hz : z.1 ≠ u.1) (hvz : v.1 ≠ z.1) (hs : z.1 ∈ S) :
    0 < corr G m S u.1 v.1 := by
  have hm (a : V L) (ha : m a ≠ 0) : 0 < m a := lt_of_le_of_ne (sys.nonneg a) (Ne.symm ha)
  have hc : conflict G u z = 1 := ite_eq_left ⟨hz,huz.1⟩
  have hb : conflict G u v = 1 := ite_eq_left ⟨hv,huv.1⟩
  let A := rest S u.1 v.1
  have hr : 0 < r G m u z.1 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun b ↦ m ⟨z.1,b⟩ * conflict G u ⟨z.1,b⟩)
      (fun b _ ↦ mul_nonneg (sys.nonneg _) (conflict_nonneg _ _)) (mem_univ z.2))
    change 0 < m z * conflict G u z; rw [hc,mul_one]; exact hm z huz.2.2
  have ha : 0 < deg G m A u := hr.trans_le (single_le_sum (fun i _ ↦ r0 sys u i)
    (show z.1 ∈ A from mem_erase.mpr ⟨hvz.symm,mem_erase.mpr ⟨hz,hs⟩⟩))
  let f (a b : V L) := conflict G a b * C (deg G m A a) (deg G m A b)
  have hf (a b : V L) : 0 ≤ f a b := by
    refine mul_nonneg (conflict_nonneg _ _) ?_
    unfold C; linarith [deg0 sys A a,mul_le_of_le_one_left (deg0 sys A b) (deg1 sys A a)]
  have hp : 0 < f u v := by
    unfold f; rw [hb,one_mul]; unfold C
    linarith [mul_le_of_le_one_left (deg0 sys A v) (deg1 sys A u)]
  change 0 < ∑ a, m ⟨u.1,a⟩ * I m v.1 (f ⟨u.1,a⟩)
  refine lt_of_lt_of_le ?_ (single_le_sum (fun a _ ↦ mul_nonneg (sys.nonneg _)
    (sum_nonneg fun b _ ↦ mul_nonneg (sys.nonneg _) (hf ⟨u.1,a⟩ ⟨v.1,b⟩))) (mem_univ u.2))
  refine mul_pos (hm u huv.2.1) ?_
  exact (mul_pos (hm v huv.2.2) hp).trans_le (single_le_sum
    (f := fun b ↦ m ⟨v.1,b⟩ * f u ⟨v.1,b⟩)
    (fun b _ ↦ mul_nonneg (sys.nonneg _) (hf _ _)) (mem_univ v.2))

lemma mixedStrict (sys : IsSystem G m) (hR : Fintype.card R = 5)
    {u v z : V L} (huv : (support G m).Adj u v) (huz : (support G m).Adj u z)
    (hv : v.1 ≠ u.1) (hz : z.1 ≠ u.1) (hvz : v.1 ≠ z.1)
    {k : R} (hku : k ≠ u.1) (hkv : k ≠ v.1) (hkz : k ≠ z.1) :
    4 - 4*t (link G m) k < Z G m k := by
  let A := univ.erase k
  have hn := corr0 sys A
  have hp := mixed sys huv huz hv hz hvz (show z.1 ∈ A from mem_erase.mpr ⟨hkz.symm,mem_univ _⟩)
  have hu : u.1 ∈ A := mem_erase.mpr ⟨hku.symm,mem_univ _⟩
  have hv' : v.1 ∈ A := mem_erase.mpr ⟨hkv.symm,mem_univ _⟩
  have hh : 0 < ∑ i ∈ A, ∑ j ∈ A, corr G m A i j :=
    (hp.trans_le (single_le_sum (fun j _ ↦ hn u.1 j) hv')).trans_le
      (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j) hu)
  obtain ⟨hl,hr⟩ := four sys (card4 hR k)
  rw [Edel link_symm link_self] at hl
  unfold t Z; unfold A at hh; linarith only [hh,hl,hr]

lemma omitFour (hR : Fintype.card R = 5) (i j k l : R) :
    ∃ a : R, a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l := by
  by_contra! h
  have sub : (univ : Finset R) ⊆ {i,j,k,l} := by
    intro a _
    by_cases hi : a = i
    · simp [hi]
    by_cases hj : a = j
    · simp [hj]
    by_cases hk : a = k
    · simp [hk]
    simp [h a hi hj hk]
  have hc := (card_le_card sub).trans card_le_four
  rw [card_univ,hR] at hc; contradiction

lemma saturated (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (hd : δ (link G m) = 0) : ∀ i, x (link G m) i = 0 := by
  have h := sx (e := link G m) hR
  rw [hd,mul_zero] at h
  exact fun i ↦ (sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (d2 sys univ k)).mp h i (mem_univ i)

/-- A strict gain on a marked link if each deletion has weight at most 1/4. -/
lemma rigid (sys : IsSystem G m) (hR : Fintype.card R = 5) (hh : H G m = 1)
    (hd : δ (link G m) = 0) : OnePartnerRow (support G m) := by
  let p (i : R) := 1/Z G m i
  have ht (i : R) : t (link G m) i = 0 := by rw [t,saturated sys hR hd,hd,sub_zero]
  have hp (i : R) : p i ≤ 1/4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [(lower sys hR i).2.1,ht i]
  have hb : Balanced p := ⟨fun i ↦ (one_div_pos.mpr (positive sys hR i)).le,hh,
    fun i j _ ↦ by linarith [hp i,hp j]⟩
  let s (i j : R) := (p i+p j-1/4) * corr G m univ i j
  have paid : Paid G m p s := by
    intro i j
    by_cases hij : i = j
    · subst j; unfold s; rw [(diag i).1,mul_zero,add_zero]; exact pay sys hR hb i i
    obtain ⟨hs,-,hl⟩ := outside hR hb hij
    have hr := retain sys hb (p i+p j) (1/4) (fun k _ ↦ hp k) hs
    have h1 := mul_le_mul_of_nonneg_left (credit sys (mem_univ i) (mem_univ j))
      (show 0 ≤ 1-2*(p i+p j) by linarith [hp i,hp j])
    have h2 := mul_le_mul_of_nonneg_right (show 1-2*(p i+p j) ≤ 1/2 by linarith)
      (loss0 sys univ i j)
    unfold s; linarith only [h1,h2,hr]
  have hn (i j : R) : 0 ≤ s i j := by
    by_cases hij : i = j
    · subst j; unfold s; rw [(diag i).1,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (outside hR hb hij).2.2) (corr0 sys univ i j)
  have he (i : R) : p i * count G m 0 (univ.erase i) = 1 :=
    one_div_mul_cancel (positive sys hR i).ne'
  have hw := withSlack sys hR hb paid
  rw [linkMass_eq,hd,sum_congr rfl fun i _ ↦ he i,sum_const,card_univ,hR] at hw
  norm_num at hw
  intro u v z huv huz hv hz
  by_contra hvz
  obtain ⟨k,hku,hkv,hkz,-⟩ := omitFour hR u.1 v.1 z.1 z.1
  have hk : p k < 1/4 := by
    refine one_div_lt_one_div_of_lt (by norm_num) ?_
    linarith [mixedStrict sys hR huv huz hv hz hvz hku hkv hkz,ht k]
  have hu : 1/4 < p u.1+p v.1 := by
    have hkv' : k ∈ rest univ u.1 v.1 := mem_erase.mpr ⟨hkv,mem_erase.mpr ⟨hku,mem_univ _⟩⟩
    have hc : #(rest univ u.1 v.1) = 3 := by
      unfold rest; rw [card_erase_of_mem (mem_erase.mpr ⟨hv,mem_univ _⟩),card4 hR]
    have hs := sum_le_sum (s := (rest univ u.1 v.1).erase k) fun j _ ↦ hp j
    rw [sum_erase_eq_sub hkv',(outside hR hb hv.symm).1,sum_const,card_erase_of_mem hkv',hc] at hs
    norm_num at hs; linarith
  have hpos : 0 < s u.1 v.1 :=
    mul_pos (sub_pos.mpr hu) (mixed sys huv huz hv hz hvz (mem_univ _))
  have hs : 0 < ∑ i, ∑ j, s i j :=
    (hpos.trans_le (single_le_sum (fun j _ ↦ hn u.1 j) (mem_univ _))).trans_le
      (single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ hn i j) (mem_univ _))
  linarith only [hw,hs]

lemma exception (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (hh : H G m = 1) {i : R} (hi : 1/2 ≤ t (link G m) i) :
    OnePartnerRow (support G m) ∧ x (link G m) i = 2 ∧
      (∀ j, j ≠ i → x (link G m) j = 0) ∧ Z G m i = 2 := by
  obtain ⟨-,ht,hi',hj⟩ := largeCase sys hR hi hh.ge
  have hn (k : R) : 0 ≤ x (link G m) k := sub_nonneg.mpr (d2 sys univ k)
  have he : x (link G m) i ≤ 2 :=
    sub_le_self _ (sum_nonneg fun j _ ↦ link_nonneg sys.nonneg i j)
  have hl := single_le_sum (s := univ) (fun k _ ↦ hn k) (mem_univ i)
  rw [sx hR] at hl
  have hd : δ (link G m) = 1 := by unfold t at ht; linarith
  have hi2 : x (link G m) i = 2 := by unfold t at ht; linarith
  have hout (j : R) (hne : j ≠ i) : x (link G m) j = 0 := by
    have := opposite sys hR hne
    unfold t at this; linarith [hn j]
  refine ⟨?_,hi2,hout,hi'⟩
  intro u v z huv huz hv hz
  by_contra hvz
  obtain ⟨k,hku,hkv,hkz,hki⟩ := omitFour hR u.1 v.1 z.1 i
  have := mixedStrict sys hR huv huz hv hz hvz hku hkv hkz
  rw [t,hout k hki,hd,hj k hki] at this
  norm_num at this
end Five
