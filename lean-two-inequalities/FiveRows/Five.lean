module
public import Average
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}

def Z (G : SimpleGraph (V L)) (m : V L → ℝ) (i : R) := count G m 0 (univ.erase i)
def H (G : SimpleGraph (V L)) (m : V L → ℝ) := ∑ i, 1 / Z G m i
def t (e : R → R → ℝ) (i : R) := x e i - δ e

lemma opposite (sys : IsSystem G m) (hR : Fintype.card R = 5) {i j : R} (hij : i ≠ j) :
    t (link G m) i + t (link G m) j ≤ 0 := by
  have hn (k : R) : 0 ≤ x (link G m) k := sub_nonneg.mpr (d2 sys univ k)
  have hh := single_le_sum (f := x (link G m)) (fun k _ ↦ hn k)
    (show j ∈ univ.erase i from mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  rw [sum_erase_eq_sub (mem_univ i),sx hR] at hh
  unfold t; linarith

lemma lower (sys : IsSystem G m) (hR : Fintype.card R = 5) (i : R) :
    let a := t (link G m) i
    a ≤ 1 ∧ 4-4*a ≤ Z G m i ∧ 4-3*a/2-a^2/2 ≤ Z G m i ∧
      4-2*a ≤ Z G m i ∧ 2 ≤ Z G m i := by
  intro a
  have hh := bounds sys (card4 hR i)
  have ht : E (link G m) (univ.erase i) - 3 = a := by
    rw [Edel link_symm link_self]; unfold a t; ring
  dsimp only at hh; rw [ht] at hh
  obtain ⟨h1,h2,h3⟩ := hh
  have h4 : 4-2*a ≤ Z G m i := by
    unfold Z
    by_cases h : a ≤ 0
    · linarith
    · linarith [mul_nonneg (le_of_not_ge h) (sub_nonneg.mpr h1)]
  exact ⟨h1,h2,h3,h4,by linarith⟩

lemma positive (sys : IsSystem G m) (hR : Fintype.card R = 5) (i : R) : 0 < Z G m i :=
  lt_of_lt_of_le (by norm_num) (lower sys hR i).2.2.2.2

lemma pairAux {a b u v : ℝ} (ha : a ≤ 1/2) (hab : a+b ≤ 0) (hba : b ≤ a)
    (hu : 4-2*a ≤ u) (_hu' : 4-4*a ≤ u) (hv : 4-4*b ≤ v) :
    1/u + 1/v ≤ 1/2 := by
  by_cases h : a ≤ 0
  · have hh (z : ℝ) (hz : 4 ≤ z) : 1/z ≤ 1/4 :=
      one_div_le_one_div_of_le (by norm_num) hz
    linarith [hh u (by linarith),hh v (by linarith)]
  have hp : 0 < 4-2*a := by linarith
  have hq : 0 < 4+4*a := by linarith
  have hq' : 0 < 1+a := by linarith
  refine (add_le_add (one_div_le_one_div_of_le hp hu)
    (one_div_le_one_div_of_le hq (show 4+4*a ≤ v by linarith))).trans ?_
  field_simp
  nlinarith [mul_nonneg (le_of_not_ge h) (sub_nonneg.mpr ha)]

lemma smallPairs (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (small : ∀ i, t (link G m) i ≤ 1/2) {i j : R} (hij : i ≠ j) :
    1/Z G m i + 1/Z G m j ≤ 1/2 := by
  obtain ⟨-,hi,-,hi',-⟩ := lower sys hR i
  obtain ⟨-,hj,-,hj',-⟩ := lower sys hR j
  rcases le_total (t (link G m) j) (t (link G m) i) with h|h
  · exact pairAux (small i) (opposite sys hR hij) h hi' hi hj
  · rw [add_comm]; exact pairAux (small j) (opposite sys hR hij.symm) h hj' hj hi

lemma smallCase (sys : IsSystem G m) (hR : Fintype.card R = 5)
    (small : ∀ i, t (link G m) i ≤ 1/2) (hh : 1 ≤ H G m) :
    H G m = 1 ∧ δ (link G m) = 0 := by
  have hp : 0 < H G m := by linarith
  let p (i : R) := (1/Z G m i) / H G m
  have hb : Balanced p := by
    refine ⟨fun i ↦ div_nonneg (one_div_pos.mpr (positive sys hR i)).le hp.le,?_,?_⟩
    · unfold p; rw [← sum_div]; exact div_self hp.ne'
    · intro i j hij; unfold p; rw [← add_div,div_le_iff₀ hp]
      linarith [smallPairs sys hR small hij]
  have hw := weighted sys hR hb
  have he (i : R) : p i * count G m 0 (univ.erase i) = 1/H G m := by
    change (1/Z G m i) / H G m * Z G m i = _
    have := positive sys hR i
    field_simp
  rw [linkMass_eq,sum_congr rfl fun i _ ↦ he i,sum_const,card_univ,hR,nsmul_eq_mul] at hw
  push_cast at hw
  have hz := one_div_le_one_div_of_le zero_lt_one hh
  have hd : δ (link G m) = 0 := by nlinarith
  rw [hd] at hw
  have : 1 ≤ 1/H G m := by linarith
  rw [le_div_iff₀ hp] at this
  exact ⟨by linarith,hd⟩

lemma largeCase (sys : IsSystem G m) (hR : Fintype.card R = 5)
    {i : R} (hi : 1/2 ≤ t (link G m) i) (hh : 1 ≤ H G m) :
    H G m = 1 ∧ t (link G m) i = 1 ∧ Z G m i = 2 ∧ ∀ j, j ≠ i → Z G m j = 8 := by
  let a := t (link G m) i
  obtain ⟨h1,-,h3,h4,-⟩ := lower sys hR i
  change a ≤ 1 at h1
  change 1/2 ≤ a at hi
  have hp : 0 < 4-2*a := by linarith
  have hq : 0 < 4+4*a := by linarith
  have hq' : 0 < 1+a := by linarith
  have hu := one_div_le_one_div_of_le hp h4
  have hv (j : R) (hj : j ∈ univ.erase i) : 1/Z G m j ≤ 1/(4+4*a) := by
    refine one_div_le_one_div_of_le hq ?_
    unfold a; linarith [(lower sys hR j).2.1,opposite sys hR (ne_of_mem_erase hj)]
  have hs := sum_le_sum hv
  rw [sum_const,card4 hR i,nsmul_eq_mul] at hs
  push_cast at hs
  have he : H G m = 1/Z G m i + ∑ j ∈ univ.erase i, 1/Z G m j :=
    (add_sum_erase _ _ (mem_univ i)).symm
  have htop : 1/(4-2*a) + 4*(1/(4+4*a)) ≤ 1 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h1)]
  have hu' : 1/Z G m i = 1/(4-2*a) := by linarith only [hu,hh,hs,he,htop]
  have hZ : Z G m i = 4-2*a := by simpa using hu'
  change 4-3*a/2-a^2/2 ≤ Z G m i at h3
  have ha : a = 1 := by nlinarith
  refine ⟨by linarith only [hu,hh,hs,he,htop],ha,by linarith,?_⟩
  intro j hj
  have hzero : (∑ k ∈ univ.erase i, (1/(4+4*a)-1/Z G m k)) = 0 := by
    rw [sum_sub_distrib,sum_const,card4 hR i,nsmul_eq_mul]
    push_cast; linarith only [hu,hh,hs,he,htop]
  have h := (sum_eq_zero_iff_of_nonneg fun k hk ↦ sub_nonneg.mpr (hv k hk)).mp hzero j
    (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have heq : Z G m j = 4+4*a := by simpa using (sub_eq_zero.mp h).symm
  linarith

theorem second (sys : IsSystem G m) (hR : Fintype.card R = 5) : SecondInequality G m := by
  refine ⟨positive sys hR,?_⟩
  change H G m ≤ 1
  rcases le_total (H G m) 1 with h|h
  · exact h
  by_cases hs : ∀ i, t (link G m) i ≤ 1/2
  · exact (smallCase sys hR hs h).1.le
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  exact (largeCase sys hR hi.le h).1.le

#check @weighted
#check @second
#print axioms weighted
#print axioms second
end Five
