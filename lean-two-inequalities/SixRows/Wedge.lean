import Base
noncomputable section
namespace Wedge
open Finset Five TwoInequalities
open scoped Classical
set_option linter.unusedSectionVars false
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ} {S : Finset R}

def moment (G : SimpleGraph (V L)) (m : V L → ℝ) (i : R) (A : Finset R) :=
  I m i fun x ↦ ∏ j ∈ A, r G m x j

/-- B consists of the four rows other than the centre. Indices a,b are unused. -/
def bill (G : SimpleGraph (V L)) (m : V L → ℝ) (i : R) (B : Finset R)
    (p : R → R → ℝ) :=
  (∑ a ∈ B, ∑ b ∈ B.erase a, p a b * moment G m i ((B.erase a).erase b)) / 2

def stars (G : SimpleGraph (V L)) (m : V L → ℝ) (i : R) (B : Finset R) :=
  ∑ a ∈ B, moment G m i (B.erase a)

def D (G : SimpleGraph (V L)) (m : V L → ℝ) (S : Finset R) :=
  ∑ i ∈ S, (bill G m i (S.erase i) (fun a b ↦ 1-link G m a b) -
    stars G m i (S.erase i))

lemma swap (B : Finset R) (f : R → R → ℝ) :
    (∑ a ∈ B, ∑ b ∈ B.erase a, f a b) = ∑ b ∈ B, ∑ a ∈ B.erase b, f a b := by
  calc
    _ = ∑ a ∈ B, ((∑ b ∈ B, f a b) - f a a) :=
      sum_congr rfl fun a ha ↦ by rw [sum_erase_eq_sub ha]
    _ = ∑ b ∈ B, ((∑ a ∈ B, f a b) - f b b) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_comm]
    _ = _ := sum_congr rfl fun b hb ↦ by rw [sum_erase_eq_sub hb]

lemma extend (sys : IsSystem G m) (i : R) (B : Finset R) {a b : R}
    (ha : a ∈ B) (hb : b ∈ B.erase a) :
    moment G m i (B.erase a) + moment G m i (B.erase b) ≤
      moment G m i ((B.erase a).erase b) := by
  have ha' : a ∈ B.erase b := mem_erase.mpr ⟨(ne_of_mem_erase hb).symm,ha⟩
  unfold moment
  rw [← Iadd]
  apply Imono sys
  intro z
  let x : V L := ⟨i,z⟩
  have h := deg1 sys {a,b} x
  rw [deg, sum_pair (ne_of_mem_erase hb).symm] at h
  change (∏ j ∈ B.erase a, r G m x j) + (∏ j ∈ B.erase b, r G m x j) ≤ _
  rw [← mul_prod_erase _ _ hb, ← mul_prod_erase _ _ ha', (show (B.erase b).erase a = (B.erase a).erase b from erase_right_comm),
    ← add_mul]
  exact mul_le_of_le_one_left (prod_nonneg fun j _ ↦ r0 sys x j) (by linarith)

/-- A general price rule. Each star receives at least one unit, and each
wedge can fund both extensions together. -/
theorem redistribute (sys : IsSystem G m) (i : R) (B : Finset R)
    (p : R → R → ℝ) (pn : ∀ a b, 0 ≤ p a b) (ps : ∀ a b, p a b = p b a)
    (cover : ∀ a ∈ B, 1 ≤ ∑ b ∈ B.erase a, p a b) :
    stars G m i B ≤ bill G m i B p := by
  let t (a : R) := moment G m i (B.erase a)
  have pay : stars G m i B ≤ ∑ a ∈ B, ∑ b ∈ B.erase a, p a b * t a := by
    refine sum_le_sum fun a ha ↦ ?_
    rw [← sum_mul]
    apply le_mul_of_one_le_left _ (cover a ha)
    exact sum_nonneg fun _ _ ↦ mul_nonneg (sys.nonneg _) (prod_nonneg fun _ _ ↦ r0 sys _ _)
  have rev : (∑ a ∈ B, ∑ b ∈ B.erase a, p a b * t b) =
      ∑ a ∈ B, ∑ b ∈ B.erase a, p a b * t a := by
    rw [swap B (fun a b ↦ p a b * t b)]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [ps b a]
  have h : (∑ a ∈ B, ∑ b ∈ B.erase a, (p a b * t a + p a b * t b)) ≤
      ∑ a ∈ B, ∑ b ∈ B.erase a, p a b * moment G m i ((B.erase a).erase b) := by
    refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (extend sys i B ha hb) (pn a b)
  simp only [sum_add_distrib] at h
  rw [rev] at h
  unfold bill
  linarith

lemma clipped (sys : IsSystem G m) (i : R) (B : Finset R) (hc : B.card = 4) :
    stars G m i B ≤ bill G m i B (fun a b ↦ max 0 (1-link G m a b)) := by
  apply redistribute sys i B _ (fun _ _ ↦ le_max_left _ _)
    (fun a b ↦ by rw [link_symm a b])
  intro a ha
  refine le_trans ?_ (sum_le_sum (s := B.erase a) fun b _ ↦ le_max_right 0 (1-link G m a b))
  rw [sum_sub_distrib, sum_const, card_erase_of_mem ha, hc]
  have h := d2 sys (B.erase a) a
  unfold d at h
  norm_num
  linarith
#print axioms redistribute
#print axioms clipped

lemma half (sys : IsSystem G m) (i : R) {A : Finset R} (h : A.card = 2) :
    moment G m i A ≤ 1/2 := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
  calc
    _ ≤ I m i (fun _ ↦ 1/4) := by
      apply Imono sys
      intro z
      let x : V L := ⟨i,z⟩
      have h := deg1 sys {a,b} x
      rw [deg, sum_pair hab] at h
      rw [prod_pair hab]
      change r G m x a * r G m x b ≤ 1/4
      have hn := add_nonneg (r0 sys x a) (r0 sys x b)
      nlinarith [sq_nonneg (r G m x a - r G m x b), mul_self_le_mul_self hn h]
    _ = _ := by rw [Ic sys]; norm_num

def excess (e : ℝ) := max 0 (e-1)

lemma centre (sys : IsSystem G m) (i : R) (B : Finset R) (hc : B.card = 4) :
    stars G m i B ≤ bill G m i B (fun a b ↦ 1-link G m a b) +
      (∑ a ∈ B, ∑ b ∈ B.erase a, excess (link G m a b)) / 4 := by
  apply (clipped sys i B hc).trans
  unfold bill
  have h : (∑ a ∈ B, ∑ b ∈ B.erase a,
      max 0 (1-link G m a b) * moment G m i ((B.erase a).erase b)) ≤
      ∑ a ∈ B, ∑ b ∈ B.erase a,
        ((1-link G m a b) * moment G m i ((B.erase a).erase b) +
          excess (link G m a b) * (1/2)) := by
    refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
    have ht := half sys i (A := (B.erase a).erase b) (by
      rw [card_erase_of_mem hb, card_erase_of_mem ha, hc])
    have he : max 0 (1-link G m a b) = 1-link G m a b + excess (link G m a b) := by
      unfold excess
      rcases le_total (link G m a b) 1 with hl|hl
      · rw [max_eq_right (by linarith : 0 ≤ 1-link G m a b),
          max_eq_left (by linarith : link G m a b-1 ≤ 0), add_zero]
      · rw [max_eq_left (by linarith : 1-link G m a b ≤ 0),
          max_eq_right (by linarith : 0 ≤ link G m a b-1)]; ring
    rw [he,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (le_max_left _ _))
  simp only [sum_add_distrib, ← sum_mul] at h
  linarith

lemma three (h : S.card = 5) (f : R → R → ℝ) :
    (∑ i ∈ S, ∑ a ∈ S.erase i, ∑ b ∈ (S.erase i).erase a, f a b) =
      3 * ∑ a ∈ S, ∑ b ∈ S.erase a, f a b := by
  rw [swap S (fun i a ↦ ∑ b ∈ (S.erase i).erase a, f a b), mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  simp only [show ∀ i, (S.erase i).erase a = (S.erase a).erase i from fun _ ↦ erase_right_comm]
  rw [swap (S.erase a) (fun _ b ↦ f a b), mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [sum_const,card_erase_of_mem hb,card_erase_of_mem ha,h]
  norm_num

theorem cost (sys : IsSystem G m) (h : S.card = 5) :
    -(∑ a ∈ S, ∑ b ∈ S.erase a, max 0 (link G m a b - 1))/2 ≤ 2/3 * D G m S := by
  have hs := sum_le_sum (s := S) fun i hi ↦
    centre sys i (S.erase i) (by rw [card_erase_of_mem hi,h])
  rw [sum_add_distrib, ← sum_div, three h (fun a b ↦ excess (link G m a b))] at hs
  unfold excess at hs
  rw [D, sum_sub_distrib]
  linarith
#print axioms cost
end Wedge
