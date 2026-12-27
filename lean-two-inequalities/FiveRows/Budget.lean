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

/-- The missing pair integral is bounded by the unrestricted product. -/
lemma credit (sys : IsSystem G m) {i j : R} (hi : i ∈ S) (hj : j ∈ S) :
    c (link G m i j) ≤ corr G m S i j + loss G m S i j := by
  by_cases hij : i = j
  · subst j; simp [link_self,c,(diag (G := G) (m := m) (S := S) i).1,(diag (G := G) (m := m) (S := S) i).2]
  have point (a : L i) (b : L j) :
      let x : V L := ⟨i,a⟩
      let y : V L := ⟨j,b⟩
      conflict G x y - r G m x j * r G m y i ≤
        conflict G x y * C (deg G m (rest S i j) x) (deg G m (rest S i j) y) +
        conflict G x y * ((1-deg G m S x) + (1-deg G m S y)) := by
    intro x y
    have eq (z : V L) : deg G m S z = r G m z i + (r G m z j + deg G m (rest S i j) z) := by
      unfold deg rest
      rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij,hj⟩)]
    have ex := eq x
    have ey := eq y
    rw [show r G m x i = 0 from self_r x, zero_add] at ex
    rw [show r G m y j = 0 from self_r y, zero_add] at ey
    by_cases h : j ≠ i ∧ G.Adj x y
    · rw [show conflict G x y = 1 from ite_eq_left h]
      have h1 := mul_nonneg (deg0 sys (rest S i j) x) (sub_nonneg.mpr (deg1 sys S y))
      have h2 := mul_nonneg (sub_nonneg.mpr (deg1 sys S x))
        (sub_nonneg.mpr (show r G m y i ≤ 1 by linarith [deg0 sys (rest S i j) y,deg1 sys S y]))
      rw [ey] at h1; rw [ex] at h2
      rw [ex,ey]; unfold C
      linarith only [h1,h2]
    · rw [show conflict G x y = 0 from ite_eq_right h]
      linarith [mul_nonneg (r0 sys x j) (r0 sys y i)]
  have he : I m i (fun x ↦ I m j (conflict G x)) = link G m i j := Ilink i j
  have hh : I m i (fun x ↦ I m j (fun y ↦ conflict G x y - r G m x j * r G m y i)) ≤
      I m i (fun x ↦ I m j (fun y ↦ conflict G x y * C (deg G m (rest S i j) x) (deg G m (rest S i j) y) +
        conflict G x y * ((1-deg G m S x) + (1-deg G m S y)))) :=
    Imono sys i fun a ↦ Imono sys j (point a)
  simp only [Isub,Iadd,Il,Ir,Ilink,he,link_symm j i] at hh
  unfold c corr loss J; rw [sq]; exact hh

def side (G : SimpleGraph (V L)) (m : V L → ℝ) (S : Finset R) (i j : R) :=
  I m i fun x ↦ r G m x j * (1-deg G m S x)
lemma loss_eq (S : Finset R) (i j : R) :
    loss G m S i j = side G m S i j + side G m S j i := by
  simp only [loss,J,mul_add,Iadd]
  congr 1
  · simp only [Ir,side,r]
  · rw [Icomm]; unfold side r; congr 1; funext y; rw [← Ir]; congr 1; funext x; rw [conflict_symm]

lemma loss_bound (sys : IsSystem G m) (S : Finset R) :
    (∑ i ∈ S, ∑ j ∈ S, loss G m S i j) ≤
      2 * ∑ i ∈ S, (d (link G m) S i - (d (link G m) S i)^2/2) := by
  simp only [loss_eq,sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ side G m S j i),← two_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) zero_le_two
  let t := d (link G m) S i
  have hh : I m i (fun x ↦ deg G m S x * (1-deg G m S x)) ≤
      I m i (fun x ↦ deg G m S x * (1-t) + t^2/4) :=
    Imono sys i fun a ↦ by nlinarith [sq_nonneg (deg G m S ⟨i,a⟩ - t/2)]
  unfold side
  rw [← Isum]
  simp only [← sum_mul]
  rw [Iadd i (fun x ↦ deg G m S x * (1-t)) (fun _ ↦ t^2/4),Ir,Ideg,Ic sys] at hh
  refine hh.trans ?_
  unfold t; exact le_of_eq (by ring)

structure Balanced (p : R → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  pair : ∀ i j, i ≠ j → p i + p j ≤ 1/2

variable {p : R → ℝ}
lemma Balanced.third (hp : Balanced p) (hR : Fintype.card R = 5) (i : R) : p i ≤ 1/3 := by
  have h := sum_le_sum (s := univ.erase i) fun j hj ↦ hp.pair j i (ne_of_mem_erase hj)
  rw [sum_add_distrib,sum_erase_eq_sub (mem_univ i),hp.norm,sum_const,sum_const,
    card_erase_of_mem (mem_univ i),card_univ,hR] at h
  norm_num at h; linarith

lemma outside (hR : Fintype.card R = 5) (hp : Balanced p) {i j : R} (hij : i ≠ j) :
    (∑ k ∈ rest univ i j, p k) = 1 - (p i+p j) ∧
    (∀ k ∈ rest univ i j, p k ≤ p i+p j) ∧ 1/4 ≤ p i+p j := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
  have hs : ∑ k ∈ rest univ i j, p k = 1 - (p i+p j) := by
    unfold rest; rw [sum_erase_eq_sub hj,sum_erase_eq_sub (mem_univ i),hp.norm]; ring
  have hc : #(rest univ i j) = 3 := by
    unfold rest; rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,hR]
  have hk (k : R) (h : k ∈ rest univ i j) : p k ≤ p i+p j := by
    have hh := sum_le_sum (s := (rest univ i j).erase k) fun t ht ↦ hp.pair t k (ne_of_mem_erase ht)
    rw [sum_add_distrib,sum_erase_eq_sub h,hs,sum_const,sum_const,card_erase_of_mem h,hc] at hh
    norm_num at hh; linarith
  refine ⟨hs,hk,?_⟩
  have hh := sum_le_sum hk
  rw [hs,sum_const,hc] at hh; norm_num at hh; linarith

/-- A deletion loses at most r_k(x) (1-B) + r_k(y). Summing those
losses over k gives exactly A+B-AB. -/
lemma survive (sys : IsSystem G m) (hp : Balanced p) (u v : ℝ)
    (hu : ∀ k ∈ S, p k ≤ v) (hs : ∑ k ∈ S, p k = 1-u) (x y : V L) :
    (1-u-v) * C (deg G m S x) (deg G m S y) ≤
      ∑ k ∈ S, p k * C (deg G m (S.erase k) x) (deg G m (S.erase k) y) := by
  let A := deg G m S x
  let B := deg G m S y
  have h (k : R) (hk : k ∈ S) :
      p k * C A B - v*(r G m x k * (1-B) + r G m y k) ≤
      p k * C (deg G m (S.erase k) x) (deg G m (S.erase k) y) := by
    have hx : deg G m (S.erase k) x = A - r G m x k := sum_erase_eq_sub hk
    have hy : deg G m (S.erase k) y = B - r G m y k := sum_erase_eq_sub hk
    have h1 := mul_le_mul_of_nonneg_right (hu k hk)
      (add_nonneg (mul_nonneg (r0 sys x k) (sub_nonneg.mpr (show B ≤ 1 from deg1 sys S y))) (r0 sys y k))
    have h2 := mul_nonneg (hp.nn k) (mul_nonneg (deg0 sys (S.erase k) x) (r0 sys y k))
    rw [hx] at h2; rw [hx,hy]; unfold C
    linarith only [h1,h2]
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_sub_distrib,← sum_mul,hs,← mul_sum,sum_add_distrib,← sum_mul]
  change (1-u-v)*C A B ≤ (1-u)*C A B - v*(A*(1-B)+B)
  unfold C; exact le_of_eq (by ring)

lemma retain (sys : IsSystem G m) (hp : Balanced p) {i j : R} (u v : ℝ)
    (hu : ∀ k ∈ rest univ i j, p k ≤ v) (hs : ∑ k ∈ rest univ i j, p k = 1-u) :
    (1-u-v) * corr G m univ i j ≤
      ∑ k ∈ rest univ i j, p k * corr G m (univ.erase k) i j := by
    have eq (k : R) : rest (univ.erase k) i j = (rest univ i j).erase k := by
      ext; simp [rest]; tauto
    have h := Jmono sys i j
      (f := fun x y ↦ (1-u-v) * C (deg G m (rest univ i j) x) (deg G m (rest univ i j) y))
      (g := fun x y ↦ ∑ k ∈ rest univ i j, p k *
        C (deg G m ((rest univ i j).erase k) x) (deg G m ((rest univ i j).erase k) y))
      (fun a b ↦ survive sys hp u v hu hs ⟨i,a⟩ ⟨j,b⟩)
    simp only [J,mul_sum,mul_left_comm (conflict G _ _) (1-u-v),
      mul_left_comm (conflict G _ _) (p _),Isum,Il] at h
    simp only [corr,J,eq]; exact h

theorem pay (sys : IsSystem G m) (hR : Fintype.card R = 5) (hp : Balanced p) (i j : R) :
    (1-2*(p i+p j)) * c (link G m i j) - loss G m univ i j / 2 ≤
      ∑ k ∈ rest univ i j, p k * corr G m (univ.erase k) i j := by
  by_cases hij : i = j
  · subst j; simp [link_self,c,(diag (G := G) (m := m) (S := univ) i).2,
      show ∀ S, corr G m S i i = 0 from fun S ↦ (diag i).1]
  obtain ⟨hs,hu,hl⟩ := outside hR hp hij
  let u := p i + p j
  have hh := retain sys hp u u hu hs
  rw [show 1-u-u = 1-2*u by ring] at hh
  have h1 := mul_le_mul_of_nonneg_left (credit sys (mem_univ i) (mem_univ j))
    (show 0 ≤ 1-2*u by unfold u; linarith [hp.pair i j hij])
  have h2 := mul_le_mul_of_nonneg_right (show 1-2*u ≤ 1/2 by unfold u; linarith)
    (loss0 sys univ i j)
  change (1-2*u)*_ - _ ≤ _
  linarith only [h1,h2,hh]

/-- Interchange marked link and deleted row. -/
lemma interchange (F : R → R → R → ℝ) :
    (∑ k, ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k, F k i j) =
    ∑ i, ∑ j, ∑ k ∈ rest univ i j, F k i j := by
  have er (s : Finset R) (k : R) (f : R → ℝ) :
      ∑ i ∈ s.erase k, f i = ∑ i ∈ s, if i ≠ k then f i else 0 := by
    rw [← sum_filter,filter_ne']
  have push (P : Prop) [Decidable P] (f : R → ℝ) :
      (if P then ∑ j, f j else 0) = ∑ j, if P then f j else 0 := by by_cases h : P <;> simp [h]
  simp only [rest,er,push]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi,hj,Ne.symm]
end Five
