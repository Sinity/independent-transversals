import Check
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Six
open Finset
variable {R : Type*} [DecidableEq R]

/-- The suffix in the dual proof, chosen without sorting. -/
lemma balance (A : Finset R) (hA : 2 ≤ A.card) (w : R → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i) :
    ∃ S ⊆ A, 2 ≤ S.card ∧ ∃ q : ℝ, (∑ i ∈ S, w i) = (S.card-1:ℝ)*q ∧
      (∀ i ∈ S, w i ≤ q) ∧ (∀ i ∈ A \ S, q ≤ w i) := by
  let f (S : Finset R) := (∑ i ∈ S, w i) / (S.card-1:ℝ)
  obtain ⟨S,hs,hmin⟩ := exists_min_image (A.powerset.filter fun S ↦ 2 ≤ S.card) f
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hA⟩⟩
  obtain ⟨hsub,hc⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsub
  have hn : (2:ℝ) ≤ S.card := by exact_mod_cast hc
  have he : (∑ i ∈ S, w i) = (S.card-1:ℝ)*f S := by
    unfold f
    rw [← mul_div_assoc, mul_comm ((S.card:ℝ)-1), mul_div_cancel_right₀ _ (show (S.card:ℝ)-1 ≠ 0 by linarith)]
  refine ⟨S,sub,hc,f S,he,?_,?_⟩
  · intro i hi
    by_cases h : S.card = 2
    · have hle := single_le_sum (f := w) (fun j hj ↦ hw j (sub hj)) hi
      rw [h] at he
      norm_num at he
      linarith
    have hh := hmin (S.erase i) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans sub), by rw [card_erase_of_mem hi]; omega⟩)
    change f S ≤ (∑ j ∈ S.erase i, w j) / ((S.erase i).card-1:ℝ) at hh
    rw [sum_erase_eq_sub hi,card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one] at hh
    have h3 : (3:ℝ) ≤ S.card := by exact_mod_cast (show 3 ≤ S.card by omega)
    have := (le_div_iff₀ (by linarith : (0:ℝ) < S.card-1-1)).mp hh
    linarith
  · intro i hi
    obtain ⟨ha,hn'⟩ := mem_sdiff.mp hi
    have hh := hmin (insert i S) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset ha sub), by rw [card_insert_of_notMem hn']; omega⟩)
    change f S ≤ (∑ j ∈ insert i S, w j) / ((insert i S).card-1:ℝ) at hh
    rw [sum_insert hn',card_insert_of_notMem hn',Nat.cast_add,Nat.cast_one] at hh
    have := (le_div_iff₀ (by linarith : (0:ℝ) < S.card+1-1)).mp hh
    linarith

/-- T indexes entries fixed at their floors. The other n entries share the residual. -/
def Safe (A : Finset R) (L : R → ℝ) (D B : ℝ) : Prop :=
  (∀ i ∈ A, 0 < L i) ∧ ∀ T ⊆ A, ∀ n : ℕ, 2 ≤ n → n + T.card = A.card →
    0 < D - ∑ i ∈ T, L i ∧
    (∑ i ∈ T, 1 / L i) + n * (n-1:ℝ) / (D - ∑ i ∈ T, L i) ≤ B

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/x + (1/x)^2 * (x-y) ≤ 1/y := by
  field_simp
  nlinarith [sq_nonneg (x-y)]

/-- Linearize each reciprocal at its actual value. The constraints omitting i ∈ S
receive multipliers q-w i. The remaining rows use their individual floors
with multipliers w i-q. No compactness or sorted order is needed. -/
theorem reciprocal {A : Finset R} {L Z : R → ℝ} {D B : ℝ} (hA : 2 ≤ A.card)
    (cert : Safe A L D B) (lo : ∀ i ∈ A, L i ≤ Z i)
    (hs : ∀ i ∈ A, D ≤ (∑ j ∈ A, Z j) - Z i) :
    (∑ i ∈ A, 1 / Z i) ≤ B := by
  let w (i : R) := (1 / Z i)^2
  obtain ⟨S,sub,hc,q,he,hin,hout⟩ := balance A hA w (fun _ _ ↦ sq_nonneg _)
  let T := A \ S
  have ht : T ⊆ A := sdiff_subset
  have ec : S.card + T.card = A.card := by
    unfold T
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  obtain ⟨hd,hb⟩ := cert.2 T ht _ hc ec
  have hn : (2:ℝ) ≤ S.card := by exact_mod_cast hc
  let y := (D - ∑ i ∈ T, L i) / (S.card-1:ℝ)
  have hy : 0 < y := div_pos hd (by linarith)
  have ey : (S.card-1:ℝ)*y = D - ∑ i ∈ T, L i := by
    unfold y
    rw [← mul_div_assoc, mul_comm ((S.card:ℝ)-1), mul_div_cancel_right₀ _ (show (S.card:ℝ)-1 ≠ 0 by linarith)]
  have hz (i) (hi : i ∈ A) := (cert.1 i hi).trans_le (lo i hi)
  have htang := sum_le_sum (s := T) (fun i hi ↦
    show 1/Z i + q*(Z i-L i) ≤ 1/L i from
      (add_le_add_right (mul_le_mul_of_nonneg_right (hout i hi)
        (sub_nonneg.mpr (lo i (ht hi)))) _).trans (tangent (hz i (ht hi)) (cert.1 i (ht hi))))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at htang
  have stang := sum_le_sum (s := S) (fun i hi ↦
    show 1/Z i + (w i*Z i - w i*y) ≤ 1/y from by
      rw [← mul_sub]; exact tangent (hz i (sub hi)) hy)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,he,sum_const,nsmul_eq_mul] at stang
  have key := sum_le_sum (s := S) (fun i hi ↦
    mul_le_mul_of_nonneg_right (hs i (sub hi)) (sub_nonneg.mpr (hin i hi)))
  simp only [sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,
    nsmul_eq_mul,he] at key
  have split (f : R → ℝ) : ∑ i ∈ A, f i = (∑ i ∈ S, f i) + ∑ i ∈ T, f i :=
    by rw [add_comm]; exact (sum_sdiff sub).symm
  rw [split Z, sum_congr (s₁ := S) rfl (fun i _ ↦ mul_comm (Z i) (w i))] at key
  rw [split (fun i ↦ 1 / Z i)]
  have frac : (S.card:ℝ)*(1/y) = S.card * (S.card-1:ℝ) / (D - ∑ i ∈ T, L i) := by
    unfold y
    rw [div_div_eq_mul_div,one_mul,mul_div_assoc]
  rw [frac] at stang
  linarith only [key,stang,htang,hb,congrArg (fun x : ℝ ↦ q*x) ey]

def mix (p x y : ℝ) := (1-p)*x+p*y

lemma mix_le {p x y u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    mix p x y ≤ mix p u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx (by linarith)) (mul_le_mul_of_nonneg_left hy hp)

lemma mix_pos {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < mix p x y := by
  have := mix_le hp hp' (min_le_left x y) (min_le_right x y)
  unfold mix at *
  linarith [lt_min hx hy]

lemma mix_inv {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    1 / mix p x y ≤ mix p (1/x) (1/y) := by
  have h := mix_pos hp hp' hx hy
  refine le_trans ?_ (mix_le hp hp' (tangent h hx) (tangent h hy))
  apply le_of_eq
  generalize 1 / mix p x y = a
  unfold mix
  ring

omit [DecidableEq R] in
lemma blend {A : Finset R} {L M N : R → ℝ} {D E F B C G p : ℝ}
    (a : Safe A L D B) (b : Safe A M E C) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : ∀ i ∈ A, N i = mix p (L i) (M i)) (hd : F = mix p D E)
    (hb : mix p B C ≤ G) : Safe A N F G := by
  refine ⟨fun i hi ↦ (hl i hi).symm ▸ mix_pos hp hp' (a.1 i hi) (b.1 i hi),?_⟩
  intro T ht n hn he
  obtain ⟨hx,ha⟩ := a.2 T ht n hn he
  obtain ⟨hy,hb'⟩ := b.2 T ht n hn he
  have hd' : F - ∑ i ∈ T, N i = mix p (D - ∑ i ∈ T, L i) (E - ∑ i ∈ T, M i) := by
    rw [hd,sum_congr rfl (fun i hi ↦ hl i (ht hi))]
    simp only [mix,sum_add_distrib,← mul_sum]
    ring
  rw [hd']
  refine ⟨mix_pos hp hp' hx hy, le_trans ?_ ((mix_le hp hp' ha hb').trans hb)⟩
  have h₁ := sum_le_sum (s := T) (fun i hi ↦
    show 1/N i ≤ mix p (1/L i) (1/M i) by
      rw [hl i (ht hi)]; exact mix_inv hp hp' (a.1 i (ht hi)) (b.1 i (ht hi)))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := mul_le_mul_of_nonneg_left (mix_inv hp hp' hx hy)
    (show (0:ℝ) ≤ n*(n-1:ℝ) from mul_nonneg (by positivity) (by linarith))
  simp only [mix,sum_add_distrib,← mul_sum,div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
