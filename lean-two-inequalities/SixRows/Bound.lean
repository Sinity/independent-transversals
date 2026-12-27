import Six
noncomputable section
namespace Six
open Finset
variable {R : Type*} [DecidableEq R] {U P : Finset R} {o : R} {t A : ℝ}

lemma large (o : R) (hu : U.card = 5) (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    Safe U (fun _ ↦ 4+4*t) (22+18*t) (1-1/(4-2*t)) := by
  have hp : 0 ≤ 2*t-1 := by linarith
  have hp' : 2*t-1 ≤ 1 := by linarith
  apply blend (corner o hu (show (∅ : Finset R).card ≤ 0 by simp) high0)
    (corner o hu (show (∅ : Finset R).card ≤ 0 by simp) high1) hp hp'
  · intro i _
    simp [shape,mix]
    ring
  · unfold mix; ring
  · have h := mix_inv hp hp' (show (0:ℝ) < 3 by norm_num) (show (0:ℝ) < 2 by norm_num)
    rw [show mix (2*t-1) 3 2 = 4-2*t by unfold mix; ring] at h
    unfold mix at *
    linarith

lemma fiveSum {δ X H Z : ℝ} (_ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : t ≤ δ)
    (hx : X ≤ 4*δ) (hx' : X ≤ 4*δ^2) (ha : A ≤ 1)
    (hh : 0 ≤ H) (hh' : 2*A-4*(1-t)*δ ≤ H)
    (hz : 30+9*δ+13/5*δ^2-3/2*X+H ≤ Z) : 30+2*A+5*t ≤ Z := by
  rcases le_total δ 1 with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h),
      mul_nonneg _ht (sub_nonneg.mpr hd),sq_nonneg t]
  · nlinarith

lemma fourSum {δ X β Z : ℝ} (ht : 1/2 ≤ t) (hd : t ≤ δ)
    (hx : X ≤ 2*(δ^2+t^2)) (hb : β ≤ δ-t)
    (hz : 24+14*δ-(6+2*δ)*β+4*δ^2-X/2 ≤ Z) : 22+18*t ≤ Z := by
  nlinarith [mul_nonneg (show 0 ≤ δ by linarith) (sub_nonneg.mpr hb),
    mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hd),sq_nonneg (1-t),
    sq_nonneg (δ-t)]

lemma fiveSum_eq {δ X H : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hd : t ≤ δ)
    (hx : X ≤ 4*δ) (hx' : X ≤ 4*δ^2) (ha : A ≤ 1)
    (hh : 0 ≤ H) (hh' : 2*A-4*(1-t)*δ ≤ H)
    (hz : 30+9*δ+13/5*δ^2-3/2*X+H ≤ 30+2*A+5*t) : δ = 0 := by
  rcases le_total δ 1 with h|h
  · have hs : 0 ≤ δ - t := by linarith
    have key : 8/5*(δ-t) + 3/5*t^2 ≤ 0 := by
      nlinarith [mul_nonneg hs (sub_nonneg.mpr h),mul_nonneg ht hs]
    have h1 : t^2 ≤ 0 := by linarith
    have h2 : t = 0 := by simpa using le_antisymm h1 (sq_nonneg t)
    rw [h2] at key hs
    linarith
  · nlinarith

lemma fourSum_eq {δ X β : ℝ} (ht : 1/2 ≤ t) (hd : t ≤ δ)
    (hx : X ≤ 2*(δ^2+t^2)) (hb : β ≤ δ-t)
    (hz : 24+14*δ-(6+2*δ)*β+4*δ^2-X/2 ≤ 22+18*t) : t = 1 ∧ δ = 1 := by
  have key : 2*(1-t)^2 + 8*(δ-t) ≤ 0 := by
    nlinarith [mul_nonneg (show 0 ≤ δ by linarith) (sub_nonneg.mpr hb),
      mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hd),sq_nonneg (δ-t)]
  have h1 : (1-t)^2 ≤ 0 := by linarith
  have h2 : 1-t = 0 := by simpa using le_antisymm h1 (sq_nonneg (1-t))
  constructor <;> nlinarith

def Result (U : Finset R) (Z : R → ℝ) :=
  (∀ i ∈ U, 0 < Z i) ∧ (∑ i ∈ U, 1/Z i) ≤ 1

theorem lowBranch {Z : R → ℝ} (hu : U.card = 6) (hp : P.card ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (ha : 0 ≤ A) (ha' : A ≤ 1)
    (he : o ∈ P → A ≤ (1-t)^2)
    (lo : ∀ i ∈ U, 5+t+(if i ∈ P then -A else A)-(if i = o then 4*t else 0) ≤ Z i)
    (hs : ∀ i ∈ U, 30+2*A+5*t ≤ ∑ j ∈ U.erase i, Z j) : Result U Z := by
  have cert := small o hu hp ht ht' ha ha' he
  exact ⟨fun i hi ↦ (cert.1 i hi).trans_le (lo i hi),
    reciprocal (by omega) cert lo (fun i hi ↦ by rw [← sum_erase_eq_sub hi]; exact hs i hi)⟩

theorem highBranch {Z : R → ℝ} (hu : U.card = 6) (ho : o ∈ U)
    (ht : 1/2 ≤ t) (ht' : t ≤ 1) (hz : 4-2*t ≤ Z o)
    (lo : ∀ i ∈ U.erase o, 4+4*t ≤ Z i)
    (hs : ∀ i ∈ U.erase o, 22+18*t ≤ ∑ j ∈ (U.erase o).erase i, Z j) : Result U Z := by
  have hc : (U.erase o).card = 5 := by rw [card_erase_of_mem ho,hu]
  have cert := large o hc ht ht'
  have h := reciprocal (by omega) cert lo (fun i hi ↦ by
    rw [← sum_erase_eq_sub hi]; exact hs i hi)
  constructor
  · intro i hi
    by_cases he : i = o
    · subst i; linarith
    · linarith [lo i (mem_erase.mpr ⟨he,hi⟩)]
  · rw [sum_erase_eq_sub ho] at h
    linarith [one_div_le_one_div_of_le (by linarith : 0 < 4-2*t) hz]
