import Weight.FinalInputs

/-! # Charging the surviving rows to all original buckets

The linear contribution and the sum of squares are taken on the entire
row type in both branches. In the dominant case the mean estimate is
allowed to spend even the errors at absent secondary rows.
-/

open Finset Neutral
open scoped Classical
noncomputable section

namespace Weight.Final
open FreeProduct

variable {R : Type*} [Fintype R] {u ε b : R → ℝ} {A : Finset R}
  {a p q X z : ℝ}

def charge (q : ℝ) (u ε : R → ℝ) : ℝ :=
  4/10 * (∑ i, u i * ε i) + q*(1-∑ i, (u i)^2)

theorem bucket_le (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i ≤ 1) (i : R) : u i ≤ 1 :=
  (single_le_sum (fun j _ => hu j) (mem_univ i)).trans hs

theorem charge_nonneg (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i ≤ 1)
    (he : ∀ i, 0 ≤ ε i) (hq : 0 ≤ q) : 0 ≤ charge q u ε := by
  have h : ∑ i, (u i)^2 ≤ 1 := (sum_le_sum fun i _ =>
    pow_le_of_le_one (hu i) (bucket_le hu hs i) two_ne_zero).trans hs
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hu i) (he i)))
    (mul_nonneg hq (sub_nonneg.mpr h))

private theorem sum_bound {c : ℝ} (hc : 0 ≤ c) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ i, u i ≤ 1) (he : ∀ i, 0 ≤ ε i) (hq : 0 ≤ q) (hX : 0 ≤ X) :
    ∑ i ∈ A, u i*(X+c*(4/10*ε i+q*(1-u i))) ≤ X+c*charge q u ε := by
  calc
    _ ≤ ∑ i, u i*(X+c*(4/10*ε i+q*(1-u i))) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => ?_
      have hv := sub_nonneg.mpr (bucket_le hu hs i)
      have := he i
      exact mul_nonneg (hu i) (add_nonneg hX (mul_nonneg hc
        (add_nonneg (by positivity) (mul_nonneg hq hv))))
    _ = X*(∑ i, u i)+c*(4/10*(∑ i, u i*ε i) + q*((∑ i, u i)-∑ i, (u i)^2)) := by
      rw [← sum_sub_distrib]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      exact add_le_add (mul_le_of_le_one_right hX hs)
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (sub_le_sub hs le_rfl) hq)) hc)

variable {L : R → Type*} [∀ i, Fintype (L i)] {H : SimpleGraph (Σ i, L i)}
  {N : Set (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

/-- The floor step uses the full load bound, with no division by a bucket. -/
theorem floor_step (B : Bounds z) (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hs : ∑ i, mark N μ i ≤ 1) (hr : ∀ i ∈ A, Row H N μ z A b i)
    {l M h : ℝ} (hc : FloorCase l M h) (hb : ∀ i ∈ A, l ≤ b i) :
    h ≤ avoidance H N μ z A := by
  have hu := mark_nonneg hm N
  have hM : 0 ≤ M := by rcases hc with h|h|h|h <;> rw [h.2.1] <;> norm_num
  apply (B.exp_floor hc).trans
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (FreeProduct.diffuse hm hz hr)
  calc
    _ ≤ ∑ i ∈ A, mark N μ i * M := sum_le_sum fun i hi =>
      B.price_floor hc (hu i) (bucket_le hu hs i) (hb i hi)
    _ ≤ M := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hM ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun i _ _ => hu i)).trans hs)

theorem charge_step (B : Bounds z) (hm : ∀ x, 0 ≤ μ x) (hz : 0 < z)
    (hs : ∑ i, mark N μ i ≤ 1) (hr : ∀ i ∈ A, Row H N μ z A b i)
    (he : ∀ i, 0 ≤ ε i ∧ ε i ≤ 2*(137/100))
    (hb : ∀ i ∈ A, Child z p (mark N μ i) (b i) (ε i))
    (hc : Budget a p q X) (ha : 0 ≤ a) (hrec : a = 1-1/(1+z+p)) :
    f z a (avoidance H N μ z A) ≤ charge q (mark N μ) ε := by
  let u := mark N μ
  have hu : ∀ i, 0 ≤ u i := mark_nonneg hm N
  have hq : 0 ≤ q := by rcases hc with h|h <;> rw [h.2.2.1] <;> norm_num
  have hX : 0 ≤ X := by rcases hc with h|h <;> rw [h.2.2.2] <;> norm_num
  by_cases hd : ∀ i ∈ A, u i ≤ 55/100
  · refine B.diffuse hc ha (charge_nonneg hu hs (fun j => (he j).1) hq)
      ?_ (FreeProduct.diffuse hm hz hr)
    refine le_trans (sum_le_sum fun i hi =>
      B.price_diffuse hc ha (hb i hi) (hu i) (hd i hi)) ?_
    exact sum_bound (by positivity) hu hs (fun j => (he j).1) hq hX
  push Not at hd
  obtain ⟨i, hi, hi'⟩ := hd
  let J := univ.erase i
  have hv : ∑ j ∈ J, u j ≤ 1-u i := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ i)]
    exact hs
  have hsmall (j : R) (hj : j ≠ i) : u j ≤ 45/100 := by
    have := single_le_sum (s := J) (f := u) (fun k _ => hu k)
      (mem_erase.mpr ⟨hj, mem_univ j⟩)
    linarith
  let E := ∑ j ∈ J, u j * ε j
  let K := ∑ j ∈ J, (u j)^2
  have hK : 0 ≤ K := sum_nonneg fun _ _ => sq_nonneg _
  have hK' : K ≤ (1-u i)^2 := (sum_sq_le_sq_sum_of_nonneg (s := J) (f := u)
    fun j _ => hu j).trans (pow_le_pow_left₀ (sum_nonneg fun j _ => hu j) hv 2)
  have hE : 0 ≤ E := sum_nonneg fun j _ => mul_nonneg (hu j) (he j).1
  have hE' : E ≤ 2*(137/100)*(1-u i) := by
    calc
      _ ≤ ∑ j ∈ J, u j * (2*(137/100)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j).2 (hu j)
      _ ≤ _ := by rw [← sum_mul, mul_comm]; gcongr
  have hM : ∑ j ∈ A.erase i, price z (u j) (b j) ≤ 136/100*(1-u i)+95/100*E := by
    calc
      _ ≤ ∑ j ∈ A.erase i, u j*(136/100+95/100*ε j) :=
        sum_le_sum fun j hj => B.price_secondary (hb j (mem_erase.mp hj).2)
          (hu j) (hsmall j (mem_erase.mp hj).1)
      _ ≤ ∑ j ∈ J, u j*(136/100+95/100*ε j) := by
        refine sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ A)) ?_
        intro j _ _
        have := (he j).1
        exact mul_nonneg (hu j) (by positivity)
      _ = 136/100*(∑ j ∈ J, u j)+95/100*E := by
        rw [mul_sum, show E = ∑ j ∈ J, u j * ε j from rfl, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by gcongr
  have hprod := FreeProduct.dominant hm hz hr hi hM (by norm_num : (0:ℝ) ≤ 4603/1000)
    hs (fun j hj => B.log_saving (hu j) (hsmall j hj))
  refine (B.dominant hc ha (hb i hi) hrec hi'.le (bucket_le hu hs i) hK hK' hE hE'
    hprod).trans_eq ?_
  unfold charge
  rw [← add_sum_erase univ (fun j => mark N μ j * ε j) (mem_univ i),
    ← add_sum_erase univ (fun j => (mark N μ j)^2) (mem_univ i), ← sub_sub]

end Weight.Final
