import Finish

/-!
# Equality in the comparison of six numbers

If the sum of the reciprocals attains its bound, some sum over all but one of the numbers attains
its bound as well. This determines the total deficit.
-/

noncomputable section
namespace Six
open Finset

section
variable {R : Type*} [DecidableEq R]

/-- If every sum had room, one number could be made smaller. -/
theorem tight {A : Finset R} {L Z : R → ℝ} {D B : ℝ} (hA : 2 ≤ A.card)
    (cert : Safe A L D B) (lo : ∀ i ∈ A, L i ≤ Z i)
    (hs : ∀ i ∈ A, D ≤ (∑ j ∈ A, Z j) - Z i) (eq : (∑ i ∈ A, 1 / Z i) = B) :
    ∃ i ∈ A, (∑ j ∈ A, Z j) - Z i = D := by
  by_contra! h
  have hs' (i) (hi : i ∈ A) : D < (∑ j ∈ A, Z j) - Z i := lt_of_le_of_ne (hs i hi) (h i hi).symm
  by_cases hk : ∃ k ∈ A, L k < Z k
  · obtain ⟨k,hk,hlt⟩ := hk
    obtain ⟨s,hsA,hmin⟩ := exists_min_image A (fun i ↦ (∑ j ∈ A, Z j) - Z i) ⟨k,hk⟩
    obtain ⟨ε,hε,h1,h2⟩ : ∃ ε > 0, ε ≤ Z k - L k ∧ ε ≤ (∑ j ∈ A, Z j) - Z s - D :=
      ⟨min (Z k - L k) ((∑ j ∈ A, Z j) - Z s - D),
        lt_min (by linarith) (by linarith [hs' s hsA]),min_le_left _ _,min_le_right _ _⟩
    let W := Function.update Z k (Z k - ε)
    have wk : W k = Z k - ε := Function.update_self ..
    have wn (i) (hi : i ≠ k) : W i = Z i := Function.update_of_ne hi ..
    have sumW : ∑ j ∈ A, W j = (∑ j ∈ A, Z j) - ε := by
      rw [← add_sum_erase _ _ hk,← add_sum_erase A Z hk,wk,
        sum_congr rfl fun i hi ↦ wn i (ne_of_mem_erase hi)]
      ring
    have hW := reciprocal (Z := W) hA cert (fun i hi ↦ by
      by_cases he : i = k
      · subst i; rw [wk]; linarith
      · rw [wn i he]; exact lo i hi) (fun i hi ↦ by
      rw [sumW]
      by_cases he : i = k
      · subst i; rw [wk]; linarith [hs k hk]
      · rw [wn i he]; linarith [hmin i hi])
    have hlt' : ∑ i ∈ A, 1 / Z i < ∑ i ∈ A, 1 / W i := by
      have hp : 0 < W k := by rw [wk]; linarith [cert.1 k hk]
      refine sum_lt_sum (fun i hi ↦ ?_) ⟨k,hk,one_div_lt_one_div_of_lt hp (by rw [wk]; linarith)⟩
      by_cases he : i = k
      · subst i; exact (one_div_lt_one_div_of_lt hp (by rw [wk]; linarith)).le
      · rw [wn i he]
    linarith
  · push Not at hk
    have he (i) (hi : i ∈ A) : Z i = L i := le_antisymm (hk i hi) (lo i hi)
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have hj' : j ∈ A.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
    have split (f : R → ℝ) : ∑ x ∈ A, f x = f i + (f j + ∑ x ∈ (A.erase i).erase j, f x) := by
      rw [add_sum_erase _ _ hj',add_sum_erase _ _ hi]
    have sub : (A.erase i).erase j ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨hd,hb⟩ := cert.2 _ sub 2 le_rfl (by
      rw [card_erase_of_mem hj',card_erase_of_mem hi]; omega)
    have hZ0 : ∑ x ∈ (A.erase i).erase j, Z x = ∑ x ∈ (A.erase i).erase j, L x :=
      sum_congr rfl fun x hx ↦ he x (sub hx)
    have hZ (f : ℝ → ℝ) : ∑ x ∈ (A.erase i).erase j, f (Z x) =
        ∑ x ∈ (A.erase i).erase j, f (L x) := sum_congr rfl fun x hx ↦ by rw [he x (sub hx)]
    have hi' := hs' i hi
    have hj'' := hs' j hj
    rw [split Z,hZ0] at hi' hj''
    rw [split (fun x ↦ 1 / Z x),hZ (fun z ↦ 1 / z),he i hi,he j hj] at eq
    simp only [he i hi,he j hj] at hi' hj''
    have a := one_div_lt_one_div_of_lt hd (show _ < L i by linarith)
    have b := one_div_lt_one_div_of_lt hd (show _ < L j by linarith)
    have c : ((2:ℕ):ℝ) * (((2:ℕ):ℝ)-1) / (D - ∑ x ∈ (A.erase i).erase j, L x) =
        2 * (1 / (D - ∑ x ∈ (A.erase i).erase j, L x)) := by push_cast; ring
    rw [c] at hb
    linarith

variable {U P : Finset R} {o : R} {t A : ℝ}

theorem highTight {Z : R → ℝ} (hu : U.card = 6) (ho : o ∈ U)
    (ht : 1/2 ≤ t) (ht' : t ≤ 1) (hz : 4-2*t ≤ Z o)
    (lo : ∀ i ∈ U.erase o, 4+4*t ≤ Z i)
    (hs : ∀ i ∈ U.erase o, 22+18*t ≤ ∑ j ∈ (U.erase o).erase i, Z j)
    (eq : ∑ i ∈ U, 1/Z i = 1) :
    Z o = 4-2*t ∧ ∃ i ∈ U.erase o, ∑ j ∈ (U.erase o).erase i, Z j = 22+18*t := by
  have hc : (U.erase o).card = 5 := by rw [card_erase_of_mem ho,hu]
  have cert := large o hc ht ht'
  have hs' (i) (hi : i ∈ U.erase o) : 22+18*t ≤ (∑ j ∈ U.erase o, Z j) - Z i := by
    rw [← sum_erase_eq_sub hi]; exact hs i hi
  have h := reciprocal (by omega) cert lo hs'
  have hp : 0 < 4-2*t := by linarith
  have h1 := one_div_le_one_div_of_le hp hz
  rw [← add_sum_erase _ _ ho] at eq
  constructor
  · have h2 : 1/(4-2*t) ≤ 1/Z o := by linarith
    exact le_antisymm ((one_div_le_one_div hp (hp.trans_le hz)).mp h2) hz
  · obtain ⟨i,hi,he⟩ := tight (by omega) cert lo hs' (by linarith)
    exact ⟨i,hi,by rw [sum_erase_eq_sub hi]; exact he⟩
end

variable {R : Type*} [Fintype R] [DecidableEq R]
variable {Z x : R → ℝ} {e : R → R → ℝ} {δ : ℝ}

/-- What equality says about the deletion counts: there is no deficit, or one row is free and the
others have no deficit. In both cases one of the bounds for several deletions is attained. -/
theorem Counts.equality (h : Counts Z x e δ) (eq : ∑ i, 1/Z i = 1) :
    (δ = 0 ∧ ∃ i j k l r : R, i ≠ j ∧ k ≠ l ∧
      ∑ s ∈ univ.erase r, Z s = 30+2*((τ (e i j))^2-(τ (e k l))^2)) ∨
    (δ = 1 ∧ ∃ o i : R, i ≠ o ∧ x o = 2 ∧ Z o = 2 ∧
      ∑ s ∈ (univ.erase o).erase i, Z s = 40) := by
  have hu : (univ : Finset R).card = 6 := by rw [card_univ,h.six]
  obtain ⟨o,t,ht,hx,hx',hd,hy⟩ := h.largest
  rcases le_total t (1/2) with hl|hl
  · left
    obtain ⟨P,i,j,k,l,hij,hkl,hp,ha,ha',he,lo⟩ := h.lowData ht hl hd hx hx' hy
    have hsum (r : R) := h.lowSum ht hl hd hx' hij ha' r
    obtain ⟨r,hr,hrt⟩ := tight (by omega) (small o hu hp ht hl ha ha' he) lo
      (fun r _ ↦ by rw [← sum_erase_eq_sub (mem_univ r)]; exact (hsum r).1) eq
    rw [← sum_erase_eq_sub hr] at hrt
    have h0 := (hsum r).2 hrt
    have hxz (s : R) : x s = 0 := by
      have := single_le_sum (f := x) (fun u _ ↦ h.nn u) (mem_univ s)
      rw [h.total] at this
      exact le_antisymm (by linarith) (h.nn s)
    have hρ (a b : R) : ρ x e δ a b = τ (e a b) := by simp [ρ,τ,hxz,h0]
    refine ⟨h0,i,j,k,l,r,hij,hkl,?_⟩
    rw [hrt,hρ,hρ]
    linarith
  · right
    have he := hx' (by linarith)
    have ht1 : t ≤ 1 := by linarith [h.cap o]
    obtain ⟨hz,lo,hs⟩ := h.highData hl ht1 hd he
    obtain ⟨hz',i,hi,hi'⟩ := highTight hu (mem_univ o) hl ht1 hz lo (fun i hi ↦ (hs i hi).1) eq
    obtain ⟨t1,d1⟩ := (hs i hi).2 hi'
    exact ⟨d1,o,i,(mem_erase.mp hi).1,by linarith,by linarith,by linarith⟩
end Six
#print axioms Six.Counts.equality
