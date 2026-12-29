import Activity.Main

/-!
# The worst row above the threshold: the lower bound

`Low z b` says that `b` solves `b = exp (-1 / (z + 2 b))` and lies below the value of long rings. Then every
set of marks of mass at most one is avoided with probability above `b`, in every finite system. Missing
mass is replaced by vacancy weight at the rate `b`.
-/

open Finset Function FreeLabel Neutral NTCoeff
open scoped Classical

namespace Worst

structure Low (z b : ℝ) : Prop where
  z_pos : 0 < z
  pos : 0 < b
  le : b ≤ 431/1000
  sq_lt : b^2 < (1-b)*z
  fix : b * Real.exp (1/(z+2*b)) = 1

section Polynomial

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {z b : ℝ}

/-- The coefficients of the expansion about the neutral weight. -/
noncomputable def term (z b : ℝ) (j : ℕ) : ℝ :=
  (b*(1-b)^j - (-b)^j) * ((1/(z+2*b))^j / (j.factorial : ℝ))

lemma Low.rate_pos (h : Low z b) : 0 < 1/(z+2*b) := by
  have := h.z_pos; have := h.pos; positivity

lemma hasSum_term (h : Low z b) : HasSum (term z b) 0 := by
  have hs (y : ℝ) : HasSum (fun n : ℕ ↦ y^n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have e : b * Real.exp ((1-b)*(1/(z+2*b))) - Real.exp (-b*(1/(z+2*b))) = 0 := by
    rw [show (1-b)*(1/(z+2*b)) = 1/(z+2*b) + -b*(1/(z+2*b)) by ring, Real.exp_add, ← mul_assoc, h.fix]
    ring
  rw [← e]
  convert ((hs ((1-b)*(1/(z+2*b)))).mul_left b).sub (hs (-b*(1/(z+2*b)))) using 1
  funext j
  rw [term, mul_pow, mul_pow]
  ring

lemma term_pos (h : Low z b) {j : ℕ} (hj : 3 ≤ j) : 0 < term z b j := by
  have hb := h.pos
  have hb' := h.le
  refine mul_pos ?_ (by have := h.rate_pos; positivity)
  have h1 : 0 < (1-b)^j := pow_pos (by linarith) j
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_pow, sub_pos]
    obtain ⟨k, rfl⟩ : ∃ k, j = 4+k := ⟨j-4, by obtain ⟨l, rfl⟩ := he; omega⟩
    have h4 : b^3 < (1-b)^4 := by
      calc b^3 ≤ (431/1000)^3 := by gcongr
        _ < (569/1000)^4 := by norm_num
        _ ≤ _ := by gcongr; linarith
    have hk : b^k ≤ (1-b)^k := pow_le_pow_left₀ hb.le (by linarith) k
    calc b^(4+k) = b * (b^3 * b^k) := by ring
      _ < b * ((1-b)^4 * (1-b)^k) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul h4 hk (by positivity) ?_) hb
        exact pow_nonneg (by linarith) 4
      _ = _ := by rw [pow_add]
  · rw [ho.neg_pow]
    have := pow_pos hb j
    nlinarith [mul_pos hb h1]

lemma partial_neg (h : Low z b) {n : ℕ} (hn : 3 ≤ n) : ∑ j ∈ range n, term z b j < 0 := by
  have h1 := sum_le_hasSum (range (n+1)) (fun j hj ↦ (term_pos h (by
    simp only [mem_range] at hj; omega)).le) (hasSum_term h)
  rw [sum_range_succ] at h1
  linarith [term_pos h hn]

lemma head_neg (h : Low z b) : term z b 0 + term z b 1 < 0 := by
  have hz := h.z_pos
  have hb := h.pos
  have := h.sq_lt
  simp only [term, pow_zero, pow_one, Nat.factorial]
  norm_num
  rw [← sub_pos]
  have e : 0 - (b - 1 + (b*(1-b) + b) * (z+2*b)⁻¹) = ((1-b)*z - b^2)/(z+2*b) := by
    field_simp; ring
  rw [e]
  exact div_pos (by linarith) (by positivity)

/-- **The polynomial step.** -/
theorem poly_lt (h : Low z b) (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (hw : ∀ A ⊆ s, 0 < W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ 1/(z+2*b) * W A) :
    b * poly s u W (1-b) < poly s u W (-b) := by
  have hM := h.rate_pos
  set d : ℕ → ℝ := fun j ↦ coeff s u W j * j.factorial / (1/(z+2*b))^j with hdd
  have desc := factorial_descent hu hm (fun A hA ↦ (hw A hA).le) hM hd
  have hanti : Antitone d := antitone_nat_of_succ_le fun j ↦ (desc j).2
  have h0 : 0 < d 0 := by
    simpa [hdd, coeff] using hw ∅ (empty_subset _)
  have h2 : 0 ≤ d 2 := (desc 2).1
  have h20 : d 2 ≤ d 0 := hanti (by norm_num)
  have h10 : d 1 ≤ d 0 := hanti (by norm_num)
  have e : b * poly s u W (1-b) - poly s u W (-b) = ∑ j ∈ range (#s+3), term z b j * d j := by
    rw [poly_eq, poly_eq, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hp : (1/(z+2*b))^j ≠ 0 := (pow_pos hM j).ne'
    simp only [hdd, term]
    generalize (1/(z+2*b))^j = p at hp
    field_simp
  have split (f : ℕ → ℝ) : ∑ j ∈ range (#s+3), f j =
      f 0 + f 1 + f 2 + ∑ j ∈ Ico 3 (#s+3), f j := by
    rw [← sum_range_add_sum_Ico _ (show 3 ≤ #s+3 by omega)]
    simp [sum_range_succ]
  have hT : ∑ j ∈ Ico 3 (#s+3), term z b j * d j ≤ (∑ j ∈ Ico 3 (#s+3), term z b j) * d 2 := by
    rw [sum_mul]
    refine sum_le_sum fun j hj ↦ ?_
    have := (mem_Ico.mp hj).1
    exact mul_le_mul_of_nonneg_left (hanti (by omega)) (term_pos h this).le
  have hneg := partial_neg h (show 3 ≤ #s+3 by omega)
  rw [split] at hneg e
  have h1 : 0 ≤ term z b 1 := by
    have hb := h.pos
    have hb' := h.le
    rw [term]
    refine mul_nonneg ?_ (by positivity)
    nlinarith
  have hh := head_neg h
  set T := ∑ j ∈ Ico 3 (#s+3), term z b j
  have g1 : term z b 1 * d 1 ≤ term z b 1 * d 0 := mul_le_mul_of_nonneg_left h10 h1
  rw [← sub_neg, e]
  rcases le_total (term z b 2 + T) 0 with hs | hs
  · nlinarith [mul_nonneg (neg_nonneg.mpr hs) h2, mul_pos (neg_pos.mpr hh) h0]
  · nlinarith [mul_le_mul_of_nonneg_left h20 hs, mul_pos (neg_pos.mpr hneg) h0]

end Polynomial

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z b : ℝ}

/-- Vacancy weight, with missing mass replaced at the rate `b`. -/
noncomputable def fill (z b : ℝ) (m : (Σ r, L r) → ℝ) (r : R) : ℝ := z + b * (2 - mass m r)

omit [Fintype R] in
lemma fill_pos (h : Low z b) (hm : ∀ r, mass m r ≤ 2) (r : R) : 0 < fill z b m r :=
  add_pos_of_pos_of_nonneg h.z_pos (mul_nonneg h.pos.le (sub_nonneg.mpr (hm r)))

/-- The bound for all marks in the rows `A`. -/
def Good (L : R → Type*) [∀ r, Fintype (L r)] (z b : ℝ) (A : Finset R) : Prop :=
  ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ), Partial G m →
    ∀ S : Set (Σ r, L r), ∑ r, mark S m r ≤ 1 →
      b * FreeLabel.count G m (fill z b m) A < FreeLabel.count G (off S m) (fill z b m) A

/-- Deletion of one row. -/
theorem deletion (h : Low z b) {C : Finset R} {i : R} (hi : i ∈ C) (ih : Good L z b (C.erase i))
    (hP : Partial G m) :
    (z+2*b) * FreeLabel.count G m (fill z b m) (C.erase i) ≤ FreeLabel.count G m (fill z b m) C ∧
    (0 < mass m i →
      (z+2*b) * FreeLabel.count G m (fill z b m) (C.erase i) < FreeLabel.count G m (fill z b m) C) := by
  set K := FreeLabel.count G m (fill z b m) (C.erase i)
  have hav (a : L i) := ih G m hP (nbr G ⟨i, a⟩) (by rw [mark_nbr]; exact hP.load _)
  have e : (z+2*b) * K = fill z b m i * K + ∑ a, m ⟨i, a⟩ * (b * K) := by
    rw [← sum_mul]
    unfold fill mass
    ring
  rw [count_row hi, e]
  refine ⟨add_le_add_right (sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hav a).le (hP.nonneg _)) _, fun hpos ↦ ?_⟩
  obtain ⟨a, -, ha⟩ : ∃ a ∈ univ, 0 < m ⟨i, a⟩ := by
    by_contra hn
    push Not at hn
    exact hpos.not_ge (sum_nonpos hn)
  exact add_lt_add_right (sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hav a).le (hP.nonneg _))
    ⟨a, mem_univ a, mul_lt_mul_of_pos_left (hav a) ha⟩) _

/-- **Avoidance.** Marks of mass at most one are avoided with probability above `b`. -/
theorem avoid (h : Low z b) (A : Finset R) : Good L z b A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    intro G m hP S hS
    set m0 := off S m with hm0
    have h0 : Partial (strip G S) m0 := hP.strip S
    set W : Finset R → ℝ := fun B ↦ FreeLabel.count (strip G S) m0 (fill z b m0) (A \ B) with hW
    have hu0 : ∀ i, 0 ≤ mark S m i := mark_nonneg hP.nonneg S
    have hmass (r : R) : mass m0 r = mass m r - mark S m r := mass_off S m r
    have e1 : FreeLabel.count (strip G S) m (fill z b m) A = poly A (mark S m) W (1-b) := by
      rw [count_isolated, poly, show (fun r ↦ fill z b m r + mark S m r) =
        fun r ↦ fill z b m0 r + (1-b) * mark S m r from funext fun r ↦ by
          simp only [fill, hmass]; ring]
      exact count_add (strip G S) (fill z b m0) (fun r ↦ (1-b) * mark S m r) A m0
    have e0 : FreeLabel.count G (off S m) (fill z b m) A = poly A (mark S m) W (-b) := by
      rw [← count_strip_off, poly, show fill z b m =
        fun r ↦ fill z b m0 r + -b * mark S m r from funext fun r ↦ by
          simp only [fill, hmass]; ring]
      exact count_add (strip G S) (fill z b m0) (fun r ↦ -b * mark S m r) A m0
    have hins (B : Finset R) (i : R) : A \ insert i B = (A \ B).erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hzb : 0 < z+2*b := by have := h.z_pos; have := h.pos; positivity
    have hpoly := poly_lt (s := A) (u := mark S m) (W := W) h (fun i _ ↦ hu0 i)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ ↦ hu0 i).trans hS)
      (fun B _ ↦ count_pos h0.nonneg (fill_pos h h0.rows) _)
      (fun B _ i hi hiB ↦ by
        have hiC := mem_sdiff.mpr ⟨hi, hiB⟩
        simp only [hW, hins]
        rw [one_div_mul_eq_div, le_div_iff₀ hzb, mul_comm]
        exact (deletion h hiC (ih _ (card_lt_card
          ((erase_ssubset hiC).trans_subset sdiff_subset)) _ rfl) h0).1)
    rw [e0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ h.pos.le) hpoly
    rw [← e1]
    exact count_le_strip hP.nonneg (fun r ↦ (fill_pos h hP.rows r).le) S

/-- **One row.** Every row of every finite system is used with probability above `2 b / (1 / t + 2 b)`. -/
theorem lt_occupancy {t : ℝ} (ht : 0 < t) (h : Low (1/t) b) (hG : IsSystem G m) (i : R) :
    2*b/(1/t+2*b) < occupancy G m t i := by
  have hfull (r : R) : mass m r = 2 := hG.rows r
  have hv : fill (1/t) b m = fun _ ↦ 1/t := by
    funext r
    rw [fill, hfull, sub_self, mul_zero, add_zero]
  have hd := (deletion h (mem_univ i) (avoid h _) (isSystem_partial hG)).2 (by rw [hfull]; norm_num)
  rw [hv] at hd
  have hC := count_pos (G := G) hG.nonneg (fun _ : R ↦ one_div_pos.mpr ht) univ
  have hzb : 0 < 1/t+2*b := by have := h.pos; positivity
  rw [occupancy_eq hG.nonneg ht, show 2*b/(1/t+2*b) = 1 - 1/t/(1/t+2*b) by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, div_self hzb.ne'],
      sub_lt_sub_iff_left, div_lt_div_iff₀ hC hzb]
  nlinarith [mul_lt_mul_of_pos_left hd (one_div_pos.mpr ht)]

end Worst
