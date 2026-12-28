import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Cycle
open Finset

/-- A division-free supporting line for the harmonic bound. -/
theorem load {A : Type*} [Fintype A] (m r s : A → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (h : ∀ i, r i + s i ≤ 1) (u : ℝ) :
    ∑ i, m i * (r i * s i) ≤
      u^2 * (∑ i, m i * r i) + (1-u)^2 * (∑ i, m i * s i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have aux : r i * s i ≤ u^2 * r i + (1-u)^2 * s i := by
    nlinarith only [sq_nonneg (u*r i - (1-u)*s i),
      mul_le_mul_of_nonneg_left (h i) (add_nonneg
        (mul_nonneg (sq_nonneg u) (hr i)) (mul_nonneg (sq_nonneg (1-u)) (hs i)))]
  linarith only [mul_le_mul_of_nonneg_left aux (hm i)]

/-- Minimizing the supporting line recovers the Cauchy estimate.
The zero-total case needs no division. -/
theorem harmonic (L R w : ℝ) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hw : ∀ u : ℝ, w ≤ u^2*L + (1-u)^2*R) : w*(L+R) ≤ L*R := by
  rcases (add_nonneg hl hr).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact mul_nonneg hl hr
  let u := R/(L+R)
  have he : u*(L+R) = R := div_mul_cancel₀ _ h.ne'
  have eq : (u^2*L + (1-u)^2*R)*(L+R) = L*R := by
    linear_combination (u*(L+R)-R) * he
  exact (mul_le_mul_of_nonneg_right (hw u) h.le).trans_eq eq

theorem scalar (p x q w : ℝ) (hp : 1/7 ≤ p) (hx : 1/7 ≤ x) (hx' : x ≤ 1)
    (cap : (1+x)*(1-q) ≤ 48/49)
    (hw : ∀ u : ℝ, w ≤ u^2*((1+p)*(1-x)) + (1-u)^2*((1+x)*(1-q))) :
    w ≤ 2*(1-x)*(p+q) := by
  let D := 13 - 7*x
  have hd : 6 ≤ D := by unfold D; linarith
  have hd' : 0 < D := by linarith
  let u := 6 / D
  have hu : u * D = 6 := div_mul_cancel₀ _ hd'.ne'
  have hu0 : 0 ≤ u := div_nonneg (by norm_num) hd'.le
  have hu1 : u ≤ 1 := (div_le_iff₀ hd').mpr (by linarith)
  have tangent : u^2*((1+1/7)*(1-x)) + (1-u)^2*(48/49) =
      u*(8/7)*(1-x) := by
    unfold D at hu
    linear_combination (8/49*(u-1)) * hu
  have small : 8/7*u ≤ 2*(1/7+q) := by
    apply le_of_mul_le_mul_right _ (mul_pos hd' (show 0 < 1+x by linarith))
    have endpt := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 8-7*x by linarith)
    have hcap := mul_le_mul_of_nonneg_left cap hd'.le
    unfold D at *
    linarith only [endpt, hcap, congrArg (fun z : ℝ => z*(1+x)) hu]
  have slope := mul_le_mul_of_nonneg_right
    (show u^2 ≤ 2 by nlinarith) (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx'))
  linarith only [hw u, tangent, slope, mul_le_mul_of_nonneg_left cap (sq_nonneg (1-u)),
    mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hx')]

noncomputable abbrev Band := Set.Icc (1/7 : ℝ) 1
instance : Fact ((1/7 : ℝ) ≤ 1) := ⟨by norm_num⟩

/-- Index zero follows index k. Values beyond k just continue the recurrence. -/
def prev (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => i

theorem periodic (k : ℕ) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (hc : ∀ i, e i ≤ 48/49) :
    ∃ t : ℕ → ℝ, (∀ i, 1/7 ≤ t i ∧ t i ≤ 1) ∧ t (k+1) = t 0 ∧
      ∀ i, e i = (1+t i)*(1-t (i+1)) := by
  let step (i : ℕ) (x : Band) : Band :=
    ⟨1 - e i / (1+x.val), by
      have pos : 0 < 1+x.val := by linarith [x.property.1]
      have h := (div_le_iff₀ pos).mpr (show e i ≤ (6/7)*(1+x.val) by
        linarith [hc i, x.property.1])
      exact ⟨by linarith, sub_le_self _ (div_nonneg (he i) pos.le)⟩⟩
  let f : (ℕ → Band) →o (ℕ → Band) :=
    { toFun := fun v i => step (prev k i) (v (prev k i))
      monotone' := by
        intro v w hv i
        change 1 - e (prev k i) / (1+(v (prev k i)).val) ≤
          1 - e (prev k i) / (1+(w (prev k i)).val)
        exact sub_le_sub_left (div_le_div_of_nonneg_left (he _)
          (by linarith [(v (prev k i)).property.1]) (add_le_add le_rfl (show (v (prev k i)).val ≤ (w (prev k i)).val from hv _))) _ }
  let v := f.lfp
  have eq (i : ℕ) : step (prev k i) (v (prev k i)) = v i := congrFun f.map_lfp i
  refine ⟨fun i => (v i).val, fun i => (v i).property, ?_, ?_⟩
  · exact congrArg Subtype.val ((eq (k+1)).symm.trans (eq 0))
  · intro i
    have hh : 1 - e i / (1+(v i).val) = (v (i+1)).val := congrArg Subtype.val (eq (i+1))
    have pos : 0 < 1+(v i).val := by linarith [(v i).property.1]
    change e i = (1+(v i).val)*(1-(v (i+1)).val)
    rw [← hh, sub_sub_cancel, mul_div_cancel₀ _ pos.ne']

#print axioms load
#print axioms scalar
#print axioms periodic

/-- Z i n is the allowed mass for n consecutive rows starting at i.
Only the prefix extensions and the suffix extensions that we use are required. -/
structure Paths (k : ℕ) (e : ℕ → ℝ) (Z : ℕ → ℕ → ℝ) (M : ℝ) : Prop where
  empty : ∀ i, Z i 0 = 1
  one : ∀ i, Z i 1 = 2
  right : ∀ j, j < k → 2*Z 0 (j+1) - e j*Z 0 j ≤ Z 0 (j+2)
  left : ∀ i j, i+j+2 = k → 2*Z (i+1) (j+1) - e i*Z (i+2) j ≤ Z i (j+2)
  close : Z 0 (k+1) - e k*Z 1 (k-1) ≤ M

theorem telescope (k : ℕ) (hk : 2 ≤ k) (e a : ℕ → ℝ) (Z : ℕ → ℕ → ℝ)
    (M : ℝ) (H : Paths k e Z M) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 2)
    (wrap : a (k+1) = a 0) (link : ∀ i, e i = a i*(2-a (i+1))) :
    ∏ i ∈ range (k+1), a i ≤ M := by
  have right (j : ℕ) (hj : j ≤ k) : a j * Z 0 j ≤ Z 0 (j+1) := by
    induction j with
    | zero => simpa [H.empty, H.one] using hb 0
    | succ j ih =>
      have h := H.right j hj
      rw [link] at h
      linarith only [h, mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr (hb (j+1)))]
  have left (n i : ℕ) (hi : i+n+1 = k) :
      ∏ j ∈ range (n+1), a (i+j) ≤ Z i (n+1) - (2-a i)*Z (i+1) n := by
    induction n generalizing i with
    | zero => simp [H.empty, H.one]
    | succ n ih =>
      have h := H.left i n (by omega)
      rw [link] at h
      rw [prod_range_succ']
      have shift : (∏ j ∈ range (n+1), a (i+(j+1))) =
          ∏ j ∈ range (n+1), a (i+1+j) := by
        apply prod_congr rfl
        intro j _
        rw [show i+(j+1) = i+1+j by omega]
      rw [shift]
      refine (mul_le_mul_of_nonneg_right (ih (i+1) (by omega)) (ha i)).trans ?_
      change (Z (i+1) (n+1) - (2-a (i+1))*Z (i+2) n)*a i ≤
        Z i (n+2) - (2-a i)*Z (i+1) (n+1)
      linarith only [h]
  have h := left (k-1) 0 (by omega)
  simp only [Nat.zero_add, Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  rw [prod_range_succ]
  apply le_trans _ H.close
  rw [link, wrap]
  linarith only [right k le_rfl, mul_le_mul_of_nonneg_right h (ha k)]

/-- Moment identities in doubled units. Row masses and loads need only
satisfy these equations, so this also permits abstract moment data. -/
structure Row (L R β : ℝ) where
  n : ℕ
  m : Fin n → ℝ
  r : Fin n → ℝ
  s : Fin n → ℝ
  hm : ∀ i, 0 ≤ m i
  hr : ∀ i, 0 ≤ r i
  hs : ∀ i, 0 ≤ s i
  limit : ∀ i, r i + s i ≤ 1
  total : ∑ i, m i = 2
  l : ∑ i, m i * r i = L
  right : ∑ i, m i * s i = R
  prob : 2*(1-β) = ∑ i, m i * ((1-r i/2)*(1-s i/2))

theorem local_bound (p x q L R β : ℝ) (B : Row L R β)
    (hp : 1/7 ≤ p) (hx : 1/7 ≤ x) (hx' : x ≤ 1)
    (hl : L = (1+p)*(1-x)) (hr : R = (1+x)*(1-q)) (cap : R ≤ 48/49) :
    0 ≤ 2*(1-β) ∧ 2*(1-β) ≤ 1+q := by
  rw [B.prob]
  constructor
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (B.hm i) (mul_nonneg (by linarith [B.limit i, B.hs i])
      (by linarith [B.limit i, B.hr i]))
  · have hw := scalar p x q (∑ i, B.m i * (B.r i * B.s i)) hp hx hx' (hr ▸ cap)
      (fun u => by
        have h := load B.m B.r B.s B.hm B.hr B.hs B.limit u
        rw [B.l.trans hl, B.right.trans hr] at h
        exact h)
    have id : (∑ i, B.m i * ((1-B.r i/2)*(1-B.s i/2))) =
        (∑ i, B.m i) - ((∑ i, B.m i*B.r i)+(∑ i, B.m i*B.s i))/2 +
          (∑ i, B.m i * (B.r i * B.s i))/4 := by
      rw [← sum_add_distrib, sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [id, B.total, B.l.trans hl, B.right.trans hr]
    linarith only [hw]

theorem product_bound (k : ℕ) (hk : 2 ≤ k) (e β : ℕ → ℝ) (Z : ℕ → ℕ → ℝ)
    (P : ℝ) (he : ∀ i, 0 ≤ e i) (hc : ∀ i, e i / 4 ≤ 12/49)
    (rows : ∀ i, i ≤ k → Row (e (prev k i)) (e i) (β i))
    (paths : Paths k e Z (2^(k+1)*P)) :
    ∏ i ∈ range (k+1), (1-β i) ≤ P := by
  have cap (i : ℕ) : e i ≤ 48/49 := by linarith [hc i]
  obtain ⟨t, ht, wrap, link⟩ := periodic k e he cap
  have back (i : ℕ) : t (prev k i + 1) = t i := by
    cases i with
    | zero => exact wrap
    | succ => rfl
  have h (i : ℕ) (hi : i ≤ k) := local_bound (t (prev k i)) (t i) (t (i+1))
    _ _ _ (rows i hi) (ht _).1 (ht _).1 (ht _).2
    (by rw [link, back]) (link i) (cap i)
  have f := telescope k hk e (fun i => 1+t i) Z _ paths
    (fun i => by linarith [(ht i).1]) (fun i => by linarith [(ht i).2])
    (by rw [wrap]) (fun i => by rw [link i]; ring)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^(k+1) by exact pow_pos (by norm_num) _)
  calc
    _ = ∏ i ∈ range (k+1), 2*(1-β i) := by rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ ∏ i ∈ range (k+1), (1+t (i+1)) :=
      prod_le_prod₀ (fun i hi => (h i (Nat.le_of_lt_succ (mem_range.mp hi))).1)
        (fun i hi => (h i (Nat.le_of_lt_succ (mem_range.mp hi))).2)
    _ = ∏ i ∈ range (k+1), (1+t i) := by
      rw [prod_range_succ, prod_range_succ' (fun i => 1+t i), wrap]
    _ ≤ _ := f

theorem boundary : (1+(1:ℝ)/7)*(1-1/7)/4 = 12/49 ∧
    24/49 = 2*(1-(1:ℝ)/7)*(1/7+1/7) := by norm_num

/-- A triangle with no conflicts witnesses consistency, including zero loads. -/
theorem free_triangle :
    (∏ i ∈ range (2+1), (1-(fun _ : ℕ => (0 : ℝ)) i)) ≤ 1 := by
  apply product_bound 2 (by decide) (fun _ => 0) (fun _ => 0) (fun _ n => 2^n) 1
    (by intro; norm_num) (by intro; norm_num)
  · intro _ _
    exact { n := 1, m := fun _ => 2, r := fun _ => 0, s := fun _ => 0
            hm := by intro; norm_num
            hr := by intro; norm_num
            hs := by intro; norm_num
            limit := by intro; norm_num
            total := by simp
            l := by simp
            right := by simp
            prob := by simp }
  · constructor
    · intro; norm_num
    · intro; norm_num
    · intro j _; simp only [zero_mul, sub_zero, pow_succ]; exact le_of_eq (by ring)
    · intro i j _; simp only [zero_mul, sub_zero, pow_succ]; exact le_of_eq (by ring)
    · norm_num

#check product_bound
#print axioms harmonic
#print axioms free_triangle
#print axioms telescope
#print axioms local_bound
#print axioms product_bound
#print axioms boundary
end Cycle
