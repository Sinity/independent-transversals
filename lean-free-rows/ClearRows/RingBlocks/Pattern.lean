module

public import ClearRows.NearRing.Gain
public import ClearRows.RingBlocks.Independent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Patterns of halves and added conflicts

`pat a J ω` is the indicator that the labels of the rows in `J` lie in the halves `ω`, with the
factor `2` for each row, so its mean is `1`. `hit G a u v` is the indicator of an added conflict of
the rows `u` and `v`, and `near G a P u v y` is twice the weight of the labels of row `v` that have
an added conflict with the label `y` of row `u`.

* `mean_hit_le`: if only the half of the row `v` matters, `hit` may be replaced by `near`.
* `mean_lack_pat`: the mean for a missing ring conflict.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {n : ℕ} {V : Type*} {G : SimpleGraph V} {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

/-- The rows in `J` have the halves `ω`. -/
def pat (a : ZMod n → V → Bool) (J : Finset (ZMod n)) (ω : ZMod n → Bool) (x : ZMod n → V) : ℝ :=
  ∏ i ∈ J, if a i (x i) = ω i then 2 else 0

lemma pat_nonneg (J : Finset (ZMod n)) (ω : ZMod n → Bool) (x : ZMod n → V) : 0 ≤ pat a J ω x :=
  prod_nonneg fun i _ ↦ by split_ifs <;> norm_num

lemma dependsOn_pat (J : Finset (ZMod n)) (ω : ZMod n → Bool) :
    DependsOn (pat a J ω) (J : Set (ZMod n)) := fun x y h ↦
  prod_congr rfl fun _ hi ↦ by rw [h _ (mem_coe.mpr hi)]

/-- A function does not change with a row on which it does not depend. -/
lemma DependsOn.update_eq {f : (ZMod n → V) → ℝ} {s : Set (ZMod n)} (hf : DependsOn f s)
    {v : ZMod n} (hv : v ∉ s) (x : ZMod n → V) (z : V) : f (update x v z) = f x :=
  hf fun _ hi ↦ update_of_ne (ne_of_mem_of_not_mem hi hv) _ _

section Conflicts

variable (G a P) [DecidableRel G.Adj]

/-- The rows `u` and `v` have an added conflict. -/
def hit (u v : ZMod n) (x : ZMod n → V) : ℝ := if Added G a u v (x u) (x v) then 1 else 0

/-- The added conflicts of the label `y` of row `u` with row `v`. -/
def near [Fintype V] (u v : ZMod n) (y : V) : ℝ :=
  2 * ∑ z, P v z * if Added G a u v y z then 1 else 0

variable {G a P}

lemma hit_nonneg (u v : ZMod n) (x : ZMod n → V) : 0 ≤ hit G a u v x := by
  unfold hit
  split_ifs <;> norm_num

lemma hit_comm (u v : ZMod n) (x : ZMod n → V) : hit G a u v x = hit G a v u x :=
  if_congr ⟨Added.symm, Added.symm⟩ rfl rfl

lemma hit_self (u : ZMod n) (x : ZMod n → V) : hit G a u u x = 0 :=
  ite_eq_right fun h ↦ G.irrefl h.1

end Conflicts

variable [Fintype V] [DecidableRel G.Adj] (h : Rows P a)
include h

lemma near_nonneg (u v : ZMod n) (y : V) : 0 ≤ near G a P u v y :=
  mul_nonneg (by norm_num) (sum_nonneg fun z _ ↦
    mul_nonneg (h.nonneg v z) (by split_ifs <;> norm_num))

omit [DecidableRel G.Adj] in
lemma sum_half (v : ZMod n) (c : Bool) :
    ∑ z, P v z * (if a v z = c then 2 else 0) = 1 := by
  have e (z : V) : P v z * (if a v z = c then 2 else 0) =
      2 * if a v z = c then P v z else 0 := by split_ifs <;> ring
  simp only [e, ← mul_sum]
  cases c
  · have : ∑ z, (if a v z = false then P v z else 0) = 1 / 2 := by
      rw [← h.sum_false v]
      exact sum_congr rfl fun z _ ↦ by cases a v z <;> simp
    rw [this]
    norm_num
  · rw [h.sum_true v]
    norm_num

variable [NeZero n]

/-- The indicator of a half of the row `v` has the mean `1`. -/
lemma mean_half (v : ZMod n) (c : Bool) {K : (ZMod n → V) → ℝ}
    (hK : ∀ x z, K (update x v z) = K x) :
    mean P (fun x ↦ (if a v (x v) = c then 2 else 0) * K x) = mean P K := by
  rw [mean_update h.sum_one v]
  simp only [hK, update_self, ← mul_assoc, ← sum_mul, sum_half h, one_mul]

omit [DecidableRel G.Adj] in
lemma mean_pat (J : Finset (ZMod n)) (ω : ZMod n → Bool) : mean P (pat a J ω) = 1 := by
  induction J using Finset.induction_on with
  | empty => exact (congrArg (mean P) (funext fun x ↦ prod_empty)).trans (mean_one h.sum_one)
  | insert v J hv ih =>
    have e : pat a (insert v J) ω = fun x ↦ (if a v (x v) = ω v then 2 else 0) * pat a J ω x :=
      funext fun x ↦ prod_insert hv
    rw [e, mean_half h v _ (DependsOn.update_eq (dependsOn_pat J ω) (by simpa using hv)), ih]

/-- **Added conflicts with a row of which only the half matters.** -/
lemma mean_hit_le {u v : ZMod n} (huv : u ≠ v) (c : Bool) {K : (ZMod n → V) → ℝ}
    (hK : ∀ x z, K (update x v z) = K x) (K0 : ∀ x, 0 ≤ K x) :
    mean P (fun x ↦ (if a v (x v) = c then 2 else 0) * K x * hit G a u v x) ≤
      mean P fun x ↦ K x * near G a P u v (x u) := by
  rw [mean_update h.sum_one v]
  refine mean_mono h.nonneg fun x _ ↦ ?_
  simp only [hit, hK, update_self, update_of_ne huv]
  rw [near, ← mul_assoc, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  have h1 : P v z * (if a v z = c then 2 else 0) * (K x * if Added G a u v (x u) z then 1 else 0) ≤
      P v z * 2 * (K x * if Added G a u v (x u) z then 1 else 0) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (h.nonneg v z))
      (mul_nonneg (K0 x) (by split_ifs <;> norm_num))
  linarith

/-- The same for a pattern of a set of rows. The factor `g` does not depend on these rows. -/
lemma mean_pat_hit_le {J : Finset (ZMod n)} (ω : ZMod n → Bool) {u v : ZMod n} (hu : u ∉ J)
    (hv : v ∈ J) {g : (ZMod n → V) → ℝ} (hg : DependsOn g (J : Set (ZMod n))ᶜ)
    (g0 : ∀ x, 0 ≤ g x) :
    mean P (fun x ↦ g x * pat a J ω x * hit G a u v x) ≤
      mean P fun x ↦ g x * near G a P u v (x u) := by
  have huv := (ne_of_mem_of_not_mem hv hu).symm
  have e (x : ZMod n → V) : g x * pat a J ω x * hit G a u v x =
      (if a v (x v) = ω v then 2 else 0) * (g x * pat a (J.erase v) ω x) * hit G a u v x := by
    rw [pat, ← mul_prod_erase J _ hv, pat]
    ring
  have hv' : v ∉ (J : Set (ZMod n))ᶜ := fun h' ↦ h' (mem_coe.mpr hv)
  have hp := dependsOn_pat (a := a) (J.erase v) ω
  simp only [e]
  refine (mean_hit_le h huv _ (fun x z ↦ ?_) fun x ↦ mul_nonneg (g0 x) (pat_nonneg _ _ x)).trans
    (le_of_eq ?_)
  · rw [DependsOn.update_eq hg hv', DependsOn.update_eq hp (by simp)]
  · have e2 (x : ZMod n → V) : g x * pat a (J.erase v) ω x * near G a P u v (x u) =
        pat a (J.erase v) ω x * (g x * near G a P u v (x u)) := by ring
    simp only [e2]
    rw [mean_mul_mean h.sum_one (J.erase v) hp fun x y hxy ↦ ?_, mean_pat h, one_mul]
    have sub (i : ZMod n) (hi : i ∉ J) : x i = y i :=
      hxy i fun h' ↦ hi (mem_of_mem_erase (mem_coe.mp h'))
    rw [hg fun i hi ↦ sub i fun h' ↦ hi (mem_coe.mpr h'), sub u hu]

/-- The sum over rows `v` different from `u`. -/
lemma sum_mean_near_le {δ : ℝ} {u : ZMod n}
    (load : ∀ y, P u y ≠ 0 → ∑ v ∈ univ.erase u, near G a P u v y ≤ δ)
    {T : Finset (ZMod n)} (hu : u ∉ T) {g : (ZMod n → V) → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    ∑ v ∈ T, mean P (fun x ↦ g x * near G a P u v (x u)) ≤ δ * mean P g := by
  rw [← mean_sum, ← mean_mul_left]
  refine mean_mono h.nonneg fun x hx ↦ ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (load (x u) (hx u))) (g0 x)
  exact sum_le_sum_of_subset_of_nonneg
    (fun v hv ↦ mem_erase.mpr ⟨ne_of_mem_of_not_mem hv hu, mem_univ v⟩)
    fun v _ _ ↦ near_nonneg h u v _

/-- The added conflicts of two rows with given halves. -/
lemma mean_pat_pair {J : Finset (ZMod n)} (ω : ZMod n → Bool) {u v : ZMod n} (hu : u ∈ J)
    (hv : v ∈ J) (f : V → V → ℝ) :
    mean P (fun x ↦ pat a J ω x * f (x u) (x v)) =
      mean P fun x ↦ pat a {u, v} ω x * f (x u) (x v) := by
  have sub : {u, v} ⊆ J := insert_subset hu (singleton_subset_iff.mpr hv)
  have e (x : ZMod n → V) : pat a J ω x * f (x u) (x v) =
      pat a (J \ {u, v}) ω x * (pat a {u, v} ω x * f (x u) (x v)) := by
    rw [pat, ← prod_sdiff sub, pat, pat, mul_assoc]
  simp only [e]
  rw [mean_mul_mean h.sum_one _ (dependsOn_pat _ ω) fun x y hxy ↦ ?_, mean_pat h, one_mul]
  have h1 (i : ZMod n) (hi : i ∈ ({u, v} : Finset (ZMod n))) : x i = y i :=
    hxy i fun h' ↦ (mem_sdiff.mp (mem_coe.mp h')).2 hi
  rw [dependsOn_pat {u, v} ω fun i hi ↦ h1 i (mem_coe.mp hi), h1 u (by simp), h1 v (by simp)]

/-- **A missing ring conflict.** -/
lemma mean_lack_pat {J : Finset (ZMod n)} {ω : ZMod n → Bool} {p : ZMod n} (hne : p ≠ p + 1)
    (hp : p ∈ J) (hp' : p + 1 ∈ J) (h0 : ω p = false) (h1 : ω (p + 1) = true) :
    mean P (fun x ↦ pat a J ω x * lack G a p (x p) (x (p + 1))) =
      4 * ∑ u, ∑ v, P p u * P (p + 1) v * lack G a p u v := by
  rw [mean_pat_pair h ω hp hp' (lack G a p)]
  have e (x : ZMod n → V) : pat a {p, p + 1} ω x * lack G a p (x p) (x (p + 1)) =
      4 * lack G a p (x p) (x (p + 1)) := by
    rw [pat, prod_pair hne, h0, h1, lack]
    by_cases h2 : a p (x p) = false ∧ a (p + 1) (x (p + 1)) = true ∧ ¬ G.Adj (x p) (x (p + 1))
    · rw [ite_eq_left h2, ite_eq_left h2.1, ite_eq_left h2.2.1]
      norm_num
    · rw [ite_eq_right h2, mul_zero, mul_zero]
  simp only [e]
  rw [mean_mul_left, mean_pair h.sum_one hne]

end ClearRows.RingBlocks
