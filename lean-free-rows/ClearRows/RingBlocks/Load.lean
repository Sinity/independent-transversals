module

public import ClearRows.RingBlocks.Pattern
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The states of a block and their added conflicts

The rows are divided into blocks by a function `β`. In the plain state all rows of a block have the
half `b`. A defect `s` has a place `s.1` with a missing ring conflict, and the halves `w s`.
`weight` is the sum of the functions of all states of a block. `cross β b w S j k` counts the added
conflicts between two blocks, and those inside a block twice.

* `cross_few`: a block has few added conflicts with all other blocks.
* `sum_cross_le`: the number of all added conflicts.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

/-- The rows of a block. -/
def rows (β : ZMod n → ℕ) (j : ℕ) : Finset (ZMod n) := {i | β i = j}

lemma mem_rows {β : ZMod n → ℕ} {j : ℕ} {i : ZMod n} : i ∈ rows β j ↔ β i = j := by simp [rows]

variable (G a P)

/-- The measure of the missing pairs at a place. -/
def miss (p : ZMod n) : ℝ := 4 * ∑ u, ∑ v, P p u * P (p + 1) v * lack G a p u v

/-- The same, at most `1 / 500`. -/
noncomputable def cut (p : ZMod n) : ℝ := min (1 / 500) (miss G a P p)

/-- The function of a defect. -/
noncomputable def defect (β : ZMod n → ℕ) (w : ZMod n × Bool → ZMod n → Bool) (s : ZMod n × Bool)
    (x : ZMod n → V) : ℝ :=
  cut G a P s.1 / miss G a P s.1 *
    (pat a (rows β (β s.1)) (w s) x * lack G a s.1 (x s.1) (x (s.1 + 1)))

/-- The sum of the functions of the defects of a block. -/
noncomputable def defects (β : ZMod n → ℕ) (w : ZMod n × Bool → ZMod n → Bool)
    (S : Finset (ZMod n × Bool)) (j : ℕ) (x : ZMod n → V) : ℝ :=
  ∑ s ∈ S with β s.1 = j, defect G a P β w s x

/-- The sum of the functions of all states of a block. -/
noncomputable def weight (β : ZMod n → ℕ) (b : Bool) (w : ZMod n × Bool → ZMod n → Bool)
    (S : Finset (ZMod n × Bool)) (j : ℕ) (x : ZMod n → V) : ℝ :=
  pat a (rows β j) (fun _ ↦ b) x + defects G a P β w S j x

/-- The mean of the defects of a block. -/
noncomputable def gain (β : ZMod n → ℕ) (S : Finset (ZMod n × Bool)) (j : ℕ) : ℝ :=
  ∑ s ∈ S with β s.1 = j, cut G a P s.1

/-- The added conflicts between two blocks. -/
noncomputable def cross (β : ZMod n → ℕ) (b : Bool) (w : ZMod n × Bool → ZMod n → Bool)
    (S : Finset (ZMod n × Bool)) (j k : ℕ) : ℝ :=
  mean P fun x ↦ (∏ l ∈ {j, k}, weight G a P β b w S l x) *
    ∑ u ∈ rows β j, ∑ v ∈ rows β k, hit G a u v x

/-- The added conflicts of two rows with labels in the halves `b`. -/
noncomputable def plain (b : Bool) (u v : ZMod n) : ℝ :=
  mean P fun x ↦ pat a {u, v} (fun _ ↦ b) x * hit G a u v x

variable {G a P}

/-- The conditions for the blocks and the defects. -/
structure Layout (β : ZMod n → ℕ) (w : ZMod n × Bool → ZMod n → Bool)
    (S : Finset (ZMod n × Bool)) : Prop where
  next : ∀ s ∈ S, β (s.1 + 1) = β s.1
  left : ∀ s ∈ S, w s s.1 = false
  right : ∀ s ∈ S, w s (s.1 + 1) = true
  size : ∀ j, #(rows β j) ≤ 7

/-- The conditions for the system: the halves have the weight `1 / 2`, and each label has added
conflicts of weight at most `1 / 1000`. -/
structure Close (G : SimpleGraph V) [DecidableRel G.Adj] (a : ZMod n → V → Bool)
    (P : ZMod n → V → ℝ) : Prop extends Rows P a where
  three : 3 ≤ n
  load : ∀ u y, P u y ≠ 0 → ∑ v ∈ univ.erase u, near G a P u v y ≤ 1 / 500

omit [NeZero n] [Fintype V] in
lemma lack_nonneg' (p : ZMod n) (u v : V) : 0 ≤ lack G a p u v := by
  unfold lack
  split_ifs <;> norm_num

omit [NeZero n] [Fintype V] in
lemma lack_le_one (p : ZMod n) (u v : V) : lack G a p u v ≤ 1 := by
  unfold lack
  split_ifs <;> norm_num

omit [NeZero n] in
lemma miss_nonneg (h : Rows P a) (p : ZMod n) : 0 ≤ miss G a P p :=
  mul_nonneg (by norm_num) (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
    mul_nonneg (mul_nonneg (h.nonneg _ _) (h.nonneg _ _)) (lack_nonneg' p u v))

omit [NeZero n] in
lemma cut_nonneg (h : Rows P a) (p : ZMod n) : 0 ≤ cut G a P p :=
  le_min (by norm_num) (miss_nonneg h p)

omit [NeZero n] in
lemma cut_le (p : ZMod n) : cut G a P p ≤ 1 / 500 := min_le_left _ _

omit [NeZero n] in
lemma rate_nonneg (h : Rows P a) (p : ZMod n) : 0 ≤ cut G a P p / miss G a P p :=
  div_nonneg (cut_nonneg h p) (miss_nonneg h p)

omit [NeZero n] in
lemma rate_le_one (h : Rows P a) (p : ZMod n) : cut G a P p / miss G a P p ≤ 1 :=
  div_le_one_of_le₀ (min_le_right _ _) (miss_nonneg h p)

omit [NeZero n] in
lemma rate_mul (p : ZMod n) :
    cut G a P p / miss G a P p * miss G a P p = cut G a P p := by
  rcases eq_or_ne (miss G a P p) 0 with h0 | h0
  · simp [cut, h0]
  · exact div_mul_cancel₀ _ h0

section

variable {β : ZMod n → ℕ} {b : Bool} {w : ZMod n × Bool → ZMod n → Bool}
  {S : Finset (ZMod n × Bool)}

lemma defect_nonneg (h : Rows P a) (s : ZMod n × Bool) (x : ZMod n → V) :
    0 ≤ defect G a P β w s x :=
  mul_nonneg (rate_nonneg h _) (mul_nonneg (pat_nonneg _ _ x) (lack_nonneg' _ _ _))

lemma defects_nonneg (h : Rows P a) (j : ℕ) (x : ZMod n → V) : 0 ≤ defects G a P β w S j x :=
  sum_nonneg fun s _ ↦ defect_nonneg h s x

lemma weight_nonneg (h : Rows P a) (j : ℕ) (x : ZMod n → V) : 0 ≤ weight G a P β b w S j x :=
  add_nonneg (pat_nonneg _ _ x) (defects_nonneg h j x)

lemma defect_le_pat (h : Rows P a) (s : ZMod n × Bool) (x : ZMod n → V) :
    defect G a P β w s x ≤ pat a (rows β (β s.1)) (w s) x :=
  (mul_le_of_le_one_left (mul_nonneg (pat_nonneg _ _ x) (lack_nonneg' _ _ _))
    (rate_le_one h _)).trans (mul_le_of_le_one_right (pat_nonneg _ _ x) (lack_le_one _ _ _))

lemma dependsOn_defect (L : Layout β w S) {s : ZMod n × Bool} (hs : s ∈ S) :
    DependsOn (defect G a P β w s) (rows β (β s.1) : Set (ZMod n)) := fun x y hxy ↦ by
  rw [defect, defect, dependsOn_pat _ _ hxy, hxy s.1 (mem_coe.mpr (mem_rows.mpr rfl)),
    hxy (s.1 + 1) (mem_coe.mpr (mem_rows.mpr (L.next s hs)))]

lemma dependsOn_defects (L : Layout β w S) (j : ℕ) :
    DependsOn (defects G a P β w S j) (rows β j : Set (ZMod n)) := fun x y hxy ↦ by
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hS, rfl⟩ := mem_filter.mp hs
  exact dependsOn_defect L hS hxy

lemma dependsOn_weight (L : Layout β w S) (j : ℕ) :
    DependsOn (weight G a P β b w S j) (rows β j : Set (ZMod n)) := fun x y hxy ↦ by
  rw [weight, weight, dependsOn_pat _ _ hxy, dependsOn_defects L j hxy]

omit [NeZero n] in
lemma gain_nonneg (h : Rows P a) (j : ℕ) : 0 ≤ gain G a P β S j :=
  sum_nonneg fun s _ ↦ cut_nonneg h s.1

lemma card_defects_le (L : Layout β w S) (j : ℕ) : #{s ∈ S | β s.1 = j} ≤ 14 := by
  have h1 : ({s ∈ S | β s.1 = j} : Finset _) ⊆ rows β j ×ˢ (univ : Finset Bool) := fun s hs ↦
    mem_product.mpr ⟨mem_rows.mpr (mem_filter.mp hs).2, mem_univ _⟩
  have h2 := card_le_card h1
  rw [card_product, card_univ, Fintype.card_bool] at h2
  have := L.size j
  omega

lemma gain_le (L : Layout β w S) (j : ℕ) : gain G a P β S j ≤ 14 / 500 := by
  have h1 := sum_le_card_nsmul _ _ _ fun s (_ : s ∈ ({s ∈ S | β s.1 = j} : Finset _)) ↦
    cut_le (G := G) (a := a) (P := P) s.1
  have h2 : (#{s ∈ S | β s.1 = j} : ℝ) ≤ 14 := by exact_mod_cast card_defects_le L j
  rw [nsmul_eq_mul] at h1
  exact h1.trans (by linarith)

variable (h : Close G a P)
include h

lemma Close.succ_ne (p : ZMod n) : p ≠ p + 1 := by
  have := cast_ne (n := n) (a := p.val) (b := p.val + 1) (by omega) (by have := h.three; omega)
  simpa using this

lemma mean_defect (L : Layout β w S) {s : ZMod n × Bool} (hs : s ∈ S) :
    mean P (defect G a P β w s) = cut G a P s.1 := by
  have := mean_lack_pat (G := G) (ω := w s) h.toRows (h.succ_ne s.1)
    (mem_rows (β := β).mpr rfl) (mem_rows.mpr (L.next s hs)) (L.left s hs) (L.right s hs)
  exact (mean_mul_left _ _).trans ((congrArg _ this).trans (rate_mul _))

lemma mean_defects (L : Layout β w S) (j : ℕ) :
    mean P (defects G a P β w S j) = gain G a P β S j :=
  (mean_sum _ _).trans (sum_congr rfl fun _ hs ↦ mean_defect h L (mem_filter.mp hs).1)

lemma mean_weight (L : Layout β w S) (j : ℕ) :
    mean P (weight G a P β b w S j) = 1 + gain G a P β S j :=
  (mean_add _ _).trans (by rw [mean_pat h.toRows, mean_defects h L])

/-- A factor that depends on other blocks, and a defect. -/
lemma mean_defect_hit_le (L : Layout β w S) {s : ZMod n × Bool} (hs : s ∈ S) {u v : ZMod n}
    (hu : β u ≠ β s.1) (hv : β v = β s.1) {g : (ZMod n → V) → ℝ}
    (hg : DependsOn g (rows β (β s.1) : Set (ZMod n))ᶜ) (g0 : ∀ x, 0 ≤ g x) :
    mean P (fun x ↦ g x * defect G a P β w s x * hit G a u v x) ≤
      ((if s.1 = v then 1 else 0) + (if s.1 = v - 1 then 1 else 0) + 1 / 500) *
        mean P fun x ↦ g x * near G a P u v (x u) := by
  have hu' : u ∉ rows β (β s.1) := fun h' ↦ hu (mem_rows.mp h')
  have hv' : v ∈ rows β (β s.1) := mem_rows.mpr hv
  have X0 : 0 ≤ mean P fun x ↦ g x * near G a P u v (x u) :=
    mean_nonneg h.nonneg fun x ↦ mul_nonneg (g0 x) (near_nonneg h.toRows _ _ _)
  by_cases hp : s.1 = v ∨ s.1 = v - 1
  · refine (mean_mono h.nonneg fun x _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (defect_le_pat h.toRows s x) (g0 x)) (hit_nonneg u v x)).trans
      ((mean_pat_hit_le h.toRows (w s) hu' hv' hg g0).trans (le_mul_of_one_le_left X0 ?_))
    rcases hp with hp | hp
    · rw [ite_eq_left hp]
      split_ifs <;> norm_num
    · rw [ite_eq_left hp]
      split_ifs <;> norm_num
  · push Not at hp
    rw [ite_eq_right hp.1, ite_eq_right hp.2, zero_add, zero_add]
    let K (x : ZMod n → V) : ℝ := cut G a P s.1 / miss G a P s.1 *
      (pat a ((rows β (β s.1)).erase v) (w s) x * lack G a s.1 (x s.1) (x (s.1 + 1)))
    have e (x : ZMod n → V) :
        defect G a P β w s x = (if a v (x v) = w s v then 2 else 0) * K x := by
      simp only [defect, K]
      rw [pat, ← mul_prod_erase _ _ hv', pat]
      ring
    have Kd (x : ZMod n → V) (z : V) : K (update x v z) = K x := by
      simp only [K]
      rw [DependsOn.update_eq (dependsOn_pat _ (w s)) (by simp), update_of_ne hp.1,
        update_of_ne fun h' ↦ hp.2 (by rw [← h', add_sub_cancel_right])]
    have K0 (x : ZMod n → V) : 0 ≤ K x := mul_nonneg (rate_nonneg h.toRows _)
      (mul_nonneg (pat_nonneg _ _ x) (lack_nonneg' _ _ _))
    have gd (x : ZMod n → V) (z : V) : g (update x v z) = g x :=
      DependsOn.update_eq hg (fun h' ↦ h' (mem_coe.mpr hv')) x z
    have huv : u ≠ v := fun h' ↦ hu (h' ▸ hv)
    have e1 (x : ZMod n → V) : g x * defect G a P β w s x * hit G a u v x =
        (if a v (x v) = w s v then 2 else 0) * (g x * K x) * hit G a u v x := by
      rw [e]
      ring
    simp only [e1]
    refine (mean_hit_le h.toRows huv _ (fun x z ↦ by rw [gd, Kd])
      fun x ↦ mul_nonneg (g0 x) (K0 x)).trans ?_
    -- The row `v` is put back.
    have e2 : mean P (fun x ↦ g x * K x * near G a P u v (x u)) =
        mean P fun x ↦ defect G a P β w s x * (g x * near G a P u v (x u)) := by
      rw [← mean_half h.toRows v (w s v) fun x z ↦ by rw [gd, Kd, update_of_ne huv]]
      refine congrArg _ (funext fun x ↦ ?_)
      rw [e]
      ring
    rw [e2, mean_mul_mean h.sum_one _ (dependsOn_defect L hs) fun x y hxy ↦ by
      rw [hg hxy, hxy u fun h' ↦ hu' (mem_coe.mp h')], mean_defect h L hs]
    exact mul_le_mul_of_nonneg_right (cut_le _) X0

/-- A factor that depends on other blocks, and a block. -/
lemma mean_weight_hit_le (L : Layout β w S) {k : ℕ} {u v : ZMod n} (hu : β u ≠ k) (hv : β v = k)
    {g : (ZMod n → V) → ℝ} (hg : DependsOn g (rows β k : Set (ZMod n))ᶜ) (g0 : ∀ x, 0 ≤ g x) :
    mean P (fun x ↦ g x * weight G a P β b w S k x * hit G a u v x) ≤
      6 * mean P fun x ↦ g x * near G a P u v (x u) := by
  have X0 : 0 ≤ mean P fun x ↦ g x * near G a P u v (x u) :=
    mean_nonneg h.nonneg fun x ↦ mul_nonneg (g0 x) (near_nonneg h.toRows _ _ _)
  have e (x : ZMod n → V) : g x * weight G a P β b w S k x * hit G a u v x =
      g x * pat a (rows β k) (fun _ ↦ b) x * hit G a u v x +
        ∑ s ∈ S with β s.1 = k, g x * defect G a P β w s x * hit G a u v x := by
    rw [weight, defects, ← sum_mul, ← mul_sum]
    ring
  simp only [e]
  rw [mean_add, mean_sum]
  have h1 := mean_pat_hit_le (G := G) h.toRows (fun _ ↦ b) (fun h' ↦ hu (mem_rows.mp h'))
    (mem_rows.mpr hv) hg g0
  have h2 : ∑ s ∈ S with β s.1 = k,
      mean P (fun x ↦ g x * defect G a P β w s x * hit G a u v x) ≤ ∑ s ∈ S with β s.1 = k,
        ((if s.1 = v then 1 else 0) + (if s.1 = v - 1 then 1 else 0) + 1 / 500) *
          mean P fun x ↦ g x * near G a P u v (x u) := sum_le_sum fun s hs ↦ by
    obtain ⟨hS, hk⟩ := mem_filter.mp hs
    subst hk
    exact mean_defect_hit_le h L hS hu hv hg g0
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h2
  have two (p : ZMod n) :
      ∑ s ∈ S with β s.1 = k, (if s.1 = p then (1 : ℝ) else 0) ≤ 2 := by
    calc _ ≤ ∑ s : ZMod n × Bool, (if s.1 = p then (1 : ℝ) else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ ↦ by split_ifs <;> norm_num
      _ = 2 := by
        rw [Fintype.sum_prod_type, sum_eq_single p (fun q _ hq ↦ by simp [hq]) (by simp)]
        simp
  have h3 : (#{s ∈ S | β s.1 = k} : ℝ) ≤ 14 := by exact_mod_cast card_defects_le L k
  have h4 := mul_le_mul_of_nonneg_right (by linarith [two v, two (v - 1)] :
    ∑ s ∈ S with β s.1 = k, (if s.1 = v then (1 : ℝ) else 0) +
      ∑ s ∈ S with β s.1 = k, (if s.1 = v - 1 then (1 : ℝ) else 0) +
        #{s ∈ S | β s.1 = k} * (1 / 500) ≤ 5) X0
  linarith

end

end ClearRows.RingBlocks
