module

public import ProductLaw
public import WeakLinks.Basic
public import WeakLinks.WalkSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed walks in a random sample

From the law `ν β` of every block we take `m` independent draws. A point `(r, t)` is the label in
row `r` of the draw `t` of the block of `r`. Two points are adjacent if they lie in different blocks
and their labels are adjacent.

A closed walk through 2, 3 or 4 different blocks is bad if it leaves some block at another point
than it entered. Without bad walks there are no short cycles (`single_of_not_hasBadWalk`,
`disjoint_of_not_hasBadWalk`). A bad walk through a new draw costs only a multiple of `δ`
(`covers_hasBadWalk`): different points have given labels with probability at most `F ^ 4` times
the probability for independent uniform labels, and the sum over all walks is bounded by
`sum_walk_le`.
-/

@[expose] public noncomputable section

namespace WeakLinks

open Finset hiding expect
open Real ProductLaw
open scoped Classical

/-! ## Walks in a graph whose vertices are divided into blocks -/

section Graph

variable {V B : Type} (H : SimpleGraph V) (block : V → B)

/-- A closed walk through `n + 1` different blocks. It enters the `j`-th block at `a j` and leaves
it at `c j`. The first block is one with `a j ≠ c j`. -/
structure IsBadWalk {n : ℕ} (a c : Fin (n + 1) → V) : Prop where
  same : ∀ j, block (a j) = block (c j)
  injective : Function.Injective fun j ↦ block (a j)
  next : ∀ j : Fin n, H.Adj (c j.castSucc) (a j.succ)
  close : H.Adj (c (Fin.last n)) (a 0)
  change : a 0 ≠ c 0

/-- There is a bad walk through 2, 3 or 4 blocks whose points satisfy `T`. -/
def HasBadWalk (T : V → Prop) : Prop :=
  ∃ n ∈ ({1, 2, 3} : Finset ℕ), ∃ a c : Fin (n + 1) → V,
    (∀ j, T (a j) ∧ T (c j)) ∧ IsBadWalk H block a c

variable {H block}

theorem hasBadWalk_two {a a' c c' : V} (s : block a = block c) (s' : block a' = block c')
    (d : block a ≠ block a') (h : H.Adj c a') (h' : H.Adj c' a) (ne : a ≠ c) :
    HasBadWalk H block fun _ ↦ True := by
  refine ⟨1, by simp, ![a, a'], ![c, c'], fun _ ↦ ⟨trivial, trivial⟩, ⟨fun j ↦ ?_, fun i j e ↦ ?_,
    fun j ↦ ?_, h', ne⟩⟩
  · fin_cases j
    exacts [s, s']
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e d | exact absurd e d.symm
  · fin_cases j
    exact h

theorem hasBadWalk_three {a₀ a₁ a₂ c₀ c₁ c₂ : V} (s₀ : block a₀ = block c₀)
    (s₁ : block a₁ = block c₁) (s₂ : block a₂ = block c₂) (d₀₁ : block a₀ ≠ block a₁)
    (d₀₂ : block a₀ ≠ block a₂) (d₁₂ : block a₁ ≠ block a₂) (h₀ : H.Adj c₀ a₁) (h₁ : H.Adj c₁ a₂)
    (h₂ : H.Adj c₂ a₀) (ne : a₀ ≠ c₀) : HasBadWalk H block fun _ ↦ True := by
  refine ⟨2, by simp, ![a₀, a₁, a₂], ![c₀, c₁, c₂], fun _ ↦ ⟨trivial, trivial⟩, ⟨fun j ↦ ?_,
    fun i j e ↦ ?_, fun j ↦ ?_, h₂, ne⟩⟩
  · fin_cases j
    exacts [s₀, s₁, s₂]
  · fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd e d₀₁ | exact absurd e d₀₂ | exact absurd e d₁₂
      | exact absurd e d₀₁.symm | exact absurd e d₀₂.symm | exact absurd e d₁₂.symm
  · fin_cases j
    exacts [h₀, h₁]

theorem hasBadWalk_four {a₀ a₁ a₂ a₃ c₀ c₁ c₂ c₃ : V} (s₀ : block a₀ = block c₀)
    (s₁ : block a₁ = block c₁) (s₂ : block a₂ = block c₂) (s₃ : block a₃ = block c₃)
    (d₀₁ : block a₀ ≠ block a₁) (d₀₂ : block a₀ ≠ block a₂) (d₀₃ : block a₀ ≠ block a₃)
    (d₁₂ : block a₁ ≠ block a₂) (d₁₃ : block a₁ ≠ block a₃) (d₂₃ : block a₂ ≠ block a₃)
    (h₀ : H.Adj c₀ a₁) (h₁ : H.Adj c₁ a₂) (h₂ : H.Adj c₂ a₃) (h₃ : H.Adj c₃ a₀) (ne : a₀ ≠ c₀) :
    HasBadWalk H block fun _ ↦ True := by
  refine ⟨3, by simp, ![a₀, a₁, a₂, a₃], ![c₀, c₁, c₂, c₃], fun _ ↦ ⟨trivial, trivial⟩,
    ⟨fun j ↦ ?_, fun i j e ↦ ?_, fun j ↦ ?_, h₃, ne⟩⟩
  · fin_cases j
    exacts [s₀, s₁, s₂, s₃]
  · fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd e d₀₁ | exact absurd e d₀₂ | exact absurd e d₀₃ | exact absurd e d₁₂
      | exact absurd e d₁₃ | exact absurd e d₂₃ | exact absurd e d₀₁.symm
      | exact absurd e d₀₂.symm | exact absurd e d₀₃.symm | exact absurd e d₁₂.symm
      | exact absurd e d₁₃.symm | exact absurd e d₂₃.symm
  · fin_cases j
    exacts [h₀, h₁, h₂]

/-- Two blocks are joined by at most one edge. -/
theorem single_of_not_hasBadWalk (h : ¬HasBadWalk H block fun _ ↦ True)
    (apart : ∀ p q, H.Adj p q → block p ≠ block q) {p q p' q' : V} (hpq : H.Adj p q)
    (hpq' : H.Adj p' q') (hp : block p = block p') (hq : block q = block q') :
    p = p' ∧ q = q' := by
  refine ⟨by_contra fun ne ↦ h ?_, by_contra fun ne ↦ h ?_⟩
  · exact hasBadWalk_two hp.symm hq (fun e ↦ apart p q hpq (hp.trans e)) hpq hpq'.symm (Ne.symm ne)
  · exact hasBadWalk_two hq.symm hp (fun e ↦ apart p q hpq (hq.trans e).symm) hpq.symm hpq'
      (Ne.symm ne)

/-- No block is joined both to the block of `z` at a point other than `z` and to the block of `z'`
at a point other than `z'`; and these two blocks are not joined to each other at such points. -/
theorem disjoint_of_not_hasBadWalk (h : ¬HasBadWalk H block fun _ ↦ True)
    (apart : ∀ p q, H.Adj p q → block p ≠ block q) {p z z' : V} (hz : H.Adj p z)
    (hz' : H.Adj p z') (hne : z ≠ z') {γ : B}
    (h1 : γ = block z ∨ ∃ y q, y ≠ z ∧ block y = block z ∧ H.Adj y q ∧ block q = γ)
    (h2 : γ = block z' ∨ ∃ y q, y ≠ z' ∧ block y = block z' ∧ H.Adj y q ∧ block q = γ) :
    False := by
  have hzz : block z ≠ block z' := fun e ↦ hne (single_of_not_hasBadWalk h apart hz hz' rfl e).2
  rcases h1 with rfl | ⟨y, q, hy, hyz, hyq, rfl⟩ <;>
    rcases h2 with h2 | ⟨y', q', hy', hyz', hyq', h2⟩
  · exact hzz h2
  · exact h (hasBadWalk_three hyz'.symm h2 rfl (fun e ↦ hzz (h2.symm.trans e.symm))
      (apart _ _ hz').symm (fun e ↦ apart _ _ hz (e.symm.trans h2)) hyq' hz.symm hz' hy'.symm)
  · exact h (hasBadWalk_three hyz.symm h2 rfl (fun e ↦ hzz (e.trans h2)) (apart _ _ hz).symm
      (fun e ↦ apart _ _ hz' (e.symm.trans h2)) hyq hz'.symm hz hy.symm)
  · refine h (hasBadWalk_four hyz'.symm h2 hyz rfl (fun e ↦ apart _ _ hyq' (hyz'.trans e))
      (fun e ↦ hzz (e.trans hyz).symm) (apart _ _ hz').symm
      (fun e ↦ apart _ _ hyq (e.symm.trans h2)) (fun e ↦ hy ?_)
      (fun e ↦ apart _ _ hz (e.symm.trans hyz)) hyq' hyq.symm hz.symm hz' hy'.symm)
    exact (single_of_not_hasBadWalk h apart hyq hz.symm hyz (h2.symm.trans e)).1

end Graph

/-! ## The sample -/

variable {R B : Type} [Fintype R] {d m : ℕ}

/-- The label of the point `(r, t)`. -/
def label (b : R → B) (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) (p : R × Fin m) :
    R × Fin (2 * d) := (p.1, x (b p.1, p.2) ⟨p.1, rfl⟩)

/-- Points in different blocks are adjacent if their labels are. -/
def sampleGraph (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
    (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) : SimpleGraph (R × Fin m) where
  Adj p q := b p.1 ≠ b q.1 ∧ G.Adj (label b x p) (label b x q)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The point of `z` has the label of `z`. -/
def Shows (b : R → B) (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d))
    (z : (R × Fin m) × Fin (2 * d)) : Prop := x (b z.1.1, z.1.2) ⟨z.1.1, rfl⟩ = z.2

/-- The draw to which a labelled point belongs. -/
def draw (b : R → B) (z : (R × Fin m) × Fin (2 * d)) : B × Fin m := (b z.1.1, z.1.2)

/-! ## The labels of two points of a block -/

/-- `if_congr` for any two decision procedures. -/
theorem ite_congr_iff {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P ↔ Q) {r s : ℝ} :
    (if P then r else s) = if Q then r else s := if_congr h rfl rfl

section Law

variable {G : SimpleGraph (R × Fin (2 * d))} {b : R → B} {F δ : ℝ}

/-- Two rows of one draw. -/
theorem sum_pair_le {β : B} {ν : ({r // b r = β} → Fin (2 * d)) → ℝ} (hd : 0 < d)
    (hν : IsBlockLaw G b F δ β ν) {r s : {r // b r = β}} (hrs : r ≠ s) (v v' : Fin (2 * d)) :
    ∑ x, ν x * (if x r = v ∧ x s = v' then 1 else 0) ≤ F * (1 / (2 * d) ^ 2) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let u : ∀ _ : {r // b r = β}, Fin (2 * d) → ℝ := fun _ _ ↦ 1 / (2 * d)
  have hu : IsLaws u := ⟨fun _ _ ↦ by positivity, fun _ ↦ by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp⟩
  have h1 : expect u (fun x ↦ (if x r = v then 1 else 0) * if x s = v' then 1 else 0) =
      1 / (2 * d) * (1 / (2 * d)) := by
    rw [expect_mul hu (U := {r}) (V := {s}) (fun x y h ↦ by rw [h r (mem_singleton_self r)])
      (fun x y h ↦ by rw [h s (mem_singleton_self s)]) (disjoint_singleton.mpr hrs),
      expect_apply hu r fun c ↦ if c = v then 1 else 0,
      expect_apply hu s fun c ↦ if c = v' then 1 else 0]
    simp only [u, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h2 : ∀ x, ν x ≤ F * ∏ i, u i (x i) := fun x ↦ by
    simp only [u, prod_const, card_univ]
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hν.density x
  calc ∑ x, ν x * (if x r = v ∧ x s = v' then 1 else 0)
      ≤ ∑ x, F * ((∏ i, u i (x i)) * ((if x r = v then 1 else 0) * if x s = v' then 1 else 0)) :=
        sum_le_sum fun x _ ↦ by
          have h3 : (if x r = v ∧ x s = v' then (1 : ℝ) else 0) =
              (if x r = v then 1 else 0) * if x s = v' then 1 else 0 := by
            by_cases h : x r = v <;> by_cases h' : x s = v' <;> simp [h, h']
          have h4 : (0 : ℝ) ≤ (if x r = v then 1 else 0) * if x s = v' then 1 else 0 :=
            mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
          rw [h3]
          exact (mul_le_mul_of_nonneg_right (h2 x) h4).trans_eq (mul_assoc _ _ _)
    _ = F * (1 / (2 * d) ^ 2) := by
        rw [← mul_sum]
        refine congrArg (F * ·) (h1.trans ?_)
        ring

variable {ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ}

theorem isLaws (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) :
    IsLaws fun c : B × Fin m ↦ ν c.1 :=
  ⟨fun c ↦ (hν c.1).nonneg, fun c ↦ (hν c.1).sum_eq⟩

variable [Fintype B]

theorem prob_shows (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (z : (R × Fin m) × Fin (2 * d)) :
    prob (fun c : B × Fin m ↦ ν c.1) (fun x ↦ Shows b x z) = 1 / (2 * d) := by
  have h := expect_apply (isLaws (m := m) hν) (b z.1.1, z.1.2)
    fun x ↦ if x ⟨z.1.1, rfl⟩ = z.2 then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [(hν (b z.1.1)).marginal ⟨z.1.1, rfl⟩ z.2] at h
  rw [← h]
  exact congrArg (expect _) (funext fun x ↦ if_congr Iff.rfl rfl rfl)

omit [Fintype R] [Fintype B] in
theorem shows_congr {z : (R × Fin m) × Fin (2 * d)}
    {x y : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)} (h : x (draw b z) = y (draw b z)) :
    Shows b x z ↔ Shows b y z := by
  unfold Shows
  exact iff_of_eq (congrArg (· = z.2) (congrFun h ⟨z.1.1, rfl⟩))

/-- The probability that two points of one block have given labels. -/
theorem prob_pair_le (hd : 0 < d) (hF : 1 ≤ F) (hν : ∀ β, IsBlockLaw G b F δ β (ν β))
    {y z : (R × Fin m) × Fin (2 * d)} (h : b y.1.1 = b z.1.1) :
    prob (fun c : B × Fin m ↦ ν c.1) (fun x ↦ Shows b x y ∧ Shows b x z) ≤
      F * if y = z then (1 / (2 * d) : ℝ) else 1 / (2 * d) ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw := isLaws (m := m) hν
  split_ifs with e
  · refine (prob_mono hw fun x hx ↦ hx.1).trans ?_
    rw [prob_shows hν]
    exact le_mul_of_one_le_left (by positivity) hF
  by_cases ht : draw b y = draw b z
  · obtain ⟨⟨r, t⟩, v⟩ := y
    obtain ⟨⟨s, t'⟩, v'⟩ := z
    obtain rfl : t = t' := congrArg Prod.snd ht
    by_cases hr : r = s
    · subst hr
      refine le_trans (prob_mono hw (Q := fun _ ↦ False) fun x hx ↦ e ?_) ?_
      · rw [show v = v' from hx.1.symm.trans hx.2]
      · simp only [prob, ite_false, expect, mul_zero, sum_const_zero]
        positivity
    · have same : ∀ x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d),
          x (b s, t) ⟨s, rfl⟩ = x (b r, t) ⟨s, h.symm⟩ := fun x ↦ by
        have key : ∀ c : B × Fin m, ∀ hc : (b s, t) = c, ∀ hs : b s = c.1,
            x (b s, t) ⟨s, rfl⟩ = x c ⟨s, hs⟩ := by
          rintro c rfl _
          rfl
        exact key _ ht.symm h.symm
      have h1 := expect_apply hw (b r, t) fun x ↦
        if x ⟨r, rfl⟩ = v ∧ x ⟨s, h.symm⟩ = v' then 1 else 0
      refine le_trans (le_of_eq (Eq.trans (congrArg (expect _) (funext fun x ↦ ?_)) h1))
        (sum_pair_le hd (hν (b r)) (fun e ↦ hr (congrArg Subtype.val e)) v v')
      exact ite_congr_iff (and_congr Iff.rfl (iff_of_eq (congrArg (· = v') (same x))))
  · have h1 := expect_mul hw (U := {draw b y}) (V := {draw b z})
      (f := fun x ↦ if Shows b x y then 1 else 0) (g := fun x ↦ if Shows b x z then 1 else 0)
      (fun x x' hx ↦ if_congr (shows_congr (hx _ (mem_singleton_self _))) rfl rfl)
      (fun x x' hx ↦ if_congr (shows_congr (hx _ (mem_singleton_self _))) rfl rfl)
      (disjoint_singleton.mpr ht)
    have h2 : prob (fun c : B × Fin m ↦ ν c.1) (fun x ↦ Shows b x y ∧ Shows b x z) =
        1 / (2 * d) * (1 / (2 * d)) := by
      refine (Eq.trans (congrArg (expect _) (funext fun x ↦ ?_)) h1).trans
        (congrArg₂ (· * ·) (prob_shows hν y) (prob_shows hν z))
      by_cases h3 : Shows b x y <;> by_cases h4 : Shows b x z <;> simp [h3, h4]
    rw [h2, ← sq, one_div_pow]
    exact le_mul_of_one_le_left (by positivity) hF

end Law

/-! ## The sum over all closed walks of labelled points -/

section Weights

variable (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)

/-- Labelled points that would be adjacent. -/
def Joined (y z : (R × Fin m) × Fin (2 * d)) : Prop :=
  b y.1.1 ≠ b z.1.1 ∧ G.Adj (y.1.1, y.2) (z.1.1, z.2)

/-- The weight of a change from `y` to `z` in one block, or of no change. -/
def pairWeight (y z : (R × Fin m) × Fin (2 * d)) : ℝ :=
  if b y.1.1 = b z.1.1 then (if y = z then 1 / (2 * d) else 1 / (2 * d) ^ 2) else 0

/-- The weight of a change. -/
def changeWeight (y z : (R × Fin m) × Fin (2 * d)) : ℝ :=
  if b z.1.1 = b y.1.1 then 1 / (2 * d) ^ 2 else 0

/-- A closed walk of labelled points that uses the draw `i` and otherwise draws from `S`. -/
structure IsLabelledWalk (S : Finset (B × Fin m)) (i : B × Fin m) {n : ℕ}
    (a c : Fin (n + 1) → (R × Fin m) × Fin (2 * d)) : Prop where
  same : ∀ j, b (a j).1.1 = b (c j).1.1
  injective : Function.Injective fun j ↦ b (a j).1.1
  next : ∀ j : Fin n, Joined G b (c j.castSucc) (a j.succ)
  close : Joined G b (c (Fin.last n)) (a 0)
  change : a 0 ≠ c 0
  mem : ∀ j, draw b (a j) ∈ S ∧ draw b (c j) ∈ S
  new : ∃ j, draw b (a j) = i ∨ draw b (c j) = i

variable {G b} {k : ℕ} {δ : ℝ}

theorem sum_points (f : R → Fin (2 * d) → ℝ) :
    ∑ z : (R × Fin m) × Fin (2 * d), f z.1.1 z.2 = m * ∑ r, ∑ v, f r v := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_rows_le (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (β : B) :
    ∑ r, (if b r = β then (1 : ℝ) else 0) ≤ k := by
  rw [sum_boole, ← Fintype.card_subtype]
  exact_mod_cast hcard β

theorem sum_block_le (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (β : B) :
    ∑ z : (R × Fin m) × Fin (2 * d), (if b z.1.1 = β then (1 : ℝ) else 0) ≤ m * (k * (2 * d)) := by
  rw [sum_points fun r _ ↦ if b r = β then (1 : ℝ) else 0]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast
  rw [mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_rows_le hcard β) (by positivity))
    (Nat.cast_nonneg m)

theorem sum_joined_le (hdeg : ∀ v, degree G v ≤ d) (y : (R × Fin m) × Fin (2 * d)) :
    ∑ z : (R × Fin m) × Fin (2 * d), (if Joined G b y z then (1 : ℝ) else 0) ≤ m * d := by
  refine le_trans (le_of_eq ?_) ((sum_points fun r v ↦
    if b y.1.1 ≠ b r ∧ G.Adj (y.1.1, y.2) (r, v) then (1 : ℝ) else 0).trans_le
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)))
  · exact sum_congr rfl fun z _ ↦ ite_congr_iff Iff.rfl
  rw [← Fintype.sum_prod_type', sum_boole]
  refine Nat.cast_le.mpr (le_trans ?_ (hdeg (y.1.1, y.2)))
  rw [degree, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun u hu ↦ ?_) (Set.toFinite _)
  have hu := (mem_filter.mp (mem_coe.mp hu)).2
  exact ⟨fun e ↦ hu.1 (congrArg b e).symm, hu.2⟩

omit [Fintype R] in
theorem joined_comm {y z : (R × Fin m) × Fin (2 * d)} : Joined G b y z ↔ Joined G b z y :=
  ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩

omit [Fintype R] in
theorem pairWeight_comm (y z : (R × Fin m) × Fin (2 * d)) :
    pairWeight b y z = pairWeight b z y := by
  unfold pairWeight
  exact if_congr eq_comm (if_congr eq_comm rfl rfl) rfl

omit [Fintype R] in
theorem pairWeight_nonneg (y z : (R × Fin m) × Fin (2 * d)) : 0 ≤ pairWeight b y z := by
  unfold pairWeight
  split_ifs <;> positivity

theorem sum_pairWeight_le (hd : 0 < d) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (y : (R × Fin m) × Fin (2 * d)) : ∑ z, pairWeight b y z ≤ (1 + m * k) / (2 * d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h : ∀ z, pairWeight b y z ≤ (if z = y then 1 / (2 * d : ℝ) else 0) +
      1 / (2 * d) ^ 2 * if b z.1.1 = b y.1.1 then 1 else 0 := fun z ↦ by
    unfold pairWeight
    by_cases e : y = z
    · subst e
      simp only [ite_true, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), zero_add, mul_ite, mul_one, mul_zero]
      exact (if_congr eq_comm rfl rfl).le
  refine (sum_le_sum fun z _ ↦ h z).trans ?_
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ y), ← mul_sum]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (sum_block_le hcard (b y.1.1))
    (by positivity)) _).trans_eq ?_
  field_simp

/-- The sum over the points through which a walk returns to its first block. -/
theorem sum_change_le (hδ : 0 ≤ δ) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hlight : ∀ r s, b r ≠ b s → Light G (δ * d) r s) (y z : (R × Fin m) × Fin (2 * d)) :
    ∑ a, (if Joined G b y a then 1 else 0) * changeWeight b z a ≤
      m * (k * (δ * d / (2 * d) ^ 2)) := by
  have h : ∀ r, ∑ v : Fin (2 * d), (if b y.1.1 ≠ b r ∧ G.Adj (y.1.1, y.2) (r, v) then (1 : ℝ)
      else 0) * (if b r = b z.1.1 then (1 / (2 * d) ^ 2 : ℝ) else 0) ≤
        (if b r = b z.1.1 then 1 else 0) * (δ * d / (2 * d) ^ 2) := fun r ↦ by
    by_cases hr : b r = b z.1.1
    · simp only [ite_eq_left hr, one_mul]
      rw [← sum_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases hy : b y.1.1 = b r
      · simp only [hy, ne_eq, not_true_eq_false, false_and, ite_false, sum_const_zero]
        positivity
      · refine le_trans (le_of_eq ?_) ((hlight y.1.1 r hy).1 y.2)
        simp only [ne_eq, hy, not_false_eq_true, true_and]
        rw [sum_boole, linkDegree, ← Set.ncard_coe_finset, coe_filter]
        simp only [mem_univ, true_and]
    · simp only [ite_eq_right hr, mul_zero, sum_const_zero, zero_mul, le_refl]
  refine le_trans (le_of_eq ?_) ((sum_points fun r v ↦
    (if b y.1.1 ≠ b r ∧ G.Adj (y.1.1, y.2) (r, v) then (1 : ℝ) else 0) *
      (if b r = b z.1.1 then (1 / (2 * d) ^ 2 : ℝ) else 0)).trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)))
  · exact sum_congr rfl fun a _ ↦ congrArg₂ (· * ·) (ite_congr_iff Iff.rfl) (ite_congr_iff Iff.rfl)
  refine (sum_le_sum fun r _ ↦ h r).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_rows_le hcard _) (by positivity)

end Weights

/-! ## The cost of a bad walk -/

section Cost

variable {G : SimpleGraph (R × Fin (2 * d))} {b : R → B} {k n : ℕ} {F δ τ : ℝ}
  {S : Finset (B × Fin m)} {i : B × Fin m}

/-- The sum over all closed walks of labelled points that use the draw `i`. -/
theorem sum_labelledWalks_le (hd : 0 < d) (hm : 0 < m) (hδ : 0 ≤ δ) (hdeg : ∀ v, degree G v ≤ d)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hlight : ∀ r s, b r ≠ b s → Light G (δ * d) r s) (hn : n ≤ 3) :
    ∑ t : (Fin (n + 1) → (R × Fin m) × Fin (2 * d)) × (Fin (n + 1) → (R × Fin m) × Fin (2 * d))
      with IsLabelledWalk G b S i t.1 t.2, ∏ j, pairWeight b (t.1 j) (t.2 j) ≤
        2 * (k ^ 2 * (k + 1) ^ 3) * m ^ 8 * δ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let X : Finset ((R × Fin m) × Fin (2 * d)) := univ.filter fun z ↦ b z.1.1 = i.1
  let p (y z : (R × Fin m) × Fin (2 * d)) : ℝ := if Joined G b y z then 1 else 0
  let w (a c : Fin (n + 1) → (R × Fin m) × Fin (2 * d)) : ℝ :=
    p (c (Fin.last n)) (a 0) * changeWeight b (c 0) (a 0) *
      ∏ j : Fin n, p (c j.castSucc) (a j.succ) * pairWeight b (a j.succ) (c j.succ)
  have hp : ∀ y z, 0 ≤ p y z := fun y z ↦ by
    simp only [p]
    split_ifs <;> norm_num
  have hv : ∀ y z : (R × Fin m) × Fin (2 * d), 0 ≤ changeWeight b y z := fun y z ↦ by
    unfold changeWeight
    split_ifs <;> positivity
  have hw : ∀ a c, 0 ≤ w a c := fun a c ↦ mul_nonneg (mul_nonneg (hp _ _) (hv _ _))
    (prod_nonneg fun _ _ ↦ mul_nonneg (hp _ _) (pairWeight_nonneg _ _))
  have hK : (m * d : ℝ) * ((1 + m * k) / (2 * d)) ≤ m ^ 2 * (k + 1) := by
    have e : (m * d : ℝ) * ((1 + m * k) / (2 * d)) = m * (1 + m * k) / 2 := by field_simp
    have h1 : (m : ℝ) ≤ m ^ 2 := le_self_pow₀ hm' two_ne_zero
    have h2 : (0 : ℝ) ≤ m ^ 2 * k := by positivity
    rw [e]
    nlinarith
  have row : ∀ y, ∑ z, ∑ a, p y a * pairWeight b a z ≤ (m : ℝ) ^ 2 * (k + 1) := fun y ↦ by
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (sum_pairWeight_le hd hcard a)
      (hp y a)).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (sum_joined_le hdeg y) (by positivity)).trans hK
  have col : ∀ z, ∑ y, ∑ a, p y a * pairWeight b a z ≤ (m : ℝ) ^ 2 * (k + 1) := fun z ↦ by
    rw [sum_comm]
    simp only [← sum_mul]
    have h : ∀ a, (∑ y, p y a) * pairWeight b a z ≤ m * d * pairWeight b z a := fun a ↦ by
      rw [pairWeight_comm a z]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (sum_joined_le (b := b) hdeg a))
        (pairWeight_nonneg z a)
      exact sum_congr rfl fun y _ ↦ ite_congr_iff joined_comm
    refine (sum_le_sum fun a _ ↦ h a).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_pairWeight_le hd hcard z) (by positivity)).trans hK
  have hX : (#X : ℝ) ≤ m * (k * (2 * d)) := by
    have h := sum_block_le (m := m) (d := d) hcard i.1
    rwa [sum_boole] at h
  calc _ ≤ ∑ t : (Fin (n + 1) → (R × Fin m) × Fin (2 * d)) ×
          (Fin (n + 1) → (R × Fin m) × Fin (2 * d)),
          ∑ q, (if t.2 q ∈ X then 1 else 0) * w t.1 t.2 := by
        rw [sum_filter]
        refine sum_le_sum fun t _ ↦ ?_
        have h0 : ∀ q ∈ (univ : Finset (Fin (n + 1))),
            0 ≤ (if t.2 q ∈ X then 1 else 0) * w t.1 t.2 := fun q _ ↦
          mul_nonneg (by split_ifs <;> norm_num) (hw _ _)
        split_ifs with h
        · obtain ⟨j, hj⟩ := h.new
          have hq : t.2 j ∈ X := mem_filter.mpr ⟨mem_univ _, by
            rcases hj with hj | hj
            exacts [(h.same j).symm.trans (congrArg Prod.fst hj), congrArg Prod.fst hj]⟩
          refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_univ j))
          rw [ite_eq_left hq, one_mul, Fin.prod_univ_succ]
          simp only [w, p]
          rw [ite_eq_left h.close, one_mul]
          congr 1
          · rw [pairWeight, changeWeight, ite_eq_left (h.same 0), ite_eq_right h.change,
              ite_eq_left (h.same 0)]
          · exact prod_congr rfl fun j _ ↦ by rw [ite_eq_left (h.next j), one_mul]
        · exact sum_nonneg h0
    _ = ∑ q, ∑ c, ∑ a, (if c q ∈ X then 1 else 0) * w a c := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ ↦ Fintype.sum_prod_type_right _
    _ ≤ ∑ _q : Fin (n + 1), m * (k * (δ * d / (2 * d) ^ 2)) *
          (#X * ((m : ℝ) ^ 2 * (k + 1)) ^ n) :=
        sum_le_sum fun q _ ↦ sum_walk_le (v := fun a z ↦ changeWeight b z a) hp pairWeight_nonneg
          (by positivity) (by positivity) row col (sum_change_le hδ hcard hlight) X n q
    _ ≤ 4 * (m * (k * (δ * d / (2 * d) ^ 2)) *
          (m * (k * (2 * d)) * ((m : ℝ) ^ 2 * (k + 1)) ^ 3)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 : ((n + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.succ_le_succ hn
        have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (k + 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm') (by simp)
        have h3 := pow_le_pow_right₀ h1 hn
        gcongr
    _ = _ := by
        field_simp
        ring

variable [Fintype B] {ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ}

/-- The probability of a closed walk with given points and labels. The blocks of the walk are
different, so their draws are independent. -/
theorem prob_walk_le (hd : 0 < d) (hF : 1 ≤ F) (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (hn : n ≤ 3)
    {a c : Fin (n + 1) → (R × Fin m) × Fin (2 * d)} (h : IsLabelledWalk G b S i a c) :
    prob (fun c : B × Fin m ↦ ν c.1) (fun x ↦ ∀ j, Shows b x (a j) ∧ Shows b x (c j)) ≤
      F ^ 4 * ∏ j, pairWeight b (a j) (c j) := by
  have hw := isLaws (m := m) hν
  have block : ∀ {z} j, z ∈ ({draw b (a j), draw b (c j)} : Finset (B × Fin m)) →
      z.1 = b (a j).1.1 := fun j hz ↦ by
    rcases mem_insert.mp hz with rfl | hz
    · rfl
    · rw [mem_singleton.mp hz]
      exact (h.same j).symm
  have h1 := expect_prod hw univ (fun j ↦ ({draw b (a j), draw b (c j)} : Finset (B × Fin m)))
    (fun j _ j' _ hne ↦ disjoint_left.mpr fun z hz hz' ↦
      hne (h.injective ((block j hz).symm.trans (block j' hz'))))
    (fun j x ↦ @ite ℝ (Shows b x (a j) ∧ Shows b x (c j)) (Classical.propDecidable _) 1 0)
    fun j _ x y hx ↦ ite_congr_iff (and_congr (shows_congr (hx _ (mem_insert_self _ _)))
      (shows_congr (hx _ (mem_insert_of_mem (mem_singleton_self _)))))
  have h2 : prob (fun c : B × Fin m ↦ ν c.1) (fun x ↦ ∀ j, Shows b x (a j) ∧ Shows b x (c j)) =
      ∏ j, prob (fun c : B × Fin m ↦ ν c.1) fun x ↦ Shows b x (a j) ∧ Shows b x (c j) := by
    refine Eq.trans (congrArg (expect _) (funext fun x ↦ ?_)) h1
    by_cases hx : ∀ j, Shows b x (a j) ∧ Shows b x (c j)
    · exact (ite_eq_left hx).trans (prod_eq_one fun j _ ↦ ite_eq_left (hx j)).symm
    · obtain ⟨j, hj⟩ := not_forall.mp hx
      exact (ite_eq_right hx).trans (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
  rw [h2]
  calc _ ≤ ∏ j, F * pairWeight b (a j) (c j) :=
        prod_le_prod₀ (fun j _ ↦ prob_nonneg hw _) fun j _ ↦ by
          rw [pairWeight, ite_eq_left (h.same j)]
          exact prob_pair_le hd hF hν (h.same j)
    _ = F ^ (n + 1) * ∏ j, pairWeight b (a j) (c j) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hF (Nat.succ_le_succ hn))
        (prod_nonneg fun _ _ ↦ pairWeight_nonneg _ _)

/-- The closed walks through `n + 1` blocks. -/
theorem covers_labelledWalk (hd : 0 < d) (hm : 0 < m) (hF : 1 ≤ F) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hdeg : ∀ v, degree G v ≤ d) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hlight : ∀ r s, b r ≠ b s → Light G (δ * d) r s)
    (hν : ∀ β, IsBlockLaw G b F (δ * d) β (ν β)) (hn : n ≤ 3) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i
      (fun x ↦ ∃ t ∈ univ.filter fun t : (Fin (n + 1) → (R × Fin m) × Fin (2 * d)) ×
        (Fin (n + 1) → (R × Fin m) × Fin (2 * d)) ↦ IsLabelledWalk G b S i t.1 t.2,
          ∀ j, Shows b x (t.1 j) ∧ Shows b x (t.2 j))
      (exp (8 * τ) * (F ^ 4 * (2 * (k ^ 2 * (k + 1) ^ 3) * m ^ 8 * δ))) := by
  refine (Covers.exists_mem _
    (r := fun t ↦ exp (8 * τ) * (F ^ 4 * ∏ j, pairWeight b (t.1 j) (t.2 j)))
      fun t ht ↦ ?_).mono (fun _ hx ↦ hx) ?_
  · have h := (mem_filter.mp ht).2
    let J : Finset (B × Fin m) := univ.biUnion fun j ↦ {draw b (t.1 j), draw b (t.2 j)}
    have hJ : #J ≤ 8 := (card_biUnion_le_card_mul _ _ 2 fun j _ ↦ card_le_two).trans (by
      rw [card_univ, Fintype.card_fin]
      omega)
    refine (Covers.of_event J ?_ ?_ fun x y hx ↦ ?_).mono (fun _ hx ↦ hx) (mul_le_mul
      (exp_le_exp.mpr ?_) (prob_walk_le hd hF hν hn h) (prob_nonneg (isLaws hν) _) (exp_pos _).le)
    · obtain ⟨j, hj⟩ := h.new
      refine mem_biUnion.mpr ⟨j, mem_univ j, ?_⟩
      rcases hj with hj | hj <;> simp [hj]
    · exact biUnion_subset.mpr fun j _ ↦
        insert_subset (h.mem j).1 (singleton_subset_iff.mpr (h.mem j).2)
    · exact forall_congr' fun j ↦ and_congr
        (shows_congr (hx _ (mem_biUnion.mpr ⟨j, mem_univ j, mem_insert_self _ _⟩)))
        (shows_congr (hx _ (mem_biUnion.mpr
          ⟨j, mem_univ j, mem_insert_of_mem (mem_singleton_self _)⟩)))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hτ
  · rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_labelledWalks_le hd hm hδ hdeg hcard hlight hn) (by positivity)) (exp_pos _).le

/-- A constant that depends only on `k` and `F`. -/
def walkConst (k : ℕ) (F : ℝ) : ℝ := 6 * F ^ 4 * (k ^ 2 * (k + 1) ^ 3)

theorem walkConst_nonneg (k : ℕ) {F : ℝ} (hF : 1 ≤ F) : 0 ≤ walkConst k F := by
  have : 0 ≤ F := zero_le_one.trans hF
  unfold walkConst
  positivity

/-- **A bad walk that needs the new draw `i`** is covered at a cost of at most a multiple of
`δ`. -/
theorem covers_hasBadWalk {G : SimpleGraph (R × Fin (2 * d))} {b : R → B} {k : ℕ} {F δ τ : ℝ}
    {ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ} (hd : 0 < d) (hm : 0 < m) (hF : 1 ≤ F)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hdeg : ∀ v, degree G v ≤ d)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hlight : ∀ r s, b r ≠ b s → Light G (δ * d) r s)
    (hν : ∀ β, IsBlockLaw G b F (δ * d) β (ν β)) (S : Finset (B × Fin m)) (i : B × Fin m)
    (_hi : i ∈ S) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i
      (fun x ↦ ¬HasBadWalk (sampleGraph G b x) (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ S.erase i) ∧
        HasBadWalk (sampleGraph G b x) (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ S))
      (walkConst k F * exp (8 * τ) * m ^ 8 * δ) := by
  refine (Covers.exists_mem ({1, 2, 3} : Finset ℕ) fun n hn ↦ covers_labelledWalk (n := n)
    hd hm hF hδ hτ hdeg hcard hlight hν (by simp at hn; omega)).mono (fun x hx ↦ ?_) ?_
  · obtain ⟨h0, n, hn, a, c, hT, hw⟩ := hx
    refine ⟨n, hn, (fun j ↦ (a j, (label b x (a j)).2), fun j ↦ (c j, (label b x (c j)).2)),
      mem_filter.mpr ⟨mem_univ _, hw.same, hw.injective, hw.next, hw.close,
        fun e ↦ hw.change (congrArg Prod.fst e), hT, ?_⟩, fun j ↦ ⟨rfl, rfl⟩⟩
    by_contra hnew
    push Not at hnew
    exact h0 ⟨n, hn, a, c, fun j ↦ ⟨mem_erase.mpr ⟨(hnew j).1, (hT j).1⟩,
      mem_erase.mpr ⟨(hnew j).2, (hT j).2⟩⟩, hw⟩
  · rw [sum_const, show #({1, 2, 3} : Finset ℕ) = 3 from rfl, nsmul_eq_mul]
    refine le_of_eq ?_
    unfold walkConst
    push_cast
    ring

end Cost

end WeakLinks
