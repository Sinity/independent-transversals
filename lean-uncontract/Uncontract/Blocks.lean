module

public import Uncontract.Basic

/-! # Dyadic blocks

`Row j` is the set of the `2 ^ j` rows of a block of level `j`. The first bit says in which half of
the block a row is. `sep r s` is the level of the smallest block that contains `r` and `s`.

Every label has a kind, a natural number. In a block of level `j` the kinds `1, …, j` are the shores
of the complete links of these levels, the other kinds are free. A choice of kinds is `Good` if no
link of level at most `j` has both shores used. `F j w` is the weight of all good choices. -/

@[expose] public section

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

/-- The rows of a block of level `j`. -/
def Row : ℕ → Type
  | 0 => Unit
  | j + 1 => Bool × Row j

instance : ∀ j, Fintype (Row j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 => letI := instFintypeRow j; inferInstanceAs (Fintype (Bool × Row j))

instance : ∀ j, DecidableEq (Row j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | j + 1 => letI := instDecidableEqRow j; inferInstanceAs (DecidableEq (Bool × Row j))

theorem card_row : ∀ j, Fintype.card (Row j) = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    have : Fintype.card (Row (j + 1)) = Fintype.card (Bool × Row j) := rfl
    rw [this, Fintype.card_prod, card_row j, Fintype.card_bool, pow_succ, mul_comm]

/-- The level of the smallest block that contains both rows. -/
def sep : ∀ j, Row j → Row j → ℕ
  | 0, _, _ => 0
  | j + 1, r, s => if r.1 = s.1 then sep j r.2 s.2 else j + 1

theorem sep_succ (j : ℕ) (b c : Bool) (r s : Row j) :
    sep (j + 1) (b, r) (c, s) = if b = c then sep j r s else j + 1 := rfl

theorem sep_le : ∀ j r s, sep j r s ≤ j
  | 0, _, _ => le_rfl
  | j + 1, (b, r), (c, s) => by
    rw [sep_succ]; split_ifs
    · exact (sep_le j r s).trans (Nat.le_succ j)
    · exact le_rfl

theorem sep_comm : ∀ j r s, sep j r s = sep j s r
  | 0, _, _ => rfl
  | j + 1, (b, r), (c, s) => by rw [sep_succ, sep_succ, sep_comm j r s]; simp only [eq_comm]

theorem sep_self : ∀ j r, sep j r r = 0
  | 0, _ => rfl
  | j + 1, (b, r) => by rw [sep_succ, ite_eq_left rfl, sep_self j r]

/-- No link of level at most `j` has both shores used. -/
def Good (j : ℕ) (κ : Row j → ℕ) : Prop := ∀ r s, κ r = κ s → κ r ≠ 0 → sep j r s ≠ κ r

/-- The kinds that are free in a block of level `j`. -/
def Free (j i : ℕ) : Prop := i = 0 ∨ j < i

theorem good_zero (κ : Row 0 → ℕ) : Good 0 κ := fun _ _ _ h h' => h h'.symm

theorem good_succ {j : ℕ} {κ : Row (j + 1) → ℕ} :
    Good (j + 1) κ ↔ Good j (fun r => κ (false, r)) ∧ Good j (fun r => κ (true, r)) ∧
      ¬ ((∃ r, κ (false, r) = j + 1) ∧ ∃ r, κ (true, r) = j + 1) := by
  constructor
  · intro h
    refine ⟨fun r s h1 h2 h3 => h (false, r) (false, s) h1 h2 (by rw [sep_succ, ite_eq_left rfl]; exact h3),
      fun r s h1 h2 h3 => h (true, r) (true, s) h1 h2 (by rw [sep_succ, ite_eq_left rfl]; exact h3), ?_⟩
    rintro ⟨⟨r, hr⟩, s, hs⟩
    refine h (false, r) (true, s) (hr.trans hs.symm) (by rw [hr]; exact Nat.succ_ne_zero j) ?_
    rw [sep_succ, hr]; simp
  · rintro ⟨h0, h1, h2⟩ ⟨b, r⟩ ⟨c, s⟩ e1 e2 e3
    rw [sep_succ] at e3
    split_ifs at e3 with hbc
    · subst hbc
      cases b
      · exact h0 r s e1 e2 e3
      · exact h1 r s e1 e2 e3
    · cases b <;> cases c <;> try exact absurd rfl hbc
      · exact h2 ⟨⟨r, e3.symm⟩, s, (e3.trans e1).symm⟩
      · exact h2 ⟨⟨s, (e3.trans e1).symm⟩, r, e3.symm⟩

theorem free_iff (j i : ℕ) : Free j i ↔ i = j + 1 ∨ Free (j + 1) i := by
  unfold Free
  constructor
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h.symm
  · rintro (h | h | h)
    · exact Or.inr (by omega)
    · exact Or.inl h
    · exact Or.inr (by omega)

theorem not_free_succ (j : ℕ) : ¬ Free (j + 1) (j + 1) := by unfold Free; omega

theorem not_free_iff (j i : ℕ) : ¬ Free (j + 1) i ↔ ¬ Free j i ∨ i = j + 1 := by
  rw [free_iff j i]
  by_cases h : i = j + 1
  · subst h; simp [not_free_succ]
  · simp [h]

/-- A good choice always uses a free kind. -/
theorem Good.exists_free : ∀ {j : ℕ} {κ : Row j → ℕ}, Good j κ → ∃ r, Free j (κ r)
  | 0, κ, _ => ⟨(), Nat.eq_zero_or_pos _⟩
  | j + 1, κ, h => by
    obtain ⟨h0, h1, h2⟩ := good_succ.1 h
    obtain ⟨r, hr⟩ := h0.exists_free
    obtain ⟨s, hs⟩ := h1.exists_free
    unfold Free at *
    by_cases e : κ (false, r) = j + 1
    · refine ⟨(true, s), ?_⟩
      have : κ (true, s) ≠ j + 1 := fun e' => h2 ⟨⟨r, e⟩, s, e'⟩
      omega
    · exact ⟨(false, r), by omega⟩

variable {Λ : Type} [Fintype Λ] (kind : Λ → ℕ)

/-- The weight of all good choices of labels. -/
noncomputable def F (j : ℕ) (w : Row j → Λ → ℝ) : ℝ :=
  ∑ t : Row j → Λ, if Good j (fun r => kind (t r)) then ∏ r, w r (t r) else 0

/-- The labels of kind `i` lose their weight. -/
noncomputable def without {R : Type} (i : ℕ) (w : R → Λ → ℝ) : R → Λ → ℝ :=
  fun r a => if kind a = i then 0 else w r a

theorem prod_without {R : Type} [Fintype R] (i : ℕ) (w : R → Λ → ℝ) (t : R → Λ) :
    ∏ r, without kind i w r (t r) = if ∃ r, kind (t r) = i then 0 else ∏ r, w r (t r) := by
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    exact prod_eq_zero (mem_univ r) (by simp [without, hr])
  · push Not at h
    exact prod_congr rfl fun r _ => by simp [without, h r]

/-- A choice on a block is a pair of choices on its halves. -/
theorem sum_halves {α : Type} [Fintype α] (j : ℕ) (f : (Row (j + 1) → α) → ℝ) :
    ∑ t, f t = ∑ p : (Row j → α) × (Row j → α),
      f (fun r => if r.1 = false then p.1 r.2 else p.2 r.2) := by
  symm
  refine sum_nbij' (fun p r => if r.1 = false then p.1 r.2 else p.2 r.2)
    (fun t => (fun r => t (false, r), fun r => t (true, r))) (by simp) (by simp) ?_ ?_ (by simp)
  · intro p _; simp
  · intro t _
    funext ⟨b, r⟩
    cases b <;> simp

theorem prod_halves (j : ℕ) (f : Row (j + 1) → ℝ) :
    ∏ r, f r = (∏ r, f (false, r)) * ∏ r, f (true, r) := by
  refine (Fintype.prod_prod_type (fun r : Bool × Row j => f r)).trans ?_
  rw [Fintype.prod_bool, mul_comm]

/-- The recursion for the weight of the good choices. -/
theorem F_succ (j : ℕ) (w : Row (j + 1) → Λ → ℝ) :
    F kind (j + 1) w =
      F kind j (without kind (j + 1) fun r => w (false, r)) * F kind j (fun r => w (true, r)) +
      F kind j (fun r => w (false, r)) * F kind j (without kind (j + 1) fun r => w (true, r)) -
      F kind j (without kind (j + 1) fun r => w (false, r)) *
        F kind j (without kind (j + 1) fun r => w (true, r)) := by
  unfold F
  rw [sum_halves]
  simp only [sum_mul_sum, ← sum_product', ← sum_add_distrib, ← sum_sub_distrib, univ_product_univ]
  refine sum_congr rfl fun p _ => ?_
  simp only [good_succ, prod_halves, prod_without, ite_true, Bool.true_eq_false, ite_false]
  by_cases h0 : Good j fun r => kind (p.1 r)
  · by_cases h1 : Good j fun r => kind (p.2 r)
    · by_cases e0 : ∃ r, kind (p.1 r) = j + 1
      · by_cases e1 : ∃ r, kind (p.2 r) = j + 1
        · simp [h0, h1, e0, e1]
        · simp only [h0, h1, e0, e1]; simp
      · by_cases e1 : ∃ r, kind (p.2 r) = j + 1
        · simp only [h0, h1, e0, e1]; simp
        · simp only [h0, h1, e0, e1]; simp
    · simp only [h0, h1]; simp
  · simp only [h0]; simp

theorem F_nonneg (j : ℕ) {w : Row j → Λ → ℝ} (hw : ∀ r a, 0 ≤ w r a) : 0 ≤ F kind j w := by
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact prod_nonneg fun _ _ => hw _ _
  · exact le_rfl

theorem F_mono (j : ℕ) {w v : Row j → Λ → ℝ} (hw : ∀ r a, 0 ≤ w r a) (h : ∀ r a, w r a ≤ v r a) :
    F kind j w ≤ F kind j v := by
  refine sum_le_sum fun t _ => ?_
  split_ifs
  · exact prod_le_prod₀ (fun _ _ => hw _ _) fun _ _ => h _ _
  · exact le_rfl

theorem F_zero (w : Row 0 → Λ → ℝ) : F kind 0 w = ∑ a, w () a := by
  unfold F
  simp only [good_zero, ite_true]
  exact Fintype.sum_equiv (Equiv.funUnique Unit Λ) _ _ fun t => by
    have : ∏ r : Row 0, w r (t r) = ∏ r : Unit, w r (t r) := rfl
    rw [this, Fintype.prod_unique]; rfl

/-- Weights with disjoint sets of free kinds: the good choices for one are none for the other. -/
theorem F_add_le (j : ℕ) {w v u : Row j → Λ → ℝ} (hw : ∀ r a, 0 ≤ w r a) (hv : ∀ r a, 0 ≤ v r a)
    (hwu : ∀ r a, w r a ≤ u r a) (hvu : ∀ r a, v r a ≤ u r a)
    (h : ∀ r a, Free j (kind a) → w r a = 0 ∨ v r a = 0) :
    F kind j w + F kind j v ≤ F kind j u := by
  unfold F
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split_ifs with hg
  · obtain ⟨r, hr⟩ := hg.exists_free
    rcases h r _ hr with h | h
    · rw [prod_eq_zero (mem_univ r) h, zero_add]
      exact prod_le_prod₀ (fun _ _ => hv _ _) fun _ _ => hvu _ _
    · rw [prod_eq_zero (f := fun r => v r (t r)) (mem_univ r) h, add_zero]
      exact prod_le_prod₀ (fun _ _ => hw _ _) fun _ _ => hwu _ _
  · simp

/-! ## Weights that depend on the kind only -/

/-- `W e j u`: the normalized weight of the good choices of a block of level `j`, if the shores of
level `i` have weight `e ^ (i - 1)` and the free labels have mean weight `u`. -/
noncomputable def W (e : ℝ) : ℕ → ℝ → ℝ
  | 0, u => 2 * u
  | j + 1, u => 2 * W e j (u / 2) * W e j ((e ^ j + u) / 2) - W e j (u / 2) ^ 2

theorem W_succ (e : ℝ) (j : ℕ) (u : ℝ) :
    W e (j + 1) u = 2 * W e j (u / 2) * W e j ((e ^ j + u) / 2) - W e j (u / 2) ^ 2 := rfl

theorem sum_free_succ (j : ℕ) (v : Λ → ℝ) :
    ∑ a with Free j (kind a), v a =
      ∑ a with kind a = j + 1, v a + ∑ a with Free (j + 1) (kind a), v a := by
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact free_iff j _
  · rw [disjoint_filter]
    exact fun a _ h => h ▸ not_free_succ j

theorem F_eq (d e : ℝ) : ∀ (j : ℕ) (v : Λ → ℝ) (u : ℝ),
    (∀ i < j, (#{a | kind a = i + 1} : ℝ) * 2 ^ i = d) →
    (∀ a, kind a ≠ 0 → kind a ≤ j → v a = e ^ (kind a - 1)) →
    (∑ a with Free j (kind a), v a) * 2 ^ j = 2 * d * u →
    F kind j (fun _ => v) = d ^ 2 ^ j * W e j u
  | 0, v, u, _, _, h => by
    rw [F_zero, pow_zero, pow_one, W, ← mul_assoc, mul_comm d 2, ← h, pow_zero, mul_one]
    refine (sum_filter_of_ne fun a _ _ => ?_).symm
    unfold Free; omega
  | j + 1, v, u, hc, hv, h => by
    have hz : ∀ b : Bool, (without kind (j + 1) fun r => (fun _ => v : Row (j + 1) → Λ → ℝ) (b, r)) =
        fun _ : Row j => fun a => if kind a = j + 1 then 0 else v a := fun b => rfl
    have hs := sum_free_succ kind j v
    have h1 : ∑ a with kind a = j + 1, v a = #{a | kind a = j + 1} * e ^ j := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a ha => ?_
      have ha := (mem_filter.1 ha).2
      rw [hv a (by omega) (by omega), ha, Nat.add_sub_cancel]
    have hcj := hc j (Nat.lt_succ_self j)
    have ha : F kind j (fun _ => v) = d ^ 2 ^ j * W e j ((e ^ j + u) / 2) := by
      refine F_eq d e j v _ (fun i hi => hc i (by omega)) (fun a h0 h1 => hv a h0 (by omega)) ?_
      rw [hs, h1]
      rw [pow_succ] at h
      linear_combination e ^ j * hcj + h / 2
    have hb : F kind j (fun _ a => if kind a = j + 1 then 0 else v a) =
        d ^ 2 ^ j * W e j (u / 2) := by
      refine F_eq d e j _ _ (fun i hi => hc i (by omega)) (fun a h0 h1 => ?_) ?_
      · rw [ite_eq_right (by omega)]; exact hv a h0 (by omega)
      · have e1 : ∑ a with kind a = j + 1, (if kind a = j + 1 then 0 else v a) = 0 :=
          sum_eq_zero fun a ha => ite_eq_left (mem_filter.1 ha).2
        have e2 : ∑ a with Free (j + 1) (kind a), (if kind a = j + 1 then 0 else v a) =
            ∑ a with Free (j + 1) (kind a), v a := by
          refine sum_congr rfl fun a ha => ite_eq_right ?_
          have := (mem_filter.1 ha).2
          unfold Free at this; omega
        rw [sum_free_succ, e1, e2, zero_add]
        rw [pow_succ] at h
        linear_combination h / 2
    rw [F_succ, hz false, ha, hb, W_succ, pow_succ 2 j, pow_mul]
    ring

/-! ## A lower bound by geometric means -/

/-- In a block of level `j` all free kinds but `i` lose their weight. -/
noncomputable def only {R : Type} (j i : ℕ) (w : R → Λ → ℝ) : R → Λ → ℝ :=
  fun r a => if Free j (kind a) ∧ kind a ≠ i then 0 else w r a

theorem only_nonneg {R : Type} (j i : ℕ) {w : R → Λ → ℝ} (hw : ∀ r a, 0 ≤ w r a) (r : R) (a : Λ) :
    0 ≤ only kind j i w r a := by
  unfold only; split_ifs
  · exact le_rfl
  · exact hw r a

theorem two_mul_exp_le (a b : ℝ) : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  have h : ∀ x y : ℝ, 2 * (x * y) ≤ x * x + y * y := fun x y => by nlinarith [sq_nonneg (x - y)]
  have := h (Real.exp (a / 2)) (Real.exp (b / 2))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at this
  convert this using 2 <;> [congr 1; congr 1; congr 1] <;> ring_nf

theorem exp_log_two_add_le (a b : ℝ) :
    Real.exp (Real.log 2 + (a + b) / 2) ≤ Real.exp a + Real.exp b := by
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  exact two_mul_exp_le a b

theorem exp_le_sum {α : Type} (s : Finset α) (hs : s.Nonempty) (ℓ : α → ℝ) :
    Real.exp (Real.log #s + 1 / #s * ∑ a ∈ s, ℓ a) ≤ ∑ a ∈ s, Real.exp (ℓ a) := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 / #s : ℝ)) (fun a => Real.exp (ℓ a))
    (fun _ _ => by positivity) (by simp [hc.ne']) fun a _ => (Real.exp_pos _).le
  simp_rw [← Real.exp_mul] at h
  rw [← Real.exp_sum, ← mul_sum] at h
  rw [Real.exp_add, Real.exp_log hc, mul_sum]
  simp_rw [mul_comm (1 / (#s : ℝ)) (ℓ _)]
  calc (#s : ℝ) * Real.exp (∑ i ∈ s, ℓ i * (1 / #s)) ≤
        #s * (1 / #s * ∑ a ∈ s, Real.exp (ℓ a)) := by gcongr
    _ = _ := by field_simp

/-- If `i` is a free kind, the good choices without other free kinds have at least the weight
`2 ^ j c d ^ (2 ^ j - 1)` times a product of powers of the weights, where `c` is the number of labels of
kind `i`. Every step is the inequality of the means for two numbers. -/
theorem exp_le_F (d : ℝ) (hd : 0 < d) : ∀ (j i : ℕ) (ℓ : Row j → Λ → ℝ),
    (∀ i < j, (#{a | kind a = i + 1} : ℝ) * 2 ^ i = d) →
    Free j i → 0 < #{a | kind a = i} →
    Real.exp (Real.log (2 ^ j * #{a | kind a = i}) + (2 ^ j - 1) * Real.log d +
      1 / (2 * d) * ∑ r, ∑ a with ¬ Free j (kind a), ℓ r a +
      1 / (2 ^ j * #{a | kind a = i}) * ∑ r, ∑ a with kind a = i, ℓ r a) ≤
    F kind j (only kind j i fun r a => Real.exp (ℓ r a))
  | 0, i, ℓ, _, _, hc => by
    have h1 : ∀ f : Row 0 → ℝ, ∑ r, f r = f () := fun f => Fintype.sum_unique (ι := Unit) f
    have h2 : ∀ a, Free 0 (kind a) := fun a => Nat.eq_zero_or_pos _
    rw [F_zero]
    simp only [h1, h2, not_true_eq_false, filter_false, sum_empty, mul_zero, add_zero, pow_zero,
      one_mul, sub_self, zero_mul, only, true_and]
    refine (exp_le_sum _ (card_pos.1 hc) _).trans (le_of_eq ?_)
    rw [sum_filter]
    exact sum_congr rfl fun a _ => by split_ifs <;> first | rfl | contradiction
  | j + 1, i, ℓ, hd', hi, hc => by
    have hcj := hd' j (Nat.lt_succ_self j)
    have hij : i ≠ j + 1 := by unfold Free at hi; omega
    have hi' : Free j i := by unfold Free at *; omega
    have hj' : Free j (j + 1) := by unfold Free; omega
    have hcj' : 0 < #{a | kind a = j + 1} := by
      rw [Nat.pos_iff_ne_zero]; intro h; rw [h] at hcj; simp at hcj; exact hd.ne hcj
    set c : ℝ := (#{a | kind a = i} : ℝ) with hcdef
    have hcp : 0 < c := Nat.cast_pos.2 hc
    let ℓb : Bool → Row j → Λ → ℝ := fun b r => ℓ (b, r)
    have IH := fun b i' (hi' : Free j i') (hc' : 0 < #{a | kind a = i'}) =>
      exp_le_F d hd j i' (ℓb b) (fun i hi => hd' i (by omega)) hi' hc'
    let w : Row (j + 1) → Λ → ℝ := only kind (j + 1) i fun r a => Real.exp (ℓ r a)
    -- the recursion, bounded from below
    let P : Bool → ℕ → ℝ := fun b i' => F kind j (only kind j i' fun r a => Real.exp (ℓb b r a))
    have hw0 : ∀ r a, 0 ≤ w r a := only_nonneg kind _ _ fun _ _ => (Real.exp_pos _).le
    have hz : ∀ b, F kind j (without kind (j + 1) fun r => w (b, r)) = P b i := by
      intro b
      simp only [P]
      congr 1
      funext r a
      simp only [without, w, only, ℓb]
      unfold Free at *
      by_cases h1 : kind a = j + 1
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        congr 1
        exact propext (by omega)
    have hP : ∀ b i', 0 ≤ P b i' := fun b i' =>
      F_nonneg _ _ (only_nonneg kind _ _ fun _ _ => (Real.exp_pos _).le)
    have hadd : ∀ b, P b i + P b (j + 1) ≤ F kind j fun r => w (b, r) := by
      intro b
      refine F_add_le kind j (only_nonneg kind _ _ fun _ _ => (Real.exp_pos _).le)
        (only_nonneg kind _ _ fun _ _ => (Real.exp_pos _).le) ?_ ?_ ?_
      · intro r a
        simp only [w, only, ℓb]
        unfold Free at *
        split_ifs <;> first | exact le_rfl | exact (Real.exp_pos _).le | omega
      · intro r a
        simp only [w, only, ℓb]
        unfold Free at *
        split_ifs <;> first | exact le_rfl | exact (Real.exp_pos _).le | omega
      · intro r a ha
        simp only [only]
        by_cases h : kind a = i
        · right; rw [ite_eq_left ⟨ha, by omega⟩]
        · left; rw [ite_eq_left ⟨ha, h⟩]
    have hrec : P false i * P true (j + 1) + P false (j + 1) * P true i ≤ F kind (j + 1) w := by
      rw [F_succ, hz, hz]
      have h1 := hadd false
      have h2 := hadd true
      nlinarith [hP false i, hP true i, hP false (j + 1), hP true (j + 1)]
    refine le_trans ?_ hrec
    have I0 := IH false i hi' hc
    have I1 := IH true i hi' hc
    have J0 := IH false (j + 1) hj' hcj'
    have J1 := IH true (j + 1) hj' hcj'
    refine le_trans ?_ (add_le_add
      (mul_le_mul I0 J1 (Real.exp_pos _).le (hP _ _)) (mul_le_mul J0 I1 (Real.exp_pos _).le (hP _ _)))
    rw [← Real.exp_add, ← Real.exp_add]
    refine le_trans ?_ (exp_log_two_add_le _ _)
    refine le_of_eq (congrArg _ ?_)
    -- linear arithmetic with the sums of the logarithms
    have hsum : ∀ (f : Row (j + 1) → ℝ), ∑ r, f r = ∑ r, f (false, r) + ∑ r, f (true, r) := by
      intro f
      refine (Fintype.sum_prod_type (fun r : Bool × Row j => f r)).trans ?_
      rw [Fintype.sum_bool, add_comm]
    have hsh : ∀ f : Λ → ℝ, ∑ a with ¬ Free (j + 1) (kind a), f a =
        ∑ a with ¬ Free j (kind a), f a + ∑ a with kind a = j + 1, f a := by
      intro f
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_union]
        exact not_free_iff j _
      · rw [disjoint_filter]
        exact fun a _ h h' => h (h' ▸ hj')
    have hcj2 : (2 : ℝ) ^ j * #{a | kind a = j + 1} = d := by rw [mul_comm]; exact hcj
    have hl2 : Real.log (2 ^ (j + 1) * c) = Real.log 2 + Real.log (2 ^ j * c) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    simp only [← hcdef, hsum, hsh, sum_add_distrib, hcj2, hl2, ℓb]
    have e2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e2]
    generalize Real.log 2 = l2
    generalize Real.log (2 ^ j * c) = lc
    generalize Real.log d = ld
    field_simp
    ring

end Uncontract
