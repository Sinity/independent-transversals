module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Tuples divided into two groups

`six_le`: the positions of a tuple that meets at least two rows can be divided into two groups
without a common row in at least two ways, and in at least six ways if there are three rows.
`split_le`: the weight of all tuples that are divided by a set `I` of positions is at most a sum over
pairs of labels, one from each group.
-/

@[expose] public noncomputable section
open Finset
open scoped Classical
namespace PerfectRows

section Count

variable {m : ℕ} {ι : Type*}

/-- The groups `I` and `Iᶜ` have no common row. -/
def Sep (g : Fin m → ι) (I : Finset (Fin m)) : Prop := ∀ i ∈ I, ∀ j ∉ I, g i ≠ g j

/-- Each of the groups is in one row. -/
def Two (g : Fin m → ι) (I : Finset (Fin m)) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, g i = g j) ∧ ∀ i ∉ I, ∀ j ∉ I, g i = g j

/-- The divisions into two nonempty groups. -/
def parts (m : ℕ) : Finset (Finset (Fin m)) := {I | I.Nonempty ∧ Iᶜ.Nonempty}

theorem card_parts {n : ℕ} (hn : 0 < n) : #(parts n) = 2 ^ n - 2 := by
  have h : parts n = univ \ {∅, univ} := by
    ext I
    simp only [parts, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or,
      ← ne_empty_iff_nonempty, ne_eq, compl_eq_empty_iff]
  have : NeZero n := ⟨hn.ne'⟩
  rw [h, card_sdiff_of_subset (subset_univ _), card_pair (univ_nonempty.ne_empty.symm)]
  simp

theorem le_sum_parts {n : ℕ} (hn : 0 < n) (g : Fin m → ι) (e : Fin n → Fin m)
    (he : Function.Injective (g ∘ e)) {F : Finset (Fin m) → ℕ} {c : ℕ}
    (hF : ∀ T ∈ parts n, Sep g {i | ∃ t ∈ T, g i = g (e t)} →
      c ≤ F {i | ∃ t ∈ T, g i = g (e t)}) :
    (2 ^ n - 2) * c ≤ ∑ I ∈ parts m, F I := by
  let J : Finset (Fin n) → Finset (Fin m) := fun T => {i | ∃ t ∈ T, g i = g (e t)}
  have hJ : ∀ T t, e t ∈ J T ↔ t ∈ T := fun T t => by
    simp only [J, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨s, hs, h⟩ => he h ▸ hs, fun h => ⟨t, h, rfl⟩⟩
  have inj : Set.InjOn J (parts n : Set (Finset (Fin n))) := fun T _ T' _ h => by
    ext t; rw [← hJ, h, hJ]
  have hsep : ∀ T, Sep g (J T) := fun T i hi j hj h => by
    simp only [J, mem_filter, mem_univ, true_and] at hi hj
    obtain ⟨t, ht, h2⟩ := hi
    exact hj ⟨t, ht, h ▸ h2⟩
  have hsub : (parts n).image J ⊆ parts m := by
    intro I hI
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hI
    simp only [parts, mem_filter, mem_univ, true_and] at hT ⊢
    obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := hT
    exact ⟨⟨e t, (hJ T t).mpr ht⟩, ⟨e s, mem_compl.mpr fun h => mem_compl.mp hs ((hJ T s).mp h)⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [sum_image inj, ← card_parts hn, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun T hT => hF T hT (hsep T)

theorem eq_singleton_of_parts : ∀ T : Finset (Fin 2),
    T.Nonempty ∧ Tᶜ.Nonempty → T = {0} ∨ T = {1} := by decide

theorem six_le (g : Fin m → ι) (h : ¬∀ i j, g i = g j) :
    6 ≤ ∑ I ∈ parts m, if Sep g I then (1 + if Two g I then 2 else 0) else 0 := by
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  by_cases h2 : ∀ i, g i = g a ∨ g i = g b
  · refine le_sum_parts (n := 2) (c := 3) two_pos g ![a, b] ?_ fun T hT hs => ?_
    · intro s t hst
      fin_cases s <;> fin_cases t <;> simp_all [eq_comm]
    · have hT' := eq_singleton_of_parts T (mem_filter.mp hT).2
      have two : Two g {i | ∃ t ∈ T, g i = g (![a, b] t)} := by
        rcases hT' with rfl | rfl
        · refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩ <;>
            simp only [mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
              Matrix.cons_val_zero] at hi hj
          · exact hi.trans hj.symm
          · exact ((h2 i).resolve_left hi).trans ((h2 j).resolve_left hj).symm
        · refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩ <;>
            simp only [mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
              Matrix.cons_val_one] at hi hj
          · exact hi.trans hj.symm
          · exact ((h2 i).resolve_right hi).trans ((h2 j).resolve_right hj).symm
      rw [ite_eq_left hs, ite_eq_left two]
  · push Not at h2
    obtain ⟨c, hca, hcb⟩ := h2
    refine le_sum_parts (n := 3) (c := 1) three_pos g ![a, b, c] ?_ fun T hT hs => ?_
    · intro s t hst
      fin_cases s <;> fin_cases t <;> simp_all [eq_comm]
    · rw [ite_eq_left hs]
      exact Nat.le_add_right _ _

end Count

section Split

variable {V : Type*} [Fintype V] {m : ℕ}

theorem split_le {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (adj : V → V → Prop) (ρ : V → V → V → Prop)
    (Q : (Fin m → V) → Prop) [∀ v u, Decidable (adj v u)] [∀ u v w, Decidable (ρ u v w)]
    [DecidablePred Q] {I : Finset (Fin m)} {a b : Fin m} (ha : a ∈ I) (hb : b ∉ I)
    (hQ : ∀ f, Q f → adj (f a) (f b) ∧ (∀ i ∈ I, ρ (f b) (f a) (f i)) ∧
      ∀ i ∉ I, ρ (f a) (f b) (f i)) :
    ∑ f : Fin m → V, (if Q f then ∏ i, x (f i) else 0) ≤
      ∑ v, ∑ u, if adj v u then x v * x u * ((∑ w, if ρ u v w then x w else 0) ^ (#I - 1) *
        (∑ w, if ρ v u w then x w else 0) ^ (#Iᶜ - 1)) else 0 := by
  have hab : b ≠ a := fun h => hb (h ▸ ha)
  let g : V → V → Fin m → V → ℝ := fun v u i w =>
    if i = a then (if w = v then x v else 0) else if i = b then (if w = u then x u else 0) else
      if i ∈ I then (if ρ u v w then x w else 0) else if ρ v u w then x w else 0
  have g0 : ∀ v u i w, 0 ≤ g v u i w := fun v u i w => by
    have h1 := hx v
    have h2 := hx u
    have h3 := hx w
    simp only [g]
    split_ifs <;> first | assumption | exact le_rfl
  have hprod : ∀ v u, x v * x u * ((∑ w, if ρ u v w then x w else 0) ^ (#I - 1) *
      (∑ w, if ρ v u w then x w else 0) ^ (#Iᶜ - 1)) = ∑ f : Fin m → V, ∏ i, g v u i (f i) := by
    intro v u
    have h1 : ∑ f : Fin m → V, ∏ i, g v u i (f i) = ∏ i, ∑ w, g v u i w := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [h1, ← prod_mul_prod_compl I, ← mul_prod_erase I _ ha,
      ← mul_prod_erase Iᶜ _ (mem_compl.mpr hb)]
    have h2 : ∑ w, g v u a w = x v := by simp [g]
    have h3 : ∑ w, g v u b w = x u := by simp [g, hab]
    have h4 : ∏ i ∈ I.erase a, ∑ w, g v u i w = (∑ w, if ρ u v w then x w else 0) ^ (#I - 1) := by
      rw [← card_erase_of_mem ha, ← prod_const]
      refine prod_congr rfl fun i hi => sum_congr rfl fun w _ => ?_
      rw [mem_erase] at hi
      have h5 : i ≠ b := fun h => hb (h ▸ hi.2)
      simp only [g, hi.1, h5, hi.2, ite_true, ite_false]
    have h6 : ∏ i ∈ Iᶜ.erase b, ∑ w, g v u i w =
        (∑ w, if ρ v u w then x w else 0) ^ (#Iᶜ - 1) := by
      rw [← card_erase_of_mem (mem_compl.mpr hb), ← prod_const]
      refine prod_congr rfl fun i hi => sum_congr rfl fun w _ => ?_
      rw [mem_erase, mem_compl] at hi
      have h5 : i ≠ a := fun h => hi.2 (h ▸ ha)
      simp only [g, hi.1, h5, hi.2, ite_false]
    rw [h2, h3, h4, h6]
    ring
  have hle : ∀ f : Fin m → V, (if Q f then ∏ i, x (f i) else 0) ≤
      ∑ v, ∑ u, if adj v u then ∏ i, g v u i (f i) else 0 := by
    intro f
    have t0 : ∀ v u, 0 ≤ if adj v u then ∏ i, g v u i (f i) else 0 := fun v u => by
      split_ifs
      exacts [prod_nonneg fun i _ => g0 _ _ _ _, le_rfl]
    by_cases h : Q f
    · obtain ⟨h1, h2, h3⟩ := hQ f h
      rw [ite_eq_left h]
      refine le_trans ?_ (single_le_sum (fun v _ => sum_nonneg fun u _ => t0 v u) (mem_univ (f a)))
      refine le_trans ?_ (single_le_sum (fun u _ => t0 (f a) u) (mem_univ (f b)))
      rw [ite_eq_left h1]
      refine le_of_eq (prod_congr rfl fun i _ => ?_)
      simp only [g]
      by_cases hia : i = a
      · subst hia; simp
      by_cases hib : i = b
      · subst hib; simp [hia]
      by_cases hi : i ∈ I
      · simp [hia, hib, hi, h2 i hi]
      · simp [hia, hib, hi, h3 i hi]
    · rw [ite_eq_right h]
      exact sum_nonneg fun v _ => sum_nonneg fun u _ => t0 v u
  refine (sum_le_sum fun f _ => hle f).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [hprod]
  · exact sum_const_zero

end Split

/-! ### The sums over all divisions -/

section Powers

variable {m : ℕ} {a b : ℝ}

/-- The sum over all divisions into two groups. -/
def splitSum (m : ℕ) (a b : ℝ) : ℝ := ∑ I ∈ parts m, a ^ (#I - 1) * b ^ (#Iᶜ - 1)

theorem splitSum_comm : splitSum m a b = splitSum m b a := by
  refine sum_nbij' compl compl ?_ ?_ (fun I _ => compl_compl I) (fun I _ => compl_compl I)
    fun I _ => ?_
  · intro I hI
    simp only [parts, mem_filter, mem_univ, true_and, compl_compl] at hI ⊢
    exact hI.symm
  · intro I hI
    simp only [parts, mem_filter, mem_univ, true_and, compl_compl] at hI ⊢
    exact hI.symm
  · rw [compl_compl, mul_comm]

theorem half_pow_part {I : Finset (Fin m)} (hI : I ∈ parts m) :
    (1 / 2 : ℝ) ^ (#I - 1) * (1 / 2) ^ (#Iᶜ - 1) = 4 * (1 / 2) ^ m := by
  simp only [parts, mem_filter, mem_univ, true_and] at hI
  have h1 := hI.1.card_pos
  have h2 := hI.2.card_pos
  have h3 : #I + #Iᶜ = m := by simp
  have h4 : m = (#I - 1) + (#Iᶜ - 1) + 2 := by omega
  conv_rhs => rw [h4, pow_add, pow_add]
  ring

theorem sum_half (hm : 0 < m) :
    ∑ I ∈ parts m, (1 / 2 : ℝ) ^ (#I - 1) * (1 / 2) ^ (#Iᶜ - 1) = 4 - 8 * (1 / 2) ^ m := by
  rw [sum_congr rfl fun I hI => half_pow_part hI, sum_const, card_parts hm, nsmul_eq_mul]
  have h1 : 2 ≤ 2 ^ m := le_self_pow₀ one_le_two hm.ne'
  push_cast [Nat.cast_sub h1]
  have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination 4 * h2

theorem splitSum_le (hm : 0 < m) (a0 : 0 ≤ a) (ha : a ≤ 1 / 2) (b0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    splitSum m a b ≤ 4 - 8 * (1 / 2) ^ m := by
  rw [← sum_half hm]
  exact sum_le_sum fun I _ => mul_le_mul (pow_le_pow_left₀ a0 ha _) (pow_le_pow_left₀ b0 hb _)
    (pow_nonneg b0 _) (by positivity)

theorem splitSum_le_left (hm : 0 < m) (a0 : 0 ≤ a) (ha : a ≤ 1 / 2) (b0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    splitSum m a b ≤ (1 - 2 * a) * (4 * m * (1 / 2) ^ m) + 2 * a * (4 - 8 * (1 / 2) ^ m) := by
  have h1 : ∀ j : ℕ, a ^ j ≤ (1 - 2 * a) * (if j = 0 then 1 else 0) + 2 * a * (1 / 2) ^ j := by
    intro j
    cases j with
    | zero => simp
    | succ j =>
      have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 ha j) a0
      simp only [Nat.succ_ne_zero, ite_false, mul_zero, zero_add]
      rw [pow_succ, pow_succ]
      linarith
  have h3 : ∀ I ∈ parts m, a ^ (#I - 1) * b ^ (#Iᶜ - 1) ≤
      (1 - 2 * a) * (if #I = 1 then 4 * (1 / 2) ^ m else 0) +
        2 * a * ((1 / 2) ^ (#I - 1) * (1 / 2) ^ (#Iᶜ - 1)) := by
    intro I hI
    have h4 : a ^ (#I - 1) * b ^ (#Iᶜ - 1) ≤ a ^ (#I - 1) * (1 / 2) ^ (#Iᶜ - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 hb _) (pow_nonneg a0 _)
    refine h4.trans ((mul_le_mul_of_nonneg_right (h1 _) (by positivity)).trans (le_of_eq ?_))
    have h5 := half_pow_part hI
    have h6 : 0 < #I := (mem_filter.mp hI).2.1.card_pos
    by_cases h7 : #I = 1
    · rw [← h5, h7]; simp; ring
    · rw [ite_eq_right h7, ite_eq_right (by omega : ¬(#I - 1 = 0))]; ring
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_half hm]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h8 : #{I ∈ parts m | #I = 1} ≤ m := by
    have h9 : #(powersetCard 1 (univ : Finset (Fin m))) = m := by simp
    refine (card_le_card fun I hI => ?_).trans h9.le
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hI).2⟩
  have h10 : (#{I ∈ parts m | #I = 1} : ℝ) ≤ m := by exact_mod_cast h8
  have := mul_le_mul_of_nonneg_right h10 (show (0 : ℝ) ≤ 4 * (1 / 2) ^ m by positivity)
  linarith

theorem splitSum_le_mean (hm : 0 < m) (a0 : 0 ≤ a) (ha : a ≤ 1 / 2) (b0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    splitSum m a b ≤
      (1 - a - b) * (4 * m * (1 / 2) ^ m) + (a + b) * (4 - 8 * (1 / 2) ^ m) := by
  have h1 := splitSum_le_left hm a0 ha b0 hb
  have h2 := splitSum_le_left hm b0 hb a0 ha
  rw [splitSum_comm] at h2
  linarith

end Powers

end PerfectRows
