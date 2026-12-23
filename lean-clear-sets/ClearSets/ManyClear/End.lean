module

public import ClearSets.ManyClear.Pairs
public import ClearSets.ManyClear.Raise
public import ClearSets.ManyClear.Remove
public import Mathlib.Combinatorics.SimpleGraph.Maps
import ClearSets.PairsRings.Rows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound

* `log_moment_chain`: many conflicts are removed one after the other. Every label has weight at most
  `1 / 10`, which `log_le` reaches by splitting the labels.
* `choose_le_moment`: the mean number of sets of `m` clear rows is at least `n.choose m / 2 ^ m` for
  all systems of `n ≥ 3000 * m` rows.
-/

@[expose] public section

namespace ClearSets

open Finset Function
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G H K : SimpleGraph (I × V)}

lemma excess_nonneg (h : System μ G) : 0 ≤ excess μ G := sum_nonneg fun i _ ↦ by
  rw [free_eq]
  exact sub_nonneg.mpr (half_le_prob h univ i)

/-- The mean number of clear rows. -/
lemma moment_one (h : System μ G) : moment μ G univ 1 = Fintype.card I / 2 + excess μ G := by
  have e : num G univ 1 = fun x ↦ (#(clear G univ x) : ℝ) :=
    funext fun x ↦ by rw [num, Nat.choose_one_right]
  rw [excess_eq h.law h.row_ne, moment, e]
  ring

/-- With fewer conflicts the loads are smaller. -/
lemma System.mono (h : System μ G) (hHG : H ≤ G) : System μ H :=
  ⟨h.nonneg, h.sum_one, fun p q hA ↦ h.row_ne p q (hHG hA), fun p ↦
    (sum_le_sum fun k _ ↦ sum_le_sum fun v _ ↦ by
      by_cases hA : H.Adj p (k, v)
      · rw [ite_eq_left hA, ite_eq_left (hHG hA)]
      · rw [ite_eq_right hA]
        split_ifs
        exacts [h.nonneg k v, le_rfl]).trans (h.sum_load p)⟩

section Size

variable {m : ℕ} (hm : 3000 * m ≤ Fintype.card I)
include hm

lemma moment_pos (h : System μ G) {j : ℕ} (hj : j ≤ m) :
    0 < moment μ G univ j := by
  induction j with
  | zero =>
    have e : num G univ 0 = fun _ ↦ 1 := funext fun x ↦ by simp [num]
    rw [moment, e, mean_const h.law]
    exact one_pos
  | succ j ih =>
    have h1 := growth_univ h j
    have h2 := excess_nonneg h
    have h3 : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
    have h4 : (j + 1 : ℝ) ≤ m := by exact_mod_cast hj
    have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact pos_of_mul_pos_right ((mul_pos (by linarith) (ih (by omega))).trans_le h1) (by linarith)

/-- **Many conflicts are removed.** -/
theorem log_moment_chain (hw : ∀ i v, μ i v ≤ 1 / 10) (h : System μ H) (hKH : K ≤ H) {j : ℕ}
    (hj : m = j + 2) :
    Real.log (moment μ K univ m) - Real.log (moment μ H univ m) ≤
      (1 + 7.11 * (m / Fintype.card I)) * m *
        (Real.log (Fintype.card I / 2 + excess μ K) -
          Real.log (Fintype.card I / 2 + excess μ H)) := by
  induction hn : #{x : (I × V) × (I × V) | H.Adj x.1 x.2 ∧ ¬ K.Adj x.1 x.2}
    using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  subst hn
  by_cases h1 : H ≤ K
  · obtain rfl := le_antisymm h1 hKH
    simp
  obtain ⟨p, q, hA, hA'⟩ : ∃ p q, H.Adj p q ∧ ¬ K.Adj p q := by
    by_contra h2
    push Not at h2
    exact h1 fun p q ↦ h2 p q
  let H' : SimpleGraph (I × V) := H.deleteEdges {s(p, q)}
  have adj (u v : I × V) : H'.Adj u v ↔ H.Adj u v ∧ s(u, v) ≠ s(p, q) :=
    SimpleGraph.deleteEdges_adj
  have h2 : OneMore H H' p q := by
    refine ⟨fun u v ↦ ?_, fun h3 ↦ ((adj p q).mp h3).2 rfl, h.row_ne p q hA⟩
    rw [adj, Ne, Sym2.eq_iff]
    constructor
    · intro h3
      by_cases h4 : (u = p ∧ v = q) ∨ (u = q ∧ v = p)
      exacts [.inr h4, .inl ⟨h3, h4⟩]
    · rintro (h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h3.1, hA, hA.symm]
  have hs : System μ H' := h.mono (H.deleteEdges_le _)
  have hK : K ≤ H' := fun u v h3 ↦ (adj u v).mpr ⟨hKH h3, fun h4 ↦ hA' (by
    rcases Sym2.eq_iff.mp h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h3, h3.symm])⟩
  have h3 := ih _ (card_lt_card ((ssubset_iff_of_subset fun x hx ↦ by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨((adj _ _).mp hx.1).1, hx.2⟩).mpr ⟨(p, q), by simpa using ⟨hA, hA'⟩, by
      simp [adj]⟩)) hs hK rfl
  have h4 := log_moment_sub_le h2 hm (by omega) hs h hw hj (moment_pos hm h le_rfl)
    (excess_nonneg h)
  linarith

end Size

/-- The growth of `excess` is at most the weight of the removed conflicts. -/
lemma excess_sub_le (h : System μ H) (hKH : K ≤ H) :
    excess μ K - excess μ H ≤ weight μ (H \ K) := by
  have hK := h.mono hKH
  have b {G : SimpleGraph (I × V)} (p : I × V) (k : I) :
      0 ≤ 1 - load μ G p k ∧ 1 - load μ G p k ≤ 1 := by
    rw [load_eq]
    exact ⟨sub_nonneg.mpr (part_le_one h.law _ k), sub_le_self _ (part_nonneg h.law _ k)⟩
  have h1 (p : I × V) (k : I) : load μ H p k - load μ K p k = load μ (H \ K) p k := by
    rw [load, load, load, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases h2 : K.Adj p (k, v)
    · simp [h2, hKH h2, SimpleGraph.sdiff_adj]
    · simp [h2, SimpleGraph.sdiff_adj]
  rw [excess, excess, ← sum_sub_distrib, weight, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sub_sub_sub_cancel_right, free, free, ← sum_sub_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  rw [← mul_sub, Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_left (prod_sub_prod_le (b (i, u)) (b (i, u)))
    (h.nonneg i u)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h2 : 0 ≤ load μ (H \ K) (i, u) k := by
    rw [load_eq]
    exact part_nonneg h.law _ k
  rw [sub_sub_sub_cancel_left, h1, max_eq_left h2, load, mul_sum]
  exact sum_congr rfl fun v _ ↦ by rw [mul_ite, mul_zero]

/-! ### Split labels -/

section Split

variable {B : Type*} [Fintype B] {ν : I → V × B → ℝ} (h : ∀ i v, ∑ b, ν i (v, b) = μ i v)
include h

lemma mean_split (F : (I → V) → ℝ) : (mean ν fun x ↦ F fun i ↦ (x i).1) = mean μ F := by
  rw [mean, ← (Equiv.arrowProdEquivProdArrow I (fun _ ↦ V) fun _ ↦ B).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  have e : ∏ i, μ i (x i) = ∑ b : I → B, ∏ i, ν i (x i, b i) := by
    have := prod_univ_sum (fun _ : I ↦ (univ : Finset B)) fun i b ↦ ν i (x i, b)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    exact prod_congr rfl fun i _ ↦ by rw [h]
  rw [e, sum_mul]
  rfl

lemma system_split (hS : System μ G) (h0 : ∀ i x, 0 ≤ ν i x) :
    System ν (G.comap fun p : I × (V × B) ↦ (p.1, p.2.1)) := by
  refine ⟨h0, fun i ↦ ?_, fun p q hA ↦ hS.row_ne _ _ hA, fun p ↦ ?_⟩
  · simp only [Fintype.sum_prod_type, h, hS.sum_one]
  · refine (sum_congr rfl fun k _ ↦ ?_).trans_le (hS.sum_load (p.1, p.2.1))
    rw [load, load, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [SimpleGraph.comap_adj]
    split_ifs
    exacts [h k v, sum_const_zero]

lemma moment_split (j : ℕ) :
    moment ν (G.comap fun p : I × (V × B) ↦ (p.1, p.2.1)) univ j = moment μ G univ j := by
  rw [moment, moment, ← mean_split h]
  refine congrArg _ (funext fun x ↦ ?_)
  exact congrArg (fun s ↦ ((#s).choose j : ℝ)) (filter_congr fun i _ ↦ Iff.rfl)

lemma excess_split (hS : System μ G) (h0 : ∀ i x, 0 ≤ ν i x) :
    excess ν (G.comap fun p : I × (V × B) ↦ (p.1, p.2.1)) = excess μ G := by
  have e := moment_split (G := G) h 1
  rwa [moment_one (system_split h hS h0), moment_one hS, add_right_inj] at e

end Split

/-- **The bound**, with the difference of the logarithms. -/
theorem log_le (h : System μ G) {m j : ℕ} (hm : 3000 * m ≤ Fintype.card I) (hj : m = j + 2) :
    m * (excess μ G / (Fintype.card I / 2 + excess μ G)) *
        (1 - 2917.2 * (m / Fintype.card I)) ≤
      Real.log (moment μ G univ m) - Real.log ((Fintype.card I).choose m / 2 ^ m) := by
  obtain ⟨ν, K, pair, link, h0, h1', h2, h3, h4, _, h5, h6, h7⟩ :=
    PairsRings.exists_pairs_and_rings h
  have h1 (i : I) (v : V) : ∑ b, ν i (v, b) = μ i v := by rw [Fintype.sum_bool, h1']
  set G' := G.comap fun p : I × (V × Bool) ↦ (p.1, p.2.1) with hG'
  have hs : System ν G' := system_split h1 h h0
  have hK : K ≤ G' := fun p q hA ↦ h2 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 hA
  have hKs := hs.mono hK
  have hM : Matched ν K pair link := ⟨fun x y hxy ↦ (h4 x y hxy).2.2, h5, h6⟩
  have m0 : 0 < m := by omega
  -- All labels are split into ten equal parts, so that no conflict has much weight.
  let ω (i : I) (p : (V × Bool) × Fin 10) : ℝ := ν i p.1 / 10
  have w1 (i : I) (v : V × Bool) : ∑ b : Fin 10, ω i (v, b) = ν i v := by
    simp only [ω, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have w0 (i : I) (p : (V × Bool) × Fin 10) : 0 ≤ ω i p := div_nonneg (h0 _ _) (by norm_num)
  have w2 (i : I) (p : (V × Bool) × Fin 10) : ω i p ≤ 1 / 10 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [← hs.sum_one i]
    exact single_le_sum (fun v _ ↦ h0 i v) (mem_univ p.1)
  have w3 : K.comap (fun p : I × ((V × Bool) × Fin 10) ↦ (p.1, p.2.1)) ≤
      G'.comap fun p : I × ((V × Bool) × Fin 10) ↦ (p.1, p.2.1) := fun p q hA ↦ hK hA
  have l1 := log_moment_chain hm w2 (system_split w1 hs w0) w3 hj
  rw [excess_split w1 hs w0, excess_split w1 hKs w0, moment_split w1, moment_split w1] at l1
  have w := (excess_sub_le hs hK).trans h7
  rw [excess_split h1 h h0] at l1 w
  rw [moment_split h1] at l1
  have f0 (i : I) : 1 / 2 ≤ free ν K i := by
    rw [free_eq]
    exact half_le_prob hKs univ i
  have f1 (i : I) : free ν K i ≤ 1 := by
    rw [free_eq]
    exact prob_le_one hKs univ i
  have l2 := ClearRows.Links.log_coeff_ge f0 f1 m0 (by omega)
  have l3 := Real.log_le_log (ClearRows.Links.coeff_pos (s := univ) (c := free ν K) (k := m)
    (fun i _ ↦ by linarith [f0 i]) (by rw [card_univ]; omega)) (coeff_le_moment hKs hM m)
  have e1 : ∑ i, free ν K i = Fintype.card I / 2 + excess ν K := by
    rw [excess, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [e1, ClearRows.Links.coeff_a_pow] at l2
  have X0 := excess_nonneg h
  have hmn : (3000 * m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  set n : ℝ := (Fintype.card I : ℝ)
  set e : ℝ := m / n with he
  set X := excess μ G
  set Y := excess ν K
  have n0 : 0 < n := by linarith
  have D0 : 0 < n / 2 + X := by linarith
  have e0 : 0 ≤ e := by positivity
  have Y0 : 0 ≤ Y := excess_nonneg hKs
  have k1 : X / (n / 2 + X) ≤ Real.log (n / 2 + X) - Real.log (n / 2) := by
    have h8 := Real.log_le_sub_one_of_pos (div_pos (half_pos n0) D0)
    rw [Real.log_div (half_pos n0).ne' D0.ne'] at h8
    have h9 : X / (n / 2 + X) = 1 - n / 2 / (n / 2 + X) := by
      field_simp
      ring
    linarith
  have k2 : Real.log (n / 2 + Y) - Real.log (n / 2 + X) ≤ 320 * (X / (n / 2 + X)) := by
    rw [← Real.log_div (by linarith) D0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) D0)).trans ?_
    rw [div_sub_one D0.ne', mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) D0.le
  have e1 : e ≤ 1 / 3000 := by
    rw [he, div_le_div_iff₀ n0 (by norm_num)]
    linarith
  have k3 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 - 2 * e)
  have k4 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 9.11 * e)
  have k5 := mul_le_mul_of_nonneg_left (add_le_add k3 (neg_le_neg k4)) (by linarith : (0 : ℝ) ≤ m)
  linarith

/-- **The mean number of sets of `m` clear rows.** -/
theorem choose_le_moment (h : System μ G) {m : ℕ} (hm : 3000 * m ≤ Fintype.card I) :
    ((Fintype.card I).choose m : ℝ) / 2 ^ m ≤ moment μ G univ m := by
  have X0 := excess_nonneg h
  match m with
  | 0 =>
    have e : num G univ 0 = fun _ ↦ 1 := funext fun x ↦ by simp [num]
    rw [moment, e, mean_const h.law]
    simp
  | 1 =>
    rw [moment_one h, Nat.choose_one_right, pow_one]
    linarith
  | j + 2 =>
    have h1 := log_le h hm rfl
    have m1 : (1 : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
    have hmn : (3000 * (j + 2 : ℕ) : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
    have h2 : 0 ≤ 1 - 2917.2 * (((j + 2 : ℕ) : ℝ) / Fintype.card I) := by
      rw [mul_div_assoc', sub_nonneg, div_le_one (by linarith)]
      linarith
    have h3 : (0 : ℝ) < ((Fintype.card I).choose (j + 2) : ℝ) / 2 ^ (j + 2) :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    refine (Real.log_le_log_iff h3 (moment_pos hm h le_rfl)).mp (sub_nonneg.mp ?_)
    exact (mul_nonneg (mul_nonneg (by linarith) (div_nonneg X0 (by linarith))) h2).trans h1

end ClearSets
