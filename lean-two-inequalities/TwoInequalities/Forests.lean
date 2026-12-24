module

public import FreeLabel.Split
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TwoInequalities.SmallSets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Forests of rows

`H` is an acyclic graph on the rows that contains all pairs of rows with a conflict. Every set of at
least two rows has two leaves, the ends of a longest path. A leaf can be filled in last.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel Function
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

/-! ### Leaves -/

section Leaves

variable {R : Type*} {H : SimpleGraph R} {A : Finset R}

/-- The row `l` has at most one neighbour in `A`. -/
def IsLeaf (H : SimpleGraph R) (A : Finset R) (l : R) : Prop :=
  ∀ c ∈ A, ∀ d ∈ A, H.Adj l c → H.Adj l d → c = d

theorem reachable_path {k : ℕ} {r : ℕ → R} (h : ∀ i < k, H.Adj (r i) (r (i + 1))) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ k) : H.Reachable (r i) (r j) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by lia)).trans (h j (by lia)).reachable

/-- The last row of a path in a forest has no edge to a row before the last but one. -/
theorem not_adj_of_path (hH : H.IsAcyclic) {k : ℕ} {r : ℕ → R} (inj : ∀ i ≤ k, ∀ j ≤ k,
    r i = r j → i = j) (h : ∀ i < k, H.Adj (r i) (r (i + 1))) {i : ℕ} (hi : i + 1 < k) :
    ¬ H.Adj (r i) (r k) := by
  intro hadj
  have h1 := SimpleGraph.isAcyclic_iff_forall_isBridge.mp hH (H.mem_edgeSet.mpr hadj)
  rw [SimpleGraph.isBridge_iff] at h1
  refine h1 ?_
  have h2 : ∀ j < k - i, (H \ SimpleGraph.fromEdgeSet {s(r i, r k)}).Adj (r (i + j))
      (r (i + j + 1)) := by
    intro j hj
    refine ⟨h _ (by lia), fun h3 ↦ ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp ((SimpleGraph.fromEdgeSet_adj _).mp h3).1) with
      ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have h6 := inj _ (by lia) _ (by lia) h4
      have h7 := inj _ (by lia) _ (by lia) h5
      lia
    · have := inj _ (by lia) _ (by lia) h4
      lia
  have h3 := reachable_path (r := fun j ↦ r (i + j)) h2 (Nat.zero_le (k - i)) le_rfl
  simp only [show i + (k - i) = k by lia, add_zero] at h3
  exact h3

/-- The edges of `H` as an array. -/
noncomputable def edges (H : SimpleGraph R) (b c : R) : ℝ := if H.Adj b c then 1 else 0

theorem edges_ne_zero {b c : R} : edges H b c ≠ 0 ↔ H.Adj b c := by
  simp [edges]

theorem edges_symm (b c : R) : edges H b c = edges H c b := by
  simp only [edges, H.adj_comm]

/-- The last row of a longest path is a leaf. -/
theorem IsPath.isLeaf (hH : H.IsAcyclic) {k : ℕ} {r : ℕ → R} (h : IsPath (edges H) A k r)
    (hmax : ∀ r', ¬ IsPath (edges H) A (k + 1) r') : IsLeaf H A (r k) := by
  have key : ∀ c ∈ A, H.Adj (r k) c → c = r (k - 1) := by
    intro c hc hadj
    have h1 : ∃ i ≤ k, r i = c := by
      by_contra! hne
      exact hmax _ (h.extend hc hne (edges_ne_zero.mpr hadj))
    obtain ⟨i, hi, rfl⟩ := h1
    have h2 : i ≠ k := by
      rintro rfl
      exact hadj.ne rfl
    by_contra h3
    refine not_adj_of_path hH h.inj (fun j hj ↦ edges_ne_zero.mp (h.link j hj)) (i := i) ?_ hadj.symm
    have : i ≠ k - 1 := by
      rintro rfl
      exact h3 rfl
    lia
  exact fun c hc d hd hc' hd' ↦ (key c hc hc').trans (key d hd hd').symm

/-- Two rows of a forest: there is a leaf different from any given row. -/
theorem exists_leaf (hH : H.IsAcyclic) {r s : R} (hs : s ∈ A) (hsr : s ≠ r) :
    ∃ l ∈ A, l ≠ r ∧ IsLeaf H A l := by
  obtain ⟨k, q, hq, hmax⟩ := exists_longest_path (e := edges H) ⟨s, hs⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- There are no edges in `A`.
    have h0 : IsPath (edges H) A 0 fun _ ↦ s := ⟨fun _ _ ↦ hs, by lia, by lia⟩
    exact ⟨s, hs, hsr, h0.isLeaf hH hmax⟩
  by_cases h1 : q k = r
  · refine ⟨q 0, hq.mem 0 (Nat.zero_le k), fun h2 ↦ ?_, ?_⟩
    · have := hq.inj _ le_rfl _ (Nat.zero_le k) (h1.trans h2.symm)
      lia
    · simpa using (hq.reverse edges_symm).isLeaf hH hmax
  · exact ⟨q k, hq.mem k le_rfl, h1, hq.isLeaf hH hmax⟩

end Leaves

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R} {H : SimpleGraph R}

/-- `H` contains all pairs of rows with a conflict. -/
def Links (G : SimpleGraph (Σ r, L r)) (H : SimpleGraph R) : Prop :=
  ∀ u v, G.Adj u v → u.1 ≠ v.1 → H.Adj u.1 v.1

/-! ### Fill in a leaf last -/

/-- The labels of a leaf without a conflict with a given choice have mass at least `1`. -/
theorem one_le_free (hG : Links G H) (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {l : R} (hl : IsLeaf H A l)
    {x : ∀ r, Option (L r)} (hx : ∀ r ∉ A.erase l, x r = none) :
    1 ≤ ∑ a, m ⟨l, a⟩ * if Free G x ⟨l, a⟩ then 1 else 0 := by
  by_cases hall : ∀ a, Free G x ⟨l, a⟩
  · simp only [hall, ite_true, mul_one, rows]
    norm_num
  push Not at hall
  obtain ⟨a, ha⟩ := hall
  unfold Free at ha
  push Not at ha
  obtain ⟨s, hs, b, hb, hadj⟩ := ha
  have mem : ∀ t c, x t = some c → t ∈ A := fun t c h ↦ by
    by_contra ht
    rw [hx t fun h' ↦ ht (mem_of_mem_erase h')] at h
    simp at h
  -- All conflicts of the row `l` with the choice are with the label `b` of the row `s`.
  have h1 : ∑ a, m ⟨l, a⟩ * (1 - if Free G x ⟨l, a⟩ then 1 else 0) ≤ 1 := by
    refine le_trans ?_ (load ⟨s, b⟩)
    rw [Fintype.sum_sigma]
    refine le_trans (sum_le_sum fun a' _ ↦ ?_) (single_le_sum
      (f := fun r ↦ ∑ c : L r, conflict G ⟨s, b⟩ ⟨r, c⟩ * m ⟨r, c⟩) (fun r _ ↦ sum_nonneg fun c _ ↦
        mul_nonneg (conflict_nonneg _ _) (hm _)) (mem_univ l))
    by_cases hf : Free G x ⟨l, a'⟩
    · rw [ite_eq_left hf, sub_self, mul_zero]
      exact mul_nonneg (conflict_nonneg _ _) (hm _)
    · rw [ite_eq_right hf, sub_zero, mul_one]
      unfold Free at hf
      push Not at hf
      obtain ⟨t, ht, c, hc, hadj'⟩ := hf
      obtain rfl : t = s := hl t (mem t c hc) s (mem s b hb) (hG _ _ hadj' ht.symm)
        (hG _ _ hadj hs.symm)
      obtain rfl : c = b := Option.some_injective _ (Eq.trans (Eq.symm hc) hb)
      rw [conflict, ite_eq_left ⟨hs.symm, hadj'.symm⟩, one_mul]
  simp only [mul_sub, mul_one, sum_sub_distrib, rows] at h1
  linarith

theorem total_mono_of_support (hm : ∀ v, 0 ≤ m v) {f g : (∀ r, Option (L r)) → ℝ}
    (h : ∀ x, (∀ r ∉ A, x r = none) → f x ≤ g x) : total G m 0 A f ≤ total G m 0 A g := by
  have e : ∀ f : (∀ r, Option (L r)) → ℝ, total G m 0 A f =
      total G m 0 A fun x ↦ if ∀ r ∉ A, x r = none then f x else 0 := fun f ↦
    total_congr fun x hx ↦ (ite_eq_left hx).symm
  rw [e f, e g]
  refine total_mono hm (fun _ ↦ le_rfl) fun x ↦ ?_
  split_ifs with hx
  exacts [h x hx, le_rfl]

/-- A leaf can be filled in last. -/
theorem total_erase_le (hG : Links G H) (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {l : R} (hlA : l ∈ A) (hl : IsLeaf H A l)
    {f : (∀ r, Option (L r)) → ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : ∀ x o, f (update x l o) = f x) :
    total G m 0 (A.erase l) f ≤ total G m 0 A f := by
  rw [total_eq hlA, Pi.zero_apply, zero_mul, zero_add]
  simp only [hf]
  rw [← total_sum]
  refine total_mono_of_support hm fun x hx ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (one_le_free hG hm rows load hl hx) (h0 x)
  rw [mul_one, mul_sum] at h1
  refine h1.trans_eq (sum_congr rfl fun a _ ↦ ?_)
  split_ifs <;> ring

theorem count_erase_le (hG : Links G H) (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {l : R} (hlA : l ∈ A) (hl : IsLeaf H A l) :
    count G m 0 (A.erase l) ≤ count G m 0 A :=
  total_erase_le hG hm rows load hlA hl (fun _ ↦ zero_le_one) fun _ _ ↦ rfl

/-- **Choices that avoid a set of labels** of mass at most `1` in one row. -/
theorem le_total_avoid (hH : H.IsAcyclic) (hG : Links G H) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) {r : R}
    (hr : r ∈ A) (K : Finset (L r)) : 2 - ∑ a ∈ K, m ⟨r, a⟩ ≤
      total G m 0 A fun x ↦ if ∃ a ∈ K, x r = some a then 0 else 1 := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    by_cases hs : ∃ s ∈ A, s ≠ r
    · obtain ⟨s, hs, hsr⟩ := hs
      obtain ⟨l, hlA, hlr, hl⟩ := exists_leaf hH hs hsr
      refine (ih _ (card_erase_lt_of_mem hlA) (mem_erase.mpr ⟨hlr.symm, hr⟩) rfl).trans
        (total_erase_le hG hm rows load hlA hl (fun x ↦ ?_) fun x o ↦ ?_)
      · split_ifs <;> norm_num
      · rw [update_of_ne hlr.symm]
    · push Not at hs
      obtain rfl : A = {r} := eq_singleton_iff_unique_mem.mpr ⟨hr, hs⟩
      rw [total_eq hr, erase_singleton, Pi.zero_apply, zero_mul, zero_add]
      have h1 : ∀ a, Free G (fun _ ↦ none) (⟨r, a⟩ : Σ r, L r) := fun a s _ b hb ↦ by simp at hb
      simp only [total_empty, h1, ite_true, update_self, Option.some.injEq,
        mul_ite, mul_zero, mul_one]
      rw [← rows r, ← sum_sdiff (subset_univ K), add_sub_cancel_right, sum_ite, sum_const_zero,
        zero_add]
      refine le_of_eq (sum_congr ?_ fun _ _ ↦ rfl)
      ext a
      simp

/-! ### The first inequality -/

theorem one_le_count (hH : H.IsAcyclic) (hG : Links G H) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    1 ≤ count G m 0 A := by
  obtain rfl | ⟨r, hr⟩ := A.eq_empty_or_nonempty
  · rw [count_empty]
  · have h := le_total_avoid hH hG hm rows load hr ∅
    simp only [sum_empty, sub_zero, notMem_empty, false_and, exists_false, ite_false] at h
    exact one_le_two.trans h

/-- **Forests**: the first inequality. -/
theorem first_of_forest [Nonempty R] (hH : H.IsAcyclic) (hG : Links G H) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : First G m := by
  have hpos : ∀ A : Finset R, 0 < count G m 0 A := fun A ↦
    one_pos.trans_le (one_le_count hH hG hm rows load)
  have h0 : ∀ r, 0 ≤ count G m 0 univ / count G m 0 (univ.erase r) := fun r ↦
    div_nonneg (hpos _).le (hpos _).le
  have hleaf : ∀ l, IsLeaf H univ l → 1 ≤ count G m 0 univ / count G m 0 (univ.erase l) :=
    fun l hl ↦ (one_le_div (hpos _)).mpr (count_erase_le hG hm rows load (mem_univ l) hl)
  let r : R := Classical.arbitrary R
  by_cases hs : ∃ s, s ≠ r
  · obtain ⟨s, hs⟩ := hs
    obtain ⟨l, -, -, hl⟩ := exists_leaf (A := univ) hH (mem_univ s) hs
    obtain ⟨l', -, hne, hl'⟩ : ∃ l' ∈ univ, l' ≠ l ∧ IsLeaf H univ l' := by
      by_cases h : s = l
      · exact exists_leaf hH (mem_univ r) (h ▸ hs.symm)
      · exact exists_leaf hH (mem_univ s) h
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {l', l}) fun r _ _ ↦ h0 r)
    rw [sum_pair hne]
    linarith [hleaf l hl, hleaf l' hl']
  · push Not at hs
    have hu : (univ : Finset R) = {r} := eq_singleton_iff_unique_mem.mpr ⟨mem_univ r, fun s _ ↦ hs s⟩
    have h1 : count G m 0 ({r} : Finset R) = 2 := by
      rw [count_eq_of_card_le rows (by simp), matchingSum_singleton]
    rw [First, hu, sum_singleton, erase_singleton, count_empty, h1]
    norm_num

/-! ### Small parts -/

/-- **Small parts**: if the labels of a row with a partner in one other row have mass at most `1`,
the count of `k` rows is at least `k + 1`. -/
theorem card_add_one_le_count (hH : H.IsAcyclic) (hG : Links G H) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (small : ∀ b c, part G m b c ≤ 1) (A : Finset R) : (#A : ℝ) + 1 ≤ count G m 0 A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain rfl | ⟨r, hr⟩ := A.eq_empty_or_nonempty
    · simp [count_empty]
    by_cases hs : ∃ s ∈ A, s ≠ r
    swap
    · push Not at hs
      rw [eq_singleton_iff_unique_mem.mpr ⟨hr, hs⟩, count_eq_of_card_le rows (by simp),
        matchingSum_singleton]
      norm_num
    obtain ⟨s, hs, hsr⟩ := hs
    obtain ⟨l, hlA, -, hl⟩ := exists_leaf hH hs hsr
    have hcard : (#(A.erase l) : ℝ) + 1 = #A := by exact_mod_cast card_erase_add_one hlA
    have hk := ih _ (card_erase_lt_of_mem hlA) (A.erase l) rfl
    have h1A : (1 : ℝ) ≤ #A := by exact_mod_cast card_pos.mpr ⟨l, hlA⟩
    rw [hcard] at hk
    by_cases hp : ∃ p ∈ A, H.Adj l p
    swap
    · -- The row `l` has no conflicts with the rows of `A`.
      push Not at hp
      rw [count_eq_sub rows hlA, sum_eq_zero fun a _ ↦ ?_, sub_zero, Pi.zero_apply, zero_add]
      · linarith
      · rw [blocked_eq_zero fun u hu hadj huA ↦
          hp u.1 (mem_of_mem_erase huA) (hG _ _ hadj hu.symm), mul_zero]
    obtain ⟨p, hpA, hlp⟩ := hp
    have hpl : p ∈ A.erase l := mem_erase.mpr ⟨hlp.ne', hpA⟩
    -- A label with a partner in `p` fits the choices that avoid its partners.
    have h1 : ∀ a, m ⟨l, a⟩ * (if ∃ a', p ≠ l ∧ G.Adj ⟨l, a⟩ ⟨p, a'⟩ then 1 else (#A : ℝ)) ≤
        m ⟨l, a⟩ * (count G m 0 (A.erase l) - blocked G m 0 (A.erase l) ⟨l, a⟩) := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (hm _)
      split_ifs with ha
      · have h2 := le_total_avoid hH hG hm rows load hpl
          ({a' | G.Adj ⟨l, a⟩ ⟨p, a'⟩} : Finset (L p))
        have h3 : ∑ a' ∈ ({a' | G.Adj ⟨l, a⟩ ⟨p, a'⟩} : Finset (L p)), m ⟨p, a'⟩ ≤ 1 := by
          refine le_trans ?_ (load ⟨l, a⟩)
          rw [Fintype.sum_sigma, sum_filter]
          refine le_trans (le_of_eq (sum_congr rfl fun a' _ ↦ ?_)) (single_le_sum
            (f := fun r ↦ ∑ c : L r, conflict G ⟨l, a⟩ ⟨r, c⟩ * m ⟨r, c⟩) (fun r _ ↦ sum_nonneg
              fun c _ ↦ mul_nonneg (conflict_nonneg _ _) (hm _)) (mem_univ p))
          simp [conflict, hlp.ne']
        rw [← total_free]
        refine (by linarith : (1 : ℝ) ≤ _).trans (h2.trans (total_mono_of_support hm fun x hx ↦ ?_))
        by_cases hf : Free G x ⟨l, a⟩
        · rw [ite_eq_left hf]
          split_ifs <;> norm_num
        · rw [ite_eq_right hf, ite_eq_left]
          unfold Free at hf
          push Not at hf
          obtain ⟨t, ht, c, hc, hadj⟩ := hf
          have htA : t ∈ A := by
            by_contra h
            rw [hx t fun h' ↦ h (mem_of_mem_erase h')] at hc
            simp at hc
          obtain rfl : t = p := hl t htA p hpA (hG _ _ hadj ht.symm) hlp
          exact ⟨c, by simpa using hadj, hc⟩
      · rw [blocked_eq_zero, sub_zero]
        · exact hk
        · intro u hu hadj huA
          obtain ⟨t, c⟩ := u
          obtain rfl : t = p := hl t (mem_of_mem_erase huA) p hpA (hG _ _ hadj hu.symm) hlp
          exact ha ⟨c, hu, hadj⟩
    have h2 := sum_le_sum fun a (_ : a ∈ univ) ↦ h1 a
    have h3 := small l p
    have h4 : ∑ a, m ⟨l, a⟩ * (if ∃ a', p ≠ l ∧ G.Adj ⟨l, a⟩ ⟨p, a'⟩ then 1 else (#A : ℝ)) =
        2 * #A - part G m l p * (#A - 1) := by
      rw [part, ← rows l, sum_mul, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    rw [h4] at h2
    rw [count_eq_sub rows hlA, Pi.zero_apply, zero_add, ← rows l, sum_mul, ← sum_sub_distrib]
    simp only [mul_sub] at h2
    nlinarith

/-- **Forests with small parts**: the second inequality. -/
theorem second_of_small_parts (hH : H.IsAcyclic) (hG : Links G H) (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1)
    (small : ∀ b c, part G m b c ≤ 1) : Second G m := by
  have h : ∀ r, (Fintype.card R : ℝ) ≤ count G m 0 (univ.erase r) := fun r ↦ by
    refine le_trans (le_of_eq ?_) (card_add_one_le_count hH hG hm rows load small _)
    exact_mod_cast (card_erase_add_one (mem_univ r)).symm
  refine ⟨fun r ↦ one_pos.trans_le (one_le_count hH hG hm rows load), ?_⟩
  cases isEmpty_or_nonempty R
  · simp
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  refine (sum_le_sum fun r _ ↦ one_div_le_one_div_of_le hR (h r)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hR.ne']

/-! ### Five rows -/

omit [Fintype R] in
theorem not_adj_of_two (hH : H.IsAcyclic) {a b c : R} (hab : a ≠ b) (h1 : H.Adj c a)
    (h2 : H.Adj c b) : ¬ H.Adj a b := by
  intro h
  have h3 := not_adj_of_path hH (k := 2) (r := fun i ↦ if i = 0 then a else if i = 1 then c else b)
    (by
      intro i hi j hj
      interval_cases i <;> interval_cases j <;>
        simp [hab, hab.symm, h1.ne, h1.ne', h2.ne, h2.ne'])
    (by
      intro i hi
      interval_cases i <;> simp [h1.symm, h2]) (i := 0) (by lia)
  exact h3 (by simpa using h)

omit [Fintype R] in
theorem not_adj_of_three (hH : H.IsAcyclic) {a b c d : R} (hab : a ≠ b) (hdc : d ≠ c)
    (h1 : H.Adj c a) (h2 : H.Adj c b) (h3 : H.Adj d a) : ¬ H.Adj d b := by
  intro h
  have h4 := not_adj_of_path hH (k := 3)
    (r := fun i ↦ if i = 0 then d else if i = 1 then a else if i = 2 then c else b)
    (by
      intro i hi j hj
      interval_cases i <;> interval_cases j <;>
        simp [hab, hab.symm, hdc, hdc.symm, h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne', h.ne, h.ne'])
    (by
      intro i hi
      interval_cases i <;> simp [h1.symm, h2, h3]) (i := 0) (by lia)
  exact h4 (by simpa using h)

/-- The numbers for a row `c` with links to `a`, `b`, `d`, and a fifth row `s` with a link only to
`a` or only to `c`. -/
theorem five_rows {e : R → R → ℝ} (symm : ∀ b c, e b c = e c b) (nonneg : ∀ b c, 0 ≤ e b c)
    (mass : ∀ b, ∑ c, e b c ≤ 2) {a b c d s : R} (hu : (univ : Finset R) = {c, a, b, d, s})
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hcs : c ≠ s) (hab : a ≠ b) (had : a ≠ d)
    (has : a ≠ s) (hbd : b ≠ d) (hbs : b ≠ s) (hds : d ≠ s) (h1 : e a b = 0) (h2 : e a d = 0)
    (h3 : e b d = 0) (h4 : e b s = 0) (h5 : e d s = 0) (h6 : e a s = 0 ∨ e c s = 0) :
    (∀ r, 0 < μ e (univ.erase r)) ∧ ∑ r, 1 / μ e (univ.erase r) ≤ 1 := by
  have hsum : ∀ f : R → ℝ, ∑ r, f r = f c + (f a + (f b + (f d + f s))) := fun f ↦ by
    rw [hu, sum_insert (by simp [*]), sum_insert (by simp [*]), sum_insert (by simp [*]),
      sum_pair hds]
  have mc := mass c
  have ma := mass a
  rw [hsum] at mc ma
  rw [symm a c] at ma
  have e1 : (univ : Finset R).erase c = {a, b, d, s} := by grind
  have e2 : (univ : Finset R).erase a = {c, b, d, s} := by grind
  have e3 : (univ : Finset R).erase b = {c, a, d, s} := by grind
  have e4 : (univ : Finset R).erase d = {c, a, b, s} := by grind
  have e5 : (univ : Finset R).erase s = {c, a, b, d} := by grind
  have m1 := matchingSum_quad symm hab had has hbd hbs hds
  have m2 := matchingSum_quad symm hcb hcd hcs hbd hbs hds
  have m3 := matchingSum_quad symm hca hcd hcs had has hds
  have m4 := matchingSum_quad symm hca hcb hcs hab has hbs
  have m5 := matchingSum_quad symm hca hcb hcd hab had hbd
  rw [← e1] at m1
  rw [← e2] at m2
  rw [← e3] at m3
  rw [← e4] at m4
  rw [← e5] at m5
  simp only [h1, h2, h3, h4, h5, mul_zero, add_zero, zero_add] at m1 m2 m3 m4 m5 ma
  have nca := nonneg c a
  have ncb := nonneg c b
  have ncd := nonneg c d
  have ncs := nonneg c s
  have nas := nonneg a s
  have ncc := nonneg c c
  have naa := nonneg a a
  have b1 : 8 ≤ μ e (univ.erase c) := by linarith
  have b2 : 8 ≤ μ e (univ.erase a) := by linarith
  have b5 : 8 ≤ μ e (univ.erase s) := by linarith
  have path : ∀ x, 0 ≤ x → x + e c a ≤ 2 → e a s + e c a ≤ 2 →
      4 ≤ 16 - 4 * (e c a + x + e a s) + x * e a s := by
    intro x hx hx1 hx2
    rcases le_total x (e a s) with h | h
    · nlinarith [sq_nonneg (e a s - 2), mul_nonneg nas (sub_nonneg.mpr h)]
    · nlinarith [sq_nonneg (x - 2), mul_nonneg hx (sub_nonneg.mpr h)]
  have b34 : 1 / μ e (univ.erase b) + 1 / μ e (univ.erase d) ≤ 1 / 4 + 1 / 4 ∧
      4 ≤ μ e (univ.erase b) ∧ 4 ≤ μ e (univ.erase d) := by
    have h7 : 4 ≤ μ e (univ.erase b) ∧ 4 ≤ μ e (univ.erase d) := by
      rcases h6 with h6 | h6 <;> rw [h6] at m3 m4
      · constructor <;> linarith
      · have p1 := path (e c d) ncd (by linarith) (by linarith)
        have p2 := path (e c b) ncb (by linarith) (by linarith)
        constructor <;> linarith
    exact ⟨add_le_add (one_div_le_one_div_of_le (by norm_num) h7.1)
      (one_div_le_one_div_of_le (by norm_num) h7.2), h7⟩
  refine ⟨fun r ↦ ?_, ?_⟩
  · have hr : r ∈ ({c, a, b, d, s} : Finset R) := hu ▸ mem_univ r
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith, by linarith, by linarith, by linarith, by linarith]
  · rw [hsum]
    have h8 : ∀ x : ℝ, 8 ≤ x → 1 / x ≤ 1 / 8 := fun x hx ↦
      one_div_le_one_div_of_le (by norm_num) hx
    linarith [h8 _ b1, h8 _ b2, h8 _ b5, b34.1]

/-- **Forests with at most five rows**: the second inequality. -/
theorem second_of_forest_of_card_le_five (hR : Fintype.card R ≤ 5) (hH : H.IsAcyclic)
    (hG : Links G H) (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) : Second G m := by
  by_cases two : ∀ b, #{c | link G m b c ≠ 0} ≤ 2
  · exact second_of_two_rows hm rows load two
  by_cases h4 : Fintype.card R ≤ 4
  · rcases h4.lt_or_eq with h | h
    · exact second_of_card_le_three (by lia) hm rows load
    · exact second_of_card_eq_four h hm rows load
  have adj : ∀ b c, link G m b c ≠ 0 → H.Adj b c := by
    intro b c h
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨h1, h2⟩ := adj_of_conflict_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul ha'))
    exact hG _ _ h2 h1.symm
  have zero : ∀ b c, ¬ H.Adj b c → link G m b c = 0 := fun b c h ↦ not_not.mp (mt (adj b c) h)
  push Not at two
  obtain ⟨c, hc⟩ := two
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.mp hc
  have ha := adj c a (mem_filter.mp ha).2
  have hb := adj c b (mem_filter.mp hb).2
  have hd := adj c d (mem_filter.mp hd).2
  have h1 : #({c, a, b, d} : Finset R) = 4 := by
    rw [card_insert_of_notMem (by simp [ha.ne, hb.ne, hd.ne]),
      card_insert_of_notMem (by simp [hab, had]), card_pair hbd]
  obtain ⟨s, hs⟩ := card_eq_one.mp (show #({c, a, b, d} : Finset R)ᶜ = 1 by
    rw [card_compl, h1]
    lia)
  have hu : ∀ r, r = c ∨ r = a ∨ r = b ∨ r = d ∨ r = s := by
    intro r
    by_cases hr : r ∈ ({c, a, b, d} : Finset R)
    · simp only [mem_insert, mem_singleton] at hr
      tauto
    · have := hs ▸ mem_compl.mpr hr
      simp only [mem_singleton] at this
      tauto
  have hs' : s ∉ ({c, a, b, d} : Finset R) := mem_compl.mp (hs ▸ mem_singleton_self s)
  simp only [mem_insert, mem_singleton, not_or] at hs'
  obtain ⟨hsc, hsa, hsb, hsd⟩ := hs'
  -- It is enough to find numbers for the matching sums of four rows.
  suffices h : (∀ r, 0 < μ (link G m) (univ.erase r)) ∧
      ∑ r, 1 / μ (link G m) (univ.erase r) ≤ 1 by
    have hle : ∀ r, μ (link G m) (univ.erase r) ≤ count G m 0 (univ.erase r) := fun r ↦
      le_count_of_card_le hm rows (by rw [card_erase_of_mem (mem_univ r), card_univ]; lia)
    exact ⟨fun r ↦ (h.1 r).trans_le (hle r), (sum_le_sum fun r _ ↦
      one_div_le_one_div_of_le (h.1 r) (hle r)).trans h.2⟩
  have key : ∀ a b d, H.Adj c a → H.Adj c b → H.Adj c d → a ≠ b → a ≠ d → b ≠ d → s ≠ a → s ≠ b →
      s ≠ d → (∀ r, r = c ∨ r = a ∨ r = b ∨ r = d ∨ r = s) → ¬ H.Adj s b → ¬ H.Adj s d →
      (¬ H.Adj s a ∨ ¬ H.Adj s c) → (∀ r, 0 < μ (link G m) (univ.erase r)) ∧
        ∑ r, 1 / μ (link G m) (univ.erase r) ≤ 1 := by
    intro a b d ha hb hd hab had hbd hsa hsb hsd hu h1 h2 h3
    refine five_rows link_symm (link_nonneg hm) (sum_link_le hm rows load) (a := a) (b := b) (c := c)
      (d := d) (s := s) ?_ ha.ne hb.ne hd.ne (Ne.symm hsc) hab had hsa.symm hbd hsb.symm hsd.symm
      (zero _ _ (not_adj_of_two hH hab ha hb)) (zero _ _ (not_adj_of_two hH had ha hd))
      (zero _ _ (not_adj_of_two hH hbd hb hd)) (zero _ _ fun h ↦ h1 h.symm)
      (zero _ _ fun h ↦ h2 h.symm) (h3.imp (fun h ↦ zero _ _ fun h' ↦ h h'.symm)
        fun h ↦ zero _ _ fun h' ↦ h h'.symm)
    ext r
    simpa using hu r
  -- The fifth row has a link to at most one of the others.
  have hsc' : ∀ x, H.Adj c x → H.Adj s x → ¬ H.Adj s c := fun x h h' h'' ↦
    not_adj_of_two hH hsc h'.symm h.symm h''
  by_cases h1 : H.Adj s a
  · exact key a b d ha hb hd hab had hbd hsa hsb hsd hu (not_adj_of_three hH hab hsc ha hb h1)
      (not_adj_of_three hH had hsc ha hd h1) (Or.inr (hsc' a ha h1))
  by_cases h2 : H.Adj s b
  · exact key b a d hb ha hd hab.symm hbd had hsb hsa hsd (fun r ↦ by have := hu r; tauto) h1
      (not_adj_of_three hH hbd hsc hb hd h2) (Or.inr (hsc' b hb h2))
  by_cases h3 : H.Adj s d
  · exact key d a b hd ha hb had.symm hbd.symm hab hsd hsa hsb (fun r ↦ by have := hu r; tauto) h1 h2
      (Or.inr (hsc' d hd h3))
  · exact key a b d ha hb hd hab had hbd hsa hsb hsd hu h2 h3 (Or.inl h1)

end TwoInequalities
