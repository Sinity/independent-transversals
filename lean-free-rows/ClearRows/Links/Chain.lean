module

public import ClearRows.Links.Mu
import ClearRows.Links.Corner
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Systems without heavy pairs

Every row `i` has weights `v i j ≤ 1 / 2` of sum at most `1`, and the pair `i`, `j` has the value
`v i j * v j i`. We show that `mu` is at least `ring n`, coefficient by coefficient.

A chain of `q + 1` rows is a path in which each row has the weight `1 / 2` on its neighbours. The
end rows have the weight `1 / 2` on two rows `i` and `k` of the other rows `s`, and these have the
weights `α` and `β` on the ends. The polynomial `chain` of the whole system is linear in the weights
of `i`. So these weights can be moved to a corner. Then `i` joins the chain, or closes it to a ring,
or has no weight on the end.
-/

@[expose] public section

namespace ClearRows.Links

open Finset Polynomial

variable {I : Type*} [DecidableEq I]

/-- The values of the pairs. -/
def both (v : I → I → ℝ) (i j : I) : ℝ := v i j * v j i

omit [DecidableEq I] in
lemma both_symm (v : I → I → ℝ) (i j : I) : both v i j = both v j i := mul_comm _ _

/-- Weights without heavy pairs. -/
structure Light (v : I → I → ℝ) (s : Finset I) : Prop where
  nonneg : ∀ i j, 0 ≤ v i j
  le_half : ∀ i j, v i j ≤ 1 / 2
  sum_le : ∀ i ∈ s, ∑ j ∈ s.erase i, v i j ≤ 1

lemma Light.erase {v : I → I → ℝ} {s : Finset I} (h : Light v s) (i : I) :
    Light v (s.erase i) where
  nonneg := h.nonneg
  le_half := h.le_half
  sum_le j hj := (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (erase_subset _ _))
    fun k _ _ ↦ h.nonneg j k).trans (h.sum_le j (mem_of_mem_erase hj))

/-- The polynomial of a chain of `q + 1` rows and the rows `s`. -/
noncomputable def chain (q : ℕ) (p : I → I → ℝ) (s : Finset I) (i : I) (α : ℝ) (k : I) (β : ℝ) :
    ℝ[X] :=
  path (q + 2) * mu p s - C α * u * path (q + 1) * mu p (s.erase i) -
    C β * u * path (q + 1) * mu p (s.erase k) +
      if i = k then 0 else C α * C β * u ^ 2 * path q * mu p ((s.erase i).erase k)

lemma chain_comm (q : ℕ) (p : I → I → ℝ) (s : Finset I) (i : I) (α : ℝ) (k : I) (β : ℝ) :
    chain q p s i α k β = chain q p s k β i α := by
  by_cases h : i = k
  · subst h
    simp only [chain, ite_true]
    ring
  · simp only [chain, h, Ne.symm h, ite_false, erase_right_comm (a := i)]
    ring

/-- The condition for the row `i` with the weight `α` on one end of the chain. -/
def IsEnd (v : I → I → ℝ) (s : Finset I) (i : I) (α : ℝ) (k : I) (β : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 / 2 ∧
    (α ≠ 0 → i ∈ s ∧ α + (if i = k then β else 0) + ∑ j ∈ s.erase i, v i j ≤ 1)

lemma isEnd_zero (v : I → I → ℝ) (s : Finset I) (i k : I) (β : ℝ) : IsEnd v s i 0 k β :=
  ⟨le_rfl, by norm_num, fun h ↦ absurd rfl h⟩

/-- A polynomial that is linear in some weights is nonnegative if it is so at the corners. -/
lemma nonneg_of_corners {t : Finset I} {v : I → ℝ} {σ : ℝ} (σ0 : 0 ≤ σ) (v0 : ∀ i, 0 ≤ v i)
    (v1 : ∀ i, v i ≤ 1 / 2) (hv : σ + ∑ i ∈ t, v i ≤ 1) {x y r : ℝ[X]} {z : I → ℝ[X]}
    (h1 : 1 / 2 < σ → Nonneg (x + y - r))
    (h2 : ∀ i ∈ t, Nonneg (x + C (1 / 2) * y + C (1 / 2) * z i - r))
    (h3 : Nonneg (x + C (1 / 2) * y - r))
    (h4 : ∀ v : I → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 1 / 2) → ∑ i ∈ t, v i ≤ 1 →
      Nonneg (x + ∑ i ∈ t, C (v i) * z i - r)) :
    Nonneg (x + C σ * y + ∑ i ∈ t, C (v i) * z i - r) := by
  intro m
  have e := exists_corner_add t (fun i ↦ (z i).coeff m) v (d := y.coeff m) σ0 (fun i _ ↦ v0 i)
    (fun i _ ↦ v1 i) hv
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul]
  rcases e with ⟨hσ, e⟩ | ⟨i, hi, e⟩ | e | ⟨s, hs, hs2, e⟩
  · have h := h1 hσ m
    simp only [coeff_sub, coeff_add] at h
    linarith
  · have h := h2 i hi m
    simp only [coeff_sub, coeff_add, coeff_C_mul] at h
    linarith
  · have h := h3 m
    simp only [coeff_sub, coeff_add, coeff_C_mul] at h
    linarith
  · have hsum (f : I → ℝ) : ∑ i ∈ t, (if i ∈ s then 1 / 2 else 0) * f i =
        ∑ i ∈ s, 1 / 2 * f i := by
      simp only [ite_mul, zero_mul]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
    have h := h4 (fun i ↦ if i ∈ s then 1 / 2 else 0) (fun i ↦ by split_ifs <;> norm_num)
      (fun i ↦ by split_ifs <;> norm_num) (by
        have h := hsum fun _ ↦ 1
        simp only [mul_one] at h
        rw [h, sum_const, nsmul_eq_mul]
        have : (#s : ℝ) ≤ 2 := by exact_mod_cast hs2
        linarith) m
    simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul, hsum] at h
    linarith

/-- The weights `v` with other weights for the row `i`. -/
def setRow (v : I → I → ℝ) (i : I) (x : I → ℝ) (j k : I) : ℝ := if j = i then x k else v j k

lemma Light.setRow {v : I → I → ℝ} {s : Finset I} (h : Light v s) (i : I) {x : I → ℝ}
    (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1 / 2) (hx : ∑ j ∈ s.erase i, x j ≤ 1) :
    Light (setRow v i x) s where
  nonneg j k := by
    unfold Links.setRow
    split_ifs
    exacts [x0 k, h.nonneg j k]
  le_half j k := by
    unfold Links.setRow
    split_ifs
    exacts [x1 k, h.le_half j k]
  sum_le j hj := by
    unfold Links.setRow
    split_ifs with e
    · rw [e]
      exact hx
    · exact h.sum_le j hj

lemma mu_setRow (v : I → I → ℝ) (i : I) (x : I → ℝ) {t : Finset I} (hi : i ∉ t) :
    mu (both (setRow v i x)) t = mu (both v) t :=
  mu_congr (both_symm _) (both_symm _) fun j hj k hk _ ↦ by
    have h1 : j ≠ i := fun e ↦ hi (e ▸ hj)
    have h2 : k ≠ i := fun e ↦ hi (e ▸ hk)
    simp [both, setRow, h1, h2]

lemma half_mul_two_mul_u : C (1 / 2) * (2 * u) = u := by
  rw [mul_left_comm, half_mul_u, u]

/-- One row added to the lower bound for smaller systems. -/
def Bound (n : ℕ) (I : Type*) [DecidableEq I] : Prop :=
  ∀ (v : I → I → ℝ) (s : Finset I), Light v s → #s < n → Nonneg (mu (both v) s - ring #s)

section Chain

variable {n q : ℕ} {v : I → I → ℝ} {s : Finset I} {i k : I} {α β : ℝ}

/-- The row `i` is also the row at the other end. -/
lemma chain_step_eq (ih : Bound n I) (hv : Light v s) (hi : i ∈ s) (hn : q + 1 + #s = n)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (hα : α + β + ∑ j ∈ s.erase i, v i j ≤ 1)
    (grow : ∀ j ∈ s.erase i, Nonneg (chain (q + 1) (both v) (s.erase i) j (v j i) i 0 - ring n))
    (stop : Nonneg (chain (q + 1) (both v) (s.erase i) i 0 i 0 - ring n))
    (dead : ∀ v, Light v s → Nonneg (chain q (both v) s i 0 i 0 - ring n)) :
    Nonneg (chain q (both v) s i α i β - ring n) := by
  have hc := card_erase_add_one hi
  let y := -(u * path (q + 1) * mu (both v) (s.erase i))
  let z (j : I) := -(2 * u * C (v j i) * path (q + 2) * mu (both v) ((s.erase i).erase j))
  have e (v' : I → I → ℝ) (h : ∀ t, i ∉ t → mu (both v') t = mu (both v) t)
      (h' : ∀ j ∈ s.erase i, v' j i = v j i) (α β : ℝ) : chain q (both v') s i α i β =
      path (q + 2) * w * mu (both v) (s.erase i) + C (α + β) * y +
        ∑ j ∈ s.erase i, C (v' i j) * z j := by
    have hz : ∑ j ∈ s.erase i, C (v' i j) * z j = -(2 * u * path (q + 2) *
        ∑ j ∈ s.erase i, C (both v' i j) * mu (both v') ((s.erase i).erase j)) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [h _ fun h ↦ notMem_erase i s (mem_of_mem_erase h), both, h' j hj, C_mul]
      ring
    rw [hz, chain, ite_eq_left rfl, mu_eq (both_symm v') hi, expand, h _ (notMem_erase i s), C_add]
    ring
  rw [e v (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  refine nonneg_of_corners (add_nonneg α0 β0) (hv.nonneg i) (hv.le_half i) hα (fun _ ↦ ?_)
    (fun j hj ↦ ?_) ?_ (fun x x0 x1 hx ↦ ?_)
  · have h1 : path (q + 2) * w * mu (both v) (s.erase i) + y - ring n =
        ring (q + 2) * (mu (both v) (s.erase i) - ring #(s.erase i)) +
          (ring (q + 2) * ring #(s.erase i) - ring (q + 2 + #(s.erase i))) := by
      rw [show q + 2 + #(s.erase i) = n by omega, ring_add_two]
      simp only [y, u]
      ring
    rw [h1]
    exact ((nonneg_ring _).mul (ih v _ (hv.erase i) (by omega))).add (ring_mul_ring _ _)
  · convert grow j hj using 2
    simp only [chain, y, z, ne_of_mem_erase hj, ite_false, C_0, path_add_two (q + 1)]
    linear_combination -(path (q + 1) * mu (both v) (s.erase i)) * half_mul_u -
      C (v j i) * path (q + 2) * mu (both v) ((s.erase i).erase j) * half_mul_two_mul_u
  · convert stop using 2
    simp only [chain, y, ite_true, C_0, path_add_two (q + 1)]
    linear_combination -(path (q + 1) * mu (both v) (s.erase i)) * half_mul_u
  · have h := dead _ (hv.setRow i x0 x1 hx)
    rw [e _ (fun t ht ↦ mu_setRow v i x ht) fun j hj ↦ by
      simp [setRow, ne_of_mem_erase hj]] at h
    simpa [setRow] using h

/-- The row at the other end is a different one. -/
lemma chain_step_ne (hik : i ≠ k) (hv : Light v s) (hi : i ∈ s)
    (α0 : 0 ≤ α) (α1 : α ≤ 1 / 2) (hα : α + ∑ j ∈ s.erase i, v i j ≤ 1)
    (grow : ∀ j ∈ s.erase i, Nonneg (chain (q + 1) (both v) (s.erase i) j (v j i) k β - ring n))
    (stop : Nonneg (chain (q + 1) (both v) (s.erase i) i 0 k β - ring n))
    (dead : ∀ x : I → ℝ, Light (setRow v i x) s →
      Nonneg (chain q (both (setRow v i x)) s i 0 k β - ring n)) :
    Nonneg (chain q (both v) s i α k β - ring n) := by
  have hi' : i ∈ s.erase k := mem_erase.mpr ⟨hik, hi⟩
  let y := -(u * path (q + 1) * mu (both v) (s.erase i)) +
    C β * u ^ 2 * path q * mu (both v) ((s.erase i).erase k)
  let z (j : I) := -(2 * u * C (v j i) * (path (q + 2) * mu (both v) ((s.erase i).erase j) -
    if j = k then 0 else C β * u * path (q + 1) * mu (both v) (((s.erase i).erase k).erase j)))
  have e (v' : I → I → ℝ) (h : ∀ t, i ∉ t → mu (both v') t = mu (both v) t)
      (h' : ∀ j ∈ s.erase i, v' j i = v j i) (α : ℝ) : chain q (both v') s i α k β =
      path (q + 2) * w * mu (both v) (s.erase i) -
        C β * u * path (q + 1) * w * mu (both v) ((s.erase i).erase k) + C α * y +
          ∑ j ∈ s.erase i, C (v' i j) * z j := by
    have h1 : ∑ j ∈ s.erase i, C (v' i j) * z j = -(2 * u * path (q + 2) *
        ∑ j ∈ s.erase i, C (both v' i j) * mu (both v') ((s.erase i).erase j)) +
        2 * u * C β * u * path (q + 1) * ∑ j ∈ (s.erase i).erase k,
          C (both v' i j) * mu (both v') (((s.erase i).erase k).erase j) := by
      have h2 : ∑ j ∈ (s.erase i).erase k,
          C (both v' i j) * mu (both v') (((s.erase i).erase k).erase j) =
          ∑ j ∈ s.erase i, if j = k then 0 else
            C (both v' i j) * mu (both v') (((s.erase i).erase k).erase j) := by
        rw [← filter_ne', sum_filter]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
      rw [h2, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [h ((s.erase i).erase j) fun h ↦ notMem_erase i s (mem_of_mem_erase h),
        h (((s.erase i).erase k).erase j) fun h ↦
          notMem_erase i s (mem_of_mem_erase (mem_of_mem_erase h)), both, h' j hj, C_mul]
      simp only [z]
      split_ifs <;> ring
    rw [h1, chain, ite_eq_right hik, mu_eq (both_symm v') hi, mu_eq (both_symm v') hi', expand,
      expand, erase_right_comm (a := k), h _ (notMem_erase i s),
      h ((s.erase i).erase k) fun h ↦ notMem_erase i s (mem_of_mem_erase h)]
    simp only [y]
    ring
  rw [e v (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  refine nonneg_of_corners α0 (hv.nonneg i) (hv.le_half i) hα (fun h ↦ absurd α1 (not_le.mpr h))
    (fun j hj ↦ ?_) ?_ (fun x x0 x1 hx ↦ ?_)
  · convert grow j hj using 2
    simp only [chain, y, z, path_add_two (q + 1), erase_right_comm (a := j) (b := k)]
    have e1 := path_add_two q
    split_ifs with hjk
    · subst hjk
      linear_combination -(path (q + 1) * mu (both v) (s.erase i)) * half_mul_u +
        C β * u * mu (both v) ((s.erase i).erase j) * (e1 + path q * half_mul_u) -
        C (v j i) * path (q + 2) * mu (both v) ((s.erase i).erase j) * half_mul_two_mul_u
    · linear_combination -(path (q + 1) * mu (both v) (s.erase i)) * half_mul_u +
        C β * u * mu (both v) ((s.erase i).erase k) * (e1 + path q * half_mul_u) -
        C (v j i) * path (q + 2) * mu (both v) ((s.erase i).erase j) * half_mul_two_mul_u +
        C (v j i) * C β * u * path (q + 1) * mu (both v) (((s.erase i).erase k).erase j) *
          half_mul_two_mul_u
  · convert stop using 2
    simp only [chain, y, hik, ite_false, C_0, path_add_two (q + 1)]
    linear_combination -(path (q + 1) * mu (both v) (s.erase i)) * half_mul_u +
      C β * u * mu (both v) ((s.erase i).erase k) * (path_add_two q + path q * half_mul_u)
  · have h := dead x (hv.setRow i x0 x1 hx)
    rw [e _ (fun t ht ↦ mu_setRow v i x ht) fun j hj ↦ by
      simp [setRow, ne_of_mem_erase hj]] at h
    simpa [setRow] using h

/-- The end `j` of a chain that has grown by the row `i`. -/
lemma isEnd_grow (hv : Light v s) (hi : i ∈ s) {j : I} (hj : j ∈ s.erase i)
    (hβ : IsEnd v s k β i α) (hαi : i = k → β = 0) : IsEnd v (s.erase i) j (v j i) k β := by
  refine ⟨hv.nonneg j i, hv.le_half j i, fun _ ↦ ⟨hj, ?_⟩⟩
  have hij := ne_of_mem_erase hj
  have h1 : v j i + ∑ l ∈ (s.erase i).erase j, v j l = ∑ l ∈ s.erase j, v j l := by
    rw [erase_right_comm, add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, hi⟩)]
  have h2 := hv.sum_le j (mem_of_mem_erase hj)
  by_cases h0 : β = 0
  · simp only [h0, ite_self]
    linarith
  split_ifs with hjk
  · subst hjk
    have h3 := (hβ.2.2 h0).2
    rw [ite_eq_right hij] at h3
    linarith
  · linarith

lemma isEnd_erase (hv : Light v s) (hik : i ≠ k) (hβ : IsEnd v s k β i α) :
    IsEnd v (s.erase i) k β i 0 := by
  refine ⟨hβ.1, hβ.2.1, fun h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hβ.2.2 h
  rw [ite_eq_right hik.symm] at h2
  refine ⟨mem_erase.mpr ⟨hik.symm, h1⟩, ?_⟩
  rw [ite_self]
  have : ∑ j ∈ (s.erase i).erase k, v k j ≤ ∑ j ∈ s.erase k, v k j :=
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (erase_subset _ _))
      fun j _ _ ↦ hv.nonneg k j
  linarith

end Chain

/-- **The bound for a chain and other rows.** -/
theorem chain_bound {n : ℕ} (ih : Bound n I) (q : ℕ) {v : I → I → ℝ} {s : Finset I}
    (hv : Light v s) (hn : q + 1 + #s = n) {i k : I} {α β : ℝ} (hα : IsEnd v s i α k β)
    (hβ : IsEnd v s k β i α) : Nonneg (chain q (both v) s i α k β - ring n) := by
  induction hm : 3 * #s + (if α = 0 then 0 else 1) + (if β = 0 then 0 else 1)
    using Nat.strong_induction_on generalizing q v s i k α β with
  | _ m IH =>
    have step {i k : I} {α β : ℝ} (hα : IsEnd v s i α k β) (hβ : IsEnd v s k β i α) (h : α ≠ 0)
        (hm : 3 * #s + (if α = 0 then 0 else 1) + (if β = 0 then 0 else 1) = m) :
        Nonneg (chain q (both v) s i α k β - ring n) := by
      obtain ⟨hi, hs⟩ := hα.2.2 h
      have hc := card_erase_add_one hi
      rw [ite_eq_right h] at hm
      have le (x : ℝ) : (if x = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
      rcases eq_or_ne i k with rfl | hik
      · rw [ite_eq_left rfl] at hs
        refine chain_step_eq ih hv hi hn hα.1 hβ.1 hs (fun j hj ↦ ?_) ?_ fun v hv ↦ ?_
        · refine IH _ ?_ (q + 1) (hv.erase i) (by omega)
            (isEnd_grow (α := 0) hv hi hj (isEnd_zero v s i i 0) fun _ ↦ rfl)
            (isEnd_zero _ _ _ _ _) rfl
          have := le (v j i)
          have := le 0
          omega
        · refine IH _ ?_ (q + 1) (hv.erase i) (by omega) (isEnd_zero _ _ _ _ _)
            (isEnd_zero _ _ _ _ _) rfl
          simp only [ite_true]
          omega
        · refine IH _ ?_ q hv hn (isEnd_zero _ _ _ _ _) (isEnd_zero _ _ _ _ _) rfl
          simp only [ite_true]
          omega
      · rw [ite_eq_right hik, add_zero] at hs
        refine chain_step_ne hik hv hi hα.1 hα.2.1 hs (fun j hj ↦ ?_) ?_ fun x hx ↦ ?_
        · refine IH _ ?_ (q + 1) (hv.erase i) (by omega)
            (isEnd_grow hv hi hj hβ fun h ↦ absurd h hik) ?_ rfl
          · have := le (v j i)
            have := le β
            omega
          · refine ⟨hβ.1, hβ.2.1, fun h ↦ ?_⟩
            obtain ⟨h1, h2⟩ := (isEnd_erase hv hik hβ).2.2 h
            refine ⟨h1, ?_⟩
            split_ifs with hkj
            · subst hkj
              have h3 := (hβ.2.2 h).2
              rw [ite_eq_right hik.symm, ← add_sum_erase _ _ (mem_erase.mpr ⟨hik, hi⟩),
                erase_right_comm] at h3
              linarith
            · rwa [ite_self] at h2
        · refine IH _ ?_ (q + 1) (hv.erase i) (by omega) (isEnd_zero _ _ _ _ _)
            (isEnd_erase hv hik hβ) rfl
          simp only [ite_true]
          omega
        · refine IH _ ?_ q hx hn (isEnd_zero _ _ _ _ _) ⟨hβ.1, hβ.2.1, fun h ↦ ?_⟩ rfl
          · simp only [ite_true]
            omega
          · obtain ⟨h1, h2⟩ := hβ.2.2 h
            rw [ite_eq_right hik.symm] at h2
            exact ⟨h1, by simpa [setRow, hik.symm] using h2⟩
    by_cases h : α = 0
    · by_cases h' : β = 0
      · subst h h'
        have e : chain q (both v) s i 0 k 0 - ring n =
            path (q + 2) * (mu (both v) s - ring #s) +
              (path (q + 2) - ring (q + 1)) * ring #s +
                (ring (q + 1) * ring #s - ring (q + 1 + #s)) := by
          rw [chain, hn]
          simp only [C_0, zero_mul, ite_self]
          ring
        rw [e]
        exact (((nonneg_path _).mul (ih v s hv (by omega))).add
          ((path_sub_ring q).mul (nonneg_ring _))).add (ring_mul_ring _ _)
      · rw [chain_comm]
        exact step hβ hα h' (by omega)
    · exact step hα hβ h hm

/-- **The bound without heavy pairs.** -/
theorem light_bound {n : ℕ} (ih : Bound n I) {v : I → I → ℝ} {s : Finset I} (hv : Light v s)
    (hn : #s = n) : Nonneg (mu (both v) s - ring n) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [← hn, card_empty, mu_empty, ring, ite_eq_left rfl, sub_self]
    exact Nonneg.zero
  have hc := card_erase_add_one hi
  let z (j : I) := -(2 * u * C (v j i) * mu (both v) ((s.erase i).erase j))
  have e : mu (both v) s = w * mu (both v) (s.erase i) + ∑ j ∈ s.erase i, C (v i j) * z j := by
    rw [mu_eq (both_symm v) hi, expand, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
    rw [both, C_mul]
    ring
  have p0 : path 0 = 0 := by simp [path]
  have p1 : path 1 = 1 := by
    rw [path, a]
    ring
  have p2 : path 2 = w := by
    rw [path, w, a]
    ring
  intro m
  obtain ⟨t, ht, ht2, h⟩ := exists_corner (s.erase i) (fun j ↦ (z j).coeff m) (v i)
    (fun j _ ↦ hv.nonneg i j) (fun j _ ↦ hv.le_half i j) (hv.sum_le i hi)
  rw [e]
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul]
  -- The value at the corner is a chain of the single row `i`.
  suffices ∃ j k α β, IsEnd v (s.erase i) j α k β ∧ IsEnd v (s.erase i) k β j α ∧
      w * mu (both v) (s.erase i) + ∑ j ∈ t, C (1 / 2) * z j =
        chain 0 (both v) (s.erase i) j α k β by
    obtain ⟨j, k, α, β, h1, h2, h3⟩ := this
    have h4 := chain_bound ih 0 (hv.erase i) (by omega) h1 h2 m
    rw [← h3] at h4
    simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul] at h4
    linarith
  have one {j : I} (hj : j ∈ s.erase i) (k : I) : IsEnd v (s.erase i) j (v j i) k 0 :=
    isEnd_grow (α := 0) hv hi hj (isEnd_zero v s k i 0) fun _ ↦ rfl
  have hz (j : I) : C (1 / 2) * z j =
      -(C (v j i) * u * mu (both v) ((s.erase i).erase j)) := by
    linear_combination -(C (v j i) * mu (both v) ((s.erase i).erase j)) * half_mul_two_mul_u
  have hcard : #t = 0 ∨ #t = 1 ∨ #t = 2 := by omega
  rcases hcard with h0 | h1 | h2
  · rw [card_eq_zero] at h0
    refine ⟨i, i, 0, 0, isEnd_zero _ _ _ _ _, isEnd_zero _ _ _ _ _, ?_⟩
    simp [h0, chain, p2]
  · obtain ⟨j, rfl⟩ := card_eq_one.mp h1
    refine ⟨j, j, v j i, 0, one (by simpa using ht) j, isEnd_zero _ _ _ _ _, ?_⟩
    rw [sum_singleton, hz]
    simp only [chain, p2, p1, zero_add, ite_true, C_0]
    ring
  · obtain ⟨j, k, hjk, rfl⟩ := card_eq_two.mp h2
    have hj : j ∈ s.erase i := ht (by simp)
    have hk : k ∈ s.erase i := ht (by simp)
    have two {j k : I} (hjk : j ≠ k) (hj : j ∈ s.erase i) :
        IsEnd v (s.erase i) j (v j i) k (v k i) := by
      obtain ⟨h1, h2, h3⟩ := one hj k
      refine ⟨h1, h2, fun h ↦ ⟨hj, ?_⟩⟩
      have h4 := (h3 h).2
      rw [ite_eq_right hjk] at h4 ⊢
      exact h4
    refine ⟨j, k, v j i, v k i, two hjk hj, two hjk.symm hk, ?_⟩
    rw [sum_pair hjk, hz, hz]
    simp only [chain, p2, p1, p0, zero_add, hjk, ite_false]
    ring

end ClearRows.Links
