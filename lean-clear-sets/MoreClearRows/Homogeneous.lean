module

public import ClearRows.Links.Chain
public import MoreClearRows.Matching
import ClearRows.Links.Corner
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Matching polynomials with nonnegative coefficients

`psi q s` is the sum over all matchings `M` in `s` of `(1 + X) ^ (#s - 2 * #M)` times the product of
`-4 * X * q e` over `M`. For `q s(i, j) = v i j * v j i` with weights `v i j ≤ 1 / 2` of sum at most
`1` for each `i`, no coefficient of `psi q s` is negative. The proof is that of
`ClearRows.Links.light_bound`, with `1` and `X` in place of `1 + z / 2` and `z / 2`: the weights of
one row after the other are moved to a corner, and the rows visited form a chain.

* `light_nonneg`: this statement.
* `psi_nonneg`: smaller values `q s(i, j)`, and separate pairs with `q s(i, j) ≤ 1 / 2`.
-/

@[expose] public section

namespace ClearRows.Homogeneous

open Finset Polynomial MoreClearRows
open ClearRows.Links (Nonneg Light IsEnd both both_symm setRow isEnd_zero isEnd_grow isEnd_erase)

variable {I : Type*}

/-- The polynomial `1 + X`. -/
noncomputable def w : ℝ[X] := 1 + X

/-- The polynomial `2 * X`. -/
noncomputable def u : ℝ[X] := 2 * X

/-- The polynomial of a path of `n - 1` rows. -/
noncomputable def path (n : ℕ) : ℝ[X] := ∑ i ∈ range n, X ^ i

lemma nonneg_X : Nonneg X := fun k ↦ by
  rw [coeff_X]
  split_ifs <;> norm_num

lemma nonneg_path (n : ℕ) : Nonneg (path n) := Links.Nonneg.sum fun i _ ↦ nonneg_X.pow i

lemma nonneg_ring (n : ℕ) : Nonneg (1 + X ^ n) := Links.Nonneg.one.add (nonneg_X.pow n)

lemma path_add_two (n : ℕ) : path (n + 2) = w * path (n + 1) - X * path n := by
  simp only [path, sum_range_succ, w]
  ring

/-- A path closed to a ring. -/
lemma ring_eq (n : ℕ) : w * path (n + 2) - u * path (n + 1) = 1 + X ^ (n + 2) := by
  have h : (1 - X) * path (n + 1) = 1 - X ^ (n + 1) := mul_neg_geom_sum X (n + 1)
  rw [path, sum_range_succ, ← path, w, u]
  linear_combination h

lemma half_mul_two : C (1 / 2 : ℝ) * 2 = 1 := by
  rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]
  norm_num

lemma half_mul_u : C (1 / 2) * u = X := by
  rw [u]
  linear_combination X * half_mul_two

lemma half_mul_two_mul_u : C (1 / 2) * (2 * u) = u := by linear_combination u * half_mul_two

/-- The matching polynomial. -/
noncomputable def psi (q : Sym2 I → ℝ) (s : Finset I) : ℝ[X] :=
  matchingSum w (fun e ↦ -(2 * u) * C (q e)) s

/-- The values of the pairs. -/
def sq (v : I → I → ℝ) : Sym2 I → ℝ := Sym2.lift ⟨both v, both_symm v⟩

lemma sq_mk (v : I → I → ℝ) (i j : I) : sq v s(i, j) = v i j * v j i := rfl

/-- Only the pairs in `s` matter. -/
lemma psi_congr {q q' : Sym2 I → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q s(i, j) = q' s(i, j)) : psi q s = psi q' s := by
  refine sum_congr rfl fun M hM ↦ congrArg _ (prod_congr rfl fun e he ↦ ?_)
  obtain ⟨h1, h2⟩ := mem_matchings.mp hM
  induction e with | _ i j =>
    beta_reduce
    rw [h i (h1 _ he i (Sym2.mem_mk_left i j)) j (h1 _ he j (Sym2.mem_mk_right i j))
      fun h3 ↦ h2.1 _ he (Sym2.mk_isDiag_iff.mpr h3)]

variable [DecidableEq I]

/-- Remove one row. -/
lemma psi_eq {q : Sym2 I → ℝ} {s : Finset I} {i : I} (hi : i ∈ s) :
    psi q s = w * psi q (s.erase i) -
      2 * u * ∑ j ∈ s.erase i, C (q s(i, j)) * psi q ((s.erase i).erase j) := by
  rw [psi, matchingSum_eq hi, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by rw [psi]; ring)

/-- The polynomial of a chain of `q + 1` rows and the rows `s`. -/
noncomputable def chain (q : ℕ) (p : Sym2 I → ℝ) (s : Finset I) (i : I) (α : ℝ) (k : I) (β : ℝ) :
    ℝ[X] :=
  path (q + 2) * psi p s - C α * u * path (q + 1) * psi p (s.erase i) -
    C β * u * path (q + 1) * psi p (s.erase k) +
      if i = k then 0 else C α * C β * u ^ 2 * path q * psi p ((s.erase i).erase k)

lemma chain_comm (q : ℕ) (p : Sym2 I → ℝ) (s : Finset I) (i : I) (α : ℝ) (k : I) (β : ℝ) :
    chain q p s i α k β = chain q p s k β i α := by
  by_cases h : i = k
  · subst h
    simp only [chain, ite_true]
    ring
  · simp only [chain, h, Ne.symm h, ite_false, erase_right_comm (a := i)]
    ring

/-- A polynomial that is linear in some weights is nonnegative if it is so at the corners. -/
lemma nonneg_of_corners_zero {t : Finset I} {v : I → ℝ} {σ : ℝ} (σ0 : 0 ≤ σ)
    (v0 : ∀ i, 0 ≤ v i) (v1 : ∀ i, v i ≤ 1 / 2) (hv : σ + ∑ i ∈ t, v i ≤ 1) {x y : ℝ[X]}
    {z : I → ℝ[X]} (h1 : 1 / 2 < σ → Nonneg (x + y))
    (h2 : ∀ i ∈ t, Nonneg (x + C (1 / 2) * y + C (1 / 2) * z i))
    (h3 : Nonneg (x + C (1 / 2) * y))
    (h4 : ∀ v : I → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 1 / 2) → ∑ i ∈ t, v i ≤ 1 →
      Nonneg (x + ∑ i ∈ t, C (v i) * z i)) :
    Nonneg (x + C σ * y + ∑ i ∈ t, C (v i) * z i) := by
  have h := Links.nonneg_of_corners (r := 0) (x := x) (y := y) (z := z) σ0 v0 v1 hv
  simp only [sub_zero] at h
  exact h h1 h2 h3 h4

lemma psi_setRow (v : I → I → ℝ) (i : I) (x : I → ℝ) {t : Finset I} (hi : i ∉ t) :
    psi (sq (setRow v i x)) t = psi (sq v) t :=
  psi_congr fun j hj k hk _ ↦ by
    have h1 : j ≠ i := fun e ↦ hi (e ▸ hj)
    have h2 : k ≠ i := fun e ↦ hi (e ▸ hk)
    simp [sq_mk, setRow, h1, h2]

/-- The statement for fewer than `n` rows. -/
def Below (n : ℕ) (I : Type*) [DecidableEq I] : Prop :=
  ∀ (v : I → I → ℝ) (s : Finset I), Light v s → #s < n → Nonneg (psi (sq v) s)

section Chain

variable {n q : ℕ} {v : I → I → ℝ} {s : Finset I} {i k : I} {α β : ℝ}

/-- The row `i` is also the row at the other end. -/
lemma chain_step_eq (ih : Below n I) (hv : Light v s) (hi : i ∈ s) (hn : q + 1 + #s = n)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (hα : α + β + ∑ j ∈ s.erase i, v i j ≤ 1)
    (grow : ∀ j ∈ s.erase i, Nonneg (chain (q + 1) (sq v) (s.erase i) j (v j i) i 0))
    (stop : Nonneg (chain (q + 1) (sq v) (s.erase i) i 0 i 0))
    (dead : ∀ v, Light v s → Nonneg (chain q (sq v) s i 0 i 0)) :
    Nonneg (chain q (sq v) s i α i β) := by
  have hc := card_erase_add_one hi
  let y := -(u * path (q + 1) * psi (sq v) (s.erase i))
  let z (j : I) := -(2 * u * C (v j i) * path (q + 2) * psi (sq v) ((s.erase i).erase j))
  have e (v' : I → I → ℝ) (h : ∀ t, i ∉ t → psi (sq v') t = psi (sq v) t)
      (h' : ∀ j ∈ s.erase i, v' j i = v j i) (α β : ℝ) : chain q (sq v') s i α i β =
      path (q + 2) * w * psi (sq v) (s.erase i) + C (α + β) * y +
        ∑ j ∈ s.erase i, C (v' i j) * z j := by
    have hz : ∑ j ∈ s.erase i, C (v' i j) * z j = -(2 * u * path (q + 2) *
        ∑ j ∈ s.erase i, C (sq v' s(i, j)) * psi (sq v') ((s.erase i).erase j)) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [h _ fun h ↦ notMem_erase i s (mem_of_mem_erase h), sq_mk, h' j hj, C_mul]
      ring
    rw [hz, chain, ite_eq_left rfl, psi_eq hi, h _ (notMem_erase i s), C_add]
    ring
  rw [e v (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  refine nonneg_of_corners_zero (add_nonneg α0 β0) (hv.nonneg i) (hv.le_half i) hα (fun _ ↦ ?_)
    (fun j hj ↦ ?_) ?_ (fun x x0 x1 hx ↦ ?_)
  · have h1 : path (q + 2) * w * psi (sq v) (s.erase i) + y =
        (1 + X ^ (q + 2)) * psi (sq v) (s.erase i) := by
      simp only [y]
      linear_combination psi (sq v) (s.erase i) * ring_eq q
    rw [h1]
    exact (nonneg_ring _).mul (ih v _ (hv.erase i) (by omega))
  · convert grow j hj using 1
    simp only [chain, y, z, ne_of_mem_erase hj, ite_false, C_0, path_add_two (q + 1)]
    linear_combination -(path (q + 1) * psi (sq v) (s.erase i)) * half_mul_u -
      C (v j i) * path (q + 2) * psi (sq v) ((s.erase i).erase j) * half_mul_two_mul_u
  · convert stop using 1
    simp only [chain, y, ite_true, C_0, path_add_two (q + 1)]
    linear_combination -(path (q + 1) * psi (sq v) (s.erase i)) * half_mul_u
  · have h := dead _ (hv.setRow i x0 x1 hx)
    rw [e _ (fun t ht ↦ psi_setRow v i x ht) fun j hj ↦ by
      simp [setRow, ne_of_mem_erase hj]] at h
    simpa [setRow] using h

/-- The row at the other end is a different one. -/
lemma chain_step_ne (hik : i ≠ k) (hv : Light v s) (hi : i ∈ s)
    (α0 : 0 ≤ α) (α1 : α ≤ 1 / 2) (hα : α + ∑ j ∈ s.erase i, v i j ≤ 1)
    (grow : ∀ j ∈ s.erase i, Nonneg (chain (q + 1) (sq v) (s.erase i) j (v j i) k β))
    (stop : Nonneg (chain (q + 1) (sq v) (s.erase i) i 0 k β))
    (dead : ∀ x : I → ℝ, Light (setRow v i x) s →
      Nonneg (chain q (sq (setRow v i x)) s i 0 k β)) :
    Nonneg (chain q (sq v) s i α k β) := by
  have hi' : i ∈ s.erase k := mem_erase.mpr ⟨hik, hi⟩
  let y := -(u * path (q + 1) * psi (sq v) (s.erase i)) +
    C β * u ^ 2 * path q * psi (sq v) ((s.erase i).erase k)
  let z (j : I) := -(2 * u * C (v j i) * (path (q + 2) * psi (sq v) ((s.erase i).erase j) -
    if j = k then 0 else C β * u * path (q + 1) * psi (sq v) (((s.erase i).erase k).erase j)))
  have e (v' : I → I → ℝ) (h : ∀ t, i ∉ t → psi (sq v') t = psi (sq v) t)
      (h' : ∀ j ∈ s.erase i, v' j i = v j i) (α : ℝ) : chain q (sq v') s i α k β =
      path (q + 2) * w * psi (sq v) (s.erase i) -
        C β * u * path (q + 1) * w * psi (sq v) ((s.erase i).erase k) + C α * y +
          ∑ j ∈ s.erase i, C (v' i j) * z j := by
    have h1 : ∑ j ∈ s.erase i, C (v' i j) * z j = -(2 * u * path (q + 2) *
        ∑ j ∈ s.erase i, C (sq v' s(i, j)) * psi (sq v') ((s.erase i).erase j)) +
        2 * u * C β * u * path (q + 1) * ∑ j ∈ (s.erase i).erase k,
          C (sq v' s(i, j)) * psi (sq v') (((s.erase i).erase k).erase j) := by
      have h2 : ∑ j ∈ (s.erase i).erase k,
          C (sq v' s(i, j)) * psi (sq v') (((s.erase i).erase k).erase j) =
          ∑ j ∈ s.erase i, if j = k then 0 else
            C (sq v' s(i, j)) * psi (sq v') (((s.erase i).erase k).erase j) := by
        rw [← filter_ne', sum_filter]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
      rw [h2, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [h ((s.erase i).erase j) fun h ↦ notMem_erase i s (mem_of_mem_erase h),
        h (((s.erase i).erase k).erase j) fun h ↦
          notMem_erase i s (mem_of_mem_erase (mem_of_mem_erase h)), sq_mk, h' j hj, C_mul]
      simp only [z]
      split_ifs <;> ring
    rw [h1, chain, ite_eq_right hik, psi_eq hi, psi_eq hi',
      erase_right_comm (a := k), h _ (notMem_erase i s),
      h ((s.erase i).erase k) fun h ↦ notMem_erase i s (mem_of_mem_erase h)]
    simp only [y]
    ring
  rw [e v (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  refine nonneg_of_corners_zero α0 (hv.nonneg i) (hv.le_half i) hα (fun h ↦ absurd α1 (not_le.mpr h))
    (fun j hj ↦ ?_) ?_ (fun x x0 x1 hx ↦ ?_)
  · convert grow j hj using 1
    simp only [chain, y, z, path_add_two (q + 1), erase_right_comm (a := j) (b := k)]
    have e1 := path_add_two q
    split_ifs with hjk
    · subst hjk
      linear_combination -(path (q + 1) * psi (sq v) (s.erase i)) * half_mul_u +
        C β * u * psi (sq v) ((s.erase i).erase j) * (e1 + path q * half_mul_u) -
        C (v j i) * path (q + 2) * psi (sq v) ((s.erase i).erase j) * half_mul_two_mul_u
    · linear_combination -(path (q + 1) * psi (sq v) (s.erase i)) * half_mul_u +
        C β * u * psi (sq v) ((s.erase i).erase k) * (e1 + path q * half_mul_u) -
        C (v j i) * path (q + 2) * psi (sq v) ((s.erase i).erase j) * half_mul_two_mul_u +
        C (v j i) * C β * u * path (q + 1) * psi (sq v) (((s.erase i).erase k).erase j) *
          half_mul_two_mul_u
  · convert stop using 1
    simp only [chain, y, hik, ite_false, C_0, path_add_two (q + 1)]
    linear_combination -(path (q + 1) * psi (sq v) (s.erase i)) * half_mul_u +
      C β * u * psi (sq v) ((s.erase i).erase k) * (path_add_two q + path q * half_mul_u)
  · have h := dead x (hv.setRow i x0 x1 hx)
    rw [e _ (fun t ht ↦ psi_setRow v i x ht) fun j hj ↦ by
      simp [setRow, ne_of_mem_erase hj]] at h
    simpa [setRow] using h

end Chain

/-- A chain and other rows. -/
lemma chain_bound {n : ℕ} (ih : Below n I) (q : ℕ) {v : I → I → ℝ} {s : Finset I}
    (hv : Light v s) (hn : q + 1 + #s = n) {i k : I} {α β : ℝ} (hα : IsEnd v s i α k β)
    (hβ : IsEnd v s k β i α) : Nonneg (chain q (sq v) s i α k β) := by
  induction hm : 3 * #s + (if α = 0 then 0 else 1) + (if β = 0 then 0 else 1)
    using Nat.strong_induction_on generalizing q v s i k α β with
  | _ m IH =>
    have step {i k : I} {α β : ℝ} (hα : IsEnd v s i α k β) (hβ : IsEnd v s k β i α) (h : α ≠ 0)
        (hm : 3 * #s + (if α = 0 then 0 else 1) + (if β = 0 then 0 else 1) = m) :
        Nonneg (chain q (sq v) s i α k β) := by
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
        have e : chain q (sq v) s i 0 k 0 = path (q + 2) * psi (sq v) s := by
          rw [chain]
          simp only [C_0, zero_mul, ite_self]
          ring
        rw [e]
        exact (nonneg_path _).mul (ih v s hv (by omega))
      · rw [chain_comm]
        exact step hβ hα h' (by omega)
    · exact step hα hβ h hm

/-- One more row. -/
lemma light_step {n : ℕ} (ih : Below n I) {v : I → I → ℝ} {s : Finset I} (hv : Light v s)
    (hn : #s = n) : Nonneg (psi (sq v) s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [psi, matchingSum_empty]
    exact Links.Nonneg.one
  have hc := card_erase_add_one hi
  let z (j : I) := -(2 * u * C (v j i) * psi (sq v) ((s.erase i).erase j))
  have e : psi (sq v) s = w * psi (sq v) (s.erase i) + ∑ j ∈ s.erase i, C (v i j) * z j := by
    rw [psi_eq hi, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
    rw [sq_mk, C_mul]
    ring
  have p0 : path 0 = 0 := by simp [path]
  have p1 : path 1 = 1 := by simp [path]
  have p2 : path 2 = w := by simp [path, sum_range_succ, w]
  intro m
  obtain ⟨t, ht, ht2, h⟩ := Links.exists_corner (s.erase i) (fun j ↦ (z j).coeff m) (v i)
    (fun j _ ↦ hv.nonneg i j) (fun j _ ↦ hv.le_half i j) (hv.sum_le i hi)
  rw [e]
  simp only [coeff_add, finsetSum_coeff, coeff_C_mul]
  -- The value at the corner is a chain of the single row `i`.
  suffices ∃ j k α β, IsEnd v (s.erase i) j α k β ∧ IsEnd v (s.erase i) k β j α ∧
      w * psi (sq v) (s.erase i) + ∑ j ∈ t, C (1 / 2) * z j =
        chain 0 (sq v) (s.erase i) j α k β by
    obtain ⟨j, k, α, β, h1, h2, h3⟩ := this
    have h4 := chain_bound ih 0 (hv.erase i) (by omega) h1 h2 m
    rw [← h3] at h4
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul] at h4
    linarith
  have one {j : I} (hj : j ∈ s.erase i) (k : I) : IsEnd v (s.erase i) j (v j i) k 0 :=
    isEnd_grow (α := 0) hv hi hj (isEnd_zero v s k i 0) fun _ ↦ rfl
  have hz (j : I) : C (1 / 2) * z j =
      -(C (v j i) * u * psi (sq v) ((s.erase i).erase j)) := by
    linear_combination -(C (v j i) * psi (sq v) ((s.erase i).erase j)) * half_mul_two_mul_u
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

/-- **No coefficient is negative** for weights at most `1 / 2` of sum at most `1`. -/
theorem light_nonneg {v : I → I → ℝ} {s : Finset I} (hv : Light v s) :
    Nonneg (psi (sq v) s) := by
  induction hn : #s using Nat.strong_induction_on generalizing v s with
  | _ n ih => exact light_step (fun v s h1 h2 ↦ ih _ h2 h1 rfl) hv hn

/-- The rows `i` and `j` have no links to the other rows of `s`. -/
def Separate (q : Sym2 I → ℝ) (s : Finset I) (i j : I) : Prop :=
  q s(i, j) ≤ 1 / 2 ∧ ∀ k ∈ s, k ≠ i → k ≠ j → q s(i, k) = 0 ∧ q s(j, k) = 0

/-- A separate pair of rows gives a factor. -/
lemma psi_separate {q : Sym2 I → ℝ} {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (h : Separate q s i j) :
    psi q s = (1 + C (2 * (1 - 2 * q s(i, j))) * X + X ^ 2) * psi q ((s.erase i).erase j) := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  rw [psi_eq hi, sum_eq_single_of_mem j hj' fun k hk hkj ↦ by
      rw [(h.2 k (mem_of_mem_erase hk) (ne_of_mem_erase hk) hkj).1, C_0, zero_mul],
    psi_eq hj', sum_eq_zero fun k hk ↦ by
      have hk' := mem_of_mem_erase hk
      rw [(h.2 k (mem_of_mem_erase hk') (ne_of_mem_erase hk') (ne_of_mem_erase hk)).2, C_0,
        zero_mul], w, u]
  simp only [C_mul, C_sub, C_1, show C (2 : ℝ) = 2 from rfl]
  ring

/-- **No coefficient is negative**, also with smaller values and with separate pairs. -/
theorem psi_nonneg {q : Sym2 I → ℝ} {v : I → I → ℝ} {s : Finset I}
    (q0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ q s(i, j)) (v0 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ v i j)
    (hq : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q s(i, j) ≤ v i j * v j i)
    (sum_le : ∀ i ∈ s, ∑ j ∈ s.erase i, v i j ≤ 1)
    (half : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i j ≤ 1 / 2 ∨ Separate q s i j) : Nonneg (psi q s) := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    by_cases hs : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Separate q s i j
    · obtain ⟨i, hi, j, hj, hij, h⟩ := hs
      have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
      have sub : (s.erase i).erase j ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
      rw [psi_separate hi hj hij h]
      refine Links.Nonneg.mul ((Links.Nonneg.one.add
        ((Links.Nonneg.C (by linarith [h.1])).mul nonneg_X)).add (nonneg_X.pow 2))
        (ih _ ((card_erase_lt_of_mem hj').trans (card_erase_lt_of_mem hi))
          (fun k hk l hl ↦ q0 k (sub hk) l (sub hl)) (fun k hk l hl ↦ v0 k (sub hk) l (sub hl))
          (fun k hk l hl ↦ hq k (sub hk) l (sub hl)) (fun k hk ↦ ?_) (fun k hk l hl hkl ↦ ?_) rfl)
      · exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ sub) fun l hl _ ↦
          v0 k (sub hk) l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm).trans
            (sum_le k (sub hk))
      · exact (half k (sub hk) l (sub hl) hkl).imp_right fun h1 ↦
          ⟨h1.1, fun m hm ↦ h1.2 m (sub hm)⟩
    · push Not at hs
      have v1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i j ≤ 1 / 2 := fun i hi j hj hij ↦
        (half i hi j hj hij).resolve_right (hs i hi j hj hij)
      -- Smaller weights `x` with `q s(i, j) = x i j * x j i`.
      let x (i j : I) : ℝ := if i ∈ s ∧ j ∈ s ∧ i ≠ j then
        v i j * √(q s(i, j) / (v i j * v j i)) else 0
      have ex {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
          x i j = v i j * √(q s(i, j) / (v i j * v j i)) := ite_eq_left ⟨hi, hj, hij⟩
      have x_le {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : x i j ≤ v i j := by
        rw [ex hi hj hij]
        refine mul_le_of_le_one_right (v0 i hi j hj hij) (Real.sqrt_le_one.mpr ?_)
        exact div_le_one_of_le₀ (hq i hi j hj hij)
          (mul_nonneg (v0 i hi j hj hij) (v0 j hj i hi hij.symm))
      have hx : Light x s := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases h : i ∈ s ∧ j ∈ s ∧ i ≠ j
          · rw [ex h.1 h.2.1 h.2.2]
            exact mul_nonneg (v0 i h.1 j h.2.1 h.2.2) (Real.sqrt_nonneg _)
          · exact (ite_eq_right h).ge
        · by_cases h : i ∈ s ∧ j ∈ s ∧ i ≠ j
          · exact (x_le h.1 h.2.1 h.2.2).trans (v1 i h.1 j h.2.1 h.2.2)
          · exact (ite_eq_right h).le.trans (by norm_num)
        · exact (sum_le_sum fun j hj ↦ x_le hi (mem_of_mem_erase hj)
            (ne_of_mem_erase hj).symm).trans (sum_le i hi)
      rw [psi_congr (q' := sq x) fun i hi j hj hij ↦ ?_]
      · exact light_nonneg hx
      have h0 := q0 i hi j hj hij
      have h1 := hq i hi j hj hij
      rw [sq_mk, ex hi hj hij, ex hj hi hij.symm, Sym2.eq_swap (a := j), mul_comm (v j i) (v i j),
        mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg h0 (h0.trans h1))]
      rcases (h0.trans h1).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul]
        exact le_antisymm (h1.trans h2.ge) h0
      · exact (mul_div_cancel₀ _ h2.ne').symm

end ClearRows.Homogeneous
