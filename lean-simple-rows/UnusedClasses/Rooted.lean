module

public import UnusedClasses.SimpleRows

/-!
# Choices through a given label

All rows but at most two consist of two halves of labels with the same conflicts. A label `u` of one
of the exceptional rows is fixed. Then a random choice in the other rows is free of conflicts, also
with `u`, with probability at least `1 / 2 ^ (n - 1)`: `pow_le_rooted`. The conflicts with `u` are
treated by a union bound, and each term is a system with fewer rows and another fixed label
(`union_bound`).
-/

@[expose] public noncomputable section
open Finset NestedHalves
open scoped Classical
namespace UnusedClasses

variable {R : Type*} [Fintype R] [LinearOrder R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {A : ∀ r, Finset (L r)}

omit [LinearOrder R] in
/-- A row with constant conflicts on two halves: the conflicts of `u` with this row, for weights
`X`. -/
theorem sum_conflict_le (ht : Fractional w t) (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) {j : R} (hA : ∑ a ∈ A j, w ⟨j, a⟩ = 1 / 2)
    (hc : IsConstant t A j) (u : Σ r, L r) {X : L j → ℝ} {h : ℝ} (hX : ∀ a, 2 * h ≤ X a) :
    ∑ a, w ⟨j, a⟩ * (t u ⟨j, a⟩ * X a) ≤
      2 * load w t u j * ((∑ a, w ⟨j, a⟩ * X a) - h) := by
  have hA' : ∑ a ∈ (A j)ᶜ, w ⟨j, a⟩ = 1 / 2 := by
    have := sum_add_sum_compl (A j) fun a => w ⟨j, a⟩
    rw [h1, hA] at this
    linarith
  have key (B : Finset (L j)) (hB : ∑ a ∈ B, w ⟨j, a⟩ = 1 / 2)
      (hBc : ∀ a ∈ B, ∀ b ∈ B, (a ∈ A j ↔ b ∈ A j)) :
      ∑ a ∈ B, w ⟨j, a⟩ * (t u ⟨j, a⟩ * X a) =
        2 * (∑ a ∈ B, w ⟨j, a⟩ * t u ⟨j, a⟩) * ∑ a ∈ B, w ⟨j, a⟩ * X a := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have e : ∑ b ∈ B, w ⟨j, b⟩ * t u ⟨j, b⟩ = 1 / 2 * t u ⟨j, a⟩ := by
      rw [← hB, sum_mul]
      exact sum_congr rfl fun b hb => by
        rw [ht.symm u, ht.symm u, hc b a (hBc b hb a ha)]
    rw [e]
    ring
  have low (B : Finset (L j)) (hB : ∑ a ∈ B, w ⟨j, a⟩ = 1 / 2) :
      h ≤ ∑ a ∈ B, w ⟨j, a⟩ * X a := by
    have := sum_le_sum fun a (_ : a ∈ B) => mul_le_mul_of_nonneg_left (hX a) (h0 ⟨j, a⟩)
    rw [← sum_mul, hB] at this
    linarith
  have k1 := key (A j) hA fun a ha b hb => iff_of_true ha hb
  have k2 := key (A j)ᶜ hA' fun a ha b hb => iff_of_false (mem_compl.mp ha) (mem_compl.mp hb)
  have n (B : Finset (L j)) : 0 ≤ ∑ a ∈ B, w ⟨j, a⟩ * t u ⟨j, a⟩ :=
    sum_nonneg fun _ _ => mul_nonneg (h0 _) (ht.nonneg _ _)
  rw [load, ← sum_add_sum_compl (A j), ← sum_add_sum_compl (A j),
    ← sum_add_sum_compl (A j) fun a => w ⟨j, a⟩ * X a, k1, k2]
  linarith [mul_nonneg (n (A j)) (sub_nonneg.mpr (low _ hA')),
    mul_nonneg (n (A j)ᶜ) (sub_nonneg.mpr (low _ hA))]

variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t) (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1)
include h0 ht h1

/-- The conflicts of `u` with the rows in `J`. -/
theorem union_bound {J S : Finset R} (hJ : J ⊆ S) (hA : ∀ j ∈ J, ∑ a ∈ A j, w ⟨j, a⟩ = 1 / 2)
    (hc : ∀ j ∈ J, IsConstant t A j) {b : (Σ r, L r) → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hb1 : ∀ v, v.1 ∈ J → b v = 1) (u : Σ r, L r) {h : ℝ}
    (low : ∀ j ∈ J, ∀ a, 2 * h ≤ weighted w t (fun v => b v * (1 - t ⟨j, a⟩ v)) (S.erase j)) :
    weighted w t b S - 2 * (∑ j ∈ J, load w t u j) * (weighted w t b S - h) ≤
      weighted w t (fun v => b v * if v.1 ∈ J then 1 - t u v else 1) S := by
  have one : ∀ j ∈ J, mean w (fun x => t u ⟨j, x j⟩ * ((∏ k ∈ S, b ⟨k, x k⟩) * free t S x)) ≤
      2 * load w t u j * (weighted w t b S - h) := by
    intro j hj
    have hS := insert_erase (hJ hj)
    have hn := notMem_erase j S
    have e1 : weighted w t b S =
        ∑ a, w ⟨j, a⟩ * weighted w t (fun v => b v * (1 - t ⟨j, a⟩ v)) (S.erase j) := by
      conv_lhs => rw [← hS, weighted_insert h1 ht b hn]
      exact sum_congr rfl fun a _ => by rw [hb1 _ hj, one_mul]
    have e2 : mean w (fun x => t u ⟨j, x j⟩ * ((∏ k ∈ S, b ⟨k, x k⟩) * free t S x)) =
        ∑ a, w ⟨j, a⟩ * (t u ⟨j, a⟩ *
          weighted w t (fun v => b v * (1 - t ⟨j, a⟩ v)) (S.erase j)) := by
      have e3 : mean w (fun x => t u ⟨j, x j⟩ * ((∏ k ∈ S, b ⟨k, x k⟩) * free t S x)) =
          weighted w t (fun v => b v * if v.1 = j then t u v else 1) S := by
        unfold weighted
        congr 1
        ext x
        rw [prod_mul_distrib, prod_eq_single_of_mem (f := fun k =>
          if k = j then t u ⟨k, x k⟩ else 1) j (hJ hj) fun k _ hk => ite_eq_right hk]
        simp only [ite_true]
        ring
      rw [e3]
      conv_lhs => rw [← hS, weighted_insert h1 ht _ hn]
      refine sum_congr rfl fun a _ => ?_
      simp only [ite_true, hb1 ⟨j, a⟩ hj, one_mul]
      congr 2
      exact weighted_congr fun v hv => by rw [ite_eq_right (ne_of_mem_erase hv), mul_one]
    rw [e1, e2]
    exact sum_conflict_le ht h0 h1 (hA j hj) (hc j hj) u (low j hj)
  have total : weighted w t b S - ∑ j ∈ J,
      mean w (fun x => t u ⟨j, x j⟩ * ((∏ k ∈ S, b ⟨k, x k⟩) * free t S x)) ≤
        weighted w t (fun v => b v * if v.1 ∈ J then 1 - t u v else 1) S := by
    unfold weighted mean
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => h0 _)
    dsimp only
    rw [← sum_mul, prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr hJ]
    have p : 0 ≤ (∏ k ∈ S, b ⟨k, x k⟩) * free t S x :=
      mul_nonneg (prod_nonneg fun _ _ => hb _) (free_nonneg ht S x)
    have := mul_le_mul_of_nonneg_right (one_sub_sum_le_prod (S := J)
      (f := fun j => t u ⟨j, x j⟩) (fun _ => ht.nonneg _ _) fun _ => ht.le_one _ _) p
    linarith
  have := sum_le_sum one
  rw [← sum_mul, ← mul_sum] at this
  linarith

/-- All rows in `S` have constant conflicts on their halves. -/
theorem pow_le_weighted (S : Finset R) (hA : ∀ j ∈ S, ∑ a ∈ A j, w ⟨j, a⟩ = 1 / 2)
    (hc : ∀ j ∈ S, IsConstant t A j) (u : Σ r, L r) :
    (1 / 2 : ℝ) ^ #S ≤ weighted w t (fun v => 1 - t u v) S := by
  induction S using Finset.strongInduction generalizing u with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [weighted_empty h1, card_empty, pow_zero]
    have two (k) (hk : k ∈ S) : 2 * (1 / 2 : ℝ) ^ #S = (1 / 2) ^ #(S.erase k) := by
      rw [← card_erase_add_one hk, pow_succ]
      ring
    have low (k) (hk : k ∈ S) (a : L k) : 2 * (1 / 2 : ℝ) ^ #S ≤
        weighted w t (fun v => 1 * (1 - t ⟨k, a⟩ v)) (S.erase k) := by
      simp only [one_mul]
      rw [two k hk]
      exact ih _ (erase_ssubset hk) (fun l hl => hA l (mem_of_mem_erase hl))
        (fun l hl => hc l (mem_of_mem_erase hl)) _
    have h2 := union_bound h0 ht h1 (Subset.refl S) hA hc (b := fun _ => 1)
      (fun _ => zero_le_one) (fun _ _ => rfl) u low
    rw [weighted_congr (b := fun v => 1 * if v.1 ∈ S then 1 - t u v else 1)
      (b' := fun v => 1 - t u v) fun v hv => by rw [ite_eq_left hv, one_mul]] at h2
    refine le_trans ?_ h2
    have hF : (1 / 2 : ℝ) ^ #S ≤ weighted w t (fun _ => 1) S := by
      have e := weighted_insert h1 ht (fun _ => 1) (notMem_erase j S)
      rw [insert_erase hj] at e
      have h3 := sum_le_sum fun a (_ : a ∈ univ) =>
        mul_le_mul_of_nonneg_left (low j hj a) (h0 ⟨j, a⟩)
      rw [← sum_mul, h1, one_mul] at h3
      simp only [one_mul] at e h3
      have : (0 : ℝ) ≤ (1 / 2) ^ #S := by positivity
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr hF)
      (by linarith [sum_load_le h0 ht u S] : 0 ≤ 1 - 2 * ∑ j ∈ S, load w t u j)]

/-- One more row `y`, with arbitrary conflicts and factors `b` for its labels. -/
theorem pow_mul_le_weighted {y : R} (S : Finset R) (hy : y ∉ S)
    (hA : ∀ j ∈ S, ∑ a ∈ A j, w ⟨j, a⟩ = 1 / 2) (hc : ∀ j ∈ S, IsConstant t A j) :
    ∀ b : (Σ r, L r) → ℝ, (∀ v, 0 ≤ b v) → (∀ v, b v ≤ 1) → (∀ v, v.1 ≠ y → b v = 1) →
      ∀ u, (1 / 2 : ℝ) ^ #S * (∑ a, w ⟨y, a⟩ * b ⟨y, a⟩ - 1 / 2) ≤
        weighted w t (fun v => b v * (1 - t u v)) (insert y S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro b hb hb1 hby u
    let b' (v : Σ r, L r) : ℝ := if v.1 = y then b v * (1 - t u v) else 1
    have hb' (v) : 0 ≤ b' v := by
      simp only [b']
      split_ifs
      exacts [mul_nonneg (hb v) (sub_nonneg.mpr (ht.le_one _ _)), zero_le_one]
    have hb1' (v) : b' v ≤ 1 := by
      simp only [b']
      split_ifs
      exacts [(mul_le_of_le_one_right (hb v) (sub_le_self _ (ht.nonneg _ _))).trans
        (hb1 v), le_rfl]
    have hby' (v : Σ r, L r) (hv : v.1 ≠ y) : b' v = 1 := ite_eq_right hv
    set μ := ∑ a, w ⟨y, a⟩ * b ⟨y, a⟩
    set μ' := ∑ a, w ⟨y, a⟩ * b' ⟨y, a⟩ with hμ'
    have hμ : μ - load w t u y ≤ μ' := by
      simp only [μ, hμ', load, ← sum_sub_distrib, b', ite_true]
      refine sum_le_sum fun a _ => ?_
      have := mul_le_mul_of_nonneg_left (hb1 ⟨y, a⟩) (mul_nonneg (h0 ⟨y, a⟩) (ht.nonneg u ⟨y, a⟩))
      linarith
    set H := (1 / 2 : ℝ) ^ #S
    have H0 : 0 ≤ H := by positivity
    have ne (j) (hj : j ∈ S) : j ≠ y := ne_of_mem_of_not_mem hj hy
    have h2 := union_bound h0 ht h1 (subset_insert y S) hA hc hb'
      (fun v hv => hby' v (ne _ hv)) u (h := H * (μ' - 1 / 2)) fun j hj a => by
        rw [erase_insert_of_ne (ne j hj).symm]
        have h3 := ih _ (erase_ssubset hj) (fun h => hy (mem_of_mem_erase h))
          (fun l hl => hA l (mem_of_mem_erase hl)) (fun l hl => hc l (mem_of_mem_erase hl))
          b' hb' hb1' hby' ⟨j, a⟩
        refine le_trans (le_of_eq ?_) h3
        simp only [H]
        rw [← card_erase_add_one hj, pow_succ]
        ring
    rw [weighted_congr (b := fun v => b' v * if v.1 ∈ S then 1 - t u v else 1)
      (b' := fun v => b v * (1 - t u v)) fun v hv => by
      rcases mem_insert.mp hv with h | h
      · simp [b', h, hy]
      · simp [b', h, ne _ h, hby v (ne _ h)]] at h2
    refine le_trans ?_ h2
    have hF : H * μ' ≤ weighted w t b' (insert y S) := by
      rw [weighted_insert h1 ht _ hy, hμ', mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [weighted_congr (b' := fun v => 1 - t ⟨y, a⟩ v) fun v hv => by
        rw [hby' v (ne _ hv), one_mul]]
      have := mul_le_mul_of_nonneg_left (pow_le_weighted h0 ht h1 S hA hc ⟨y, a⟩)
        (mul_nonneg (h0 ⟨y, a⟩) (hb' ⟨y, a⟩))
      linarith
    have hl := sum_load_le h0 ht u (insert y S)
    rw [sum_insert hy] at hl
    have h4 := load_nonneg h0 ht u y
    have h5 := mul_le_mul_of_nonneg_left hF
      (by linarith : 0 ≤ 1 - 2 * ∑ j ∈ S, load w t u j)
    have h6 : H * (μ - 1 / 2) ≤ H * (μ' - ∑ j ∈ S, load w t u j) :=
      mul_le_mul_of_nonneg_left (by linarith) H0
    linarith

/-- **A label of an exceptional row.** All rows but `o` and `o'` have constant halves. -/
theorem pow_le_rooted {o o' : R} (hA : ∀ j, j ≠ o → j ≠ o' → ∑ a ∈ A j, w ⟨j, a⟩ = 1 / 2)
    (hc : ∀ j, j ≠ o → j ≠ o' → IsConstant t A j) (a : L o) :
    (1 / 2 : ℝ) ^ (Fintype.card R - 1) ≤
      weighted w t (fun v => 1 - t ⟨o, a⟩ v) (univ.erase o) := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ o)]
  rcases eq_or_ne o' o with rfl | hoo
  · exact pow_le_weighted h0 ht h1 _ (fun j hj => hA j (ne_of_mem_erase hj) (ne_of_mem_erase hj))
      (fun j hj => hc j (ne_of_mem_erase hj) (ne_of_mem_erase hj)) _
  · have hm : o' ∈ univ.erase o := mem_erase.mpr ⟨hoo, mem_univ _⟩
    have hj {j} (hj : j ∈ (univ.erase o).erase o') : j ≠ o ∧ j ≠ o' :=
      ⟨ne_of_mem_erase (mem_of_mem_erase hj), ne_of_mem_erase hj⟩
    have h2 := pow_mul_le_weighted h0 ht h1 ((univ.erase o).erase o') (notMem_erase _ _)
      (fun j h => hA j (hj h).1 (hj h).2) (fun j h => hc j (hj h).1 (hj h).2) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ _ => rfl) ⟨o, a⟩
    simp only [mul_one, h1, one_mul] at h2
    rw [insert_erase hm] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [← card_erase_add_one hm, pow_succ]
    norm_num

omit h0 in
/-- The choices with the label `a` in row `o`. -/
theorem mean_label (o : R) (a : L o) :
    mean w (fun x => (if x o = a then 1 else 0) * free t univ x) =
      w ⟨o, a⟩ * weighted w t (fun v => 1 - t ⟨o, a⟩ v) (univ.erase o) := by
  have hn := notMem_erase o (univ : Finset R)
  let b (v : Σ r, L r) : ℝ := if v.1 = o → v = ⟨o, a⟩ then 1 else 0
  have e : mean w (fun x => (if x o = a then 1 else 0) * free t univ x) = weighted w t b univ := by
    unfold weighted
    congr 1
    ext x
    rw [prod_eq_single_of_mem o (mem_univ o) fun k _ hk => ite_eq_left fun h => absurd h hk]
    simp
  have h2 := weighted_insert h1 ht b hn
  rw [insert_erase (mem_univ o)] at h2
  rw [e, h2, sum_eq_single_of_mem a (mem_univ a) fun c _ hc => by simp [b, hc]]
  congr 1
  simp only [b, imp_self, ite_true, one_mul]
  exact weighted_congr fun v hv => by simp [ne_of_mem_erase hv]

end UnusedClasses
