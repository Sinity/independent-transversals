import Marks.Move

/-! # Different rows are the worst case -/

open Finset

namespace Marks

variable {n k : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (Out : Fin n → Prop)
  [DecidablePred Out]

/-- The sum over all placements in which the rows `M` avoid the ring. -/
def W (M : Finset (Fin n)) (r : Fin k → Fin n) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), if ∀ m ∈ M, Out (σ m) then N R (σ ∘ r) else 0

lemma W_move (hR : ∀ a, ¬ R a a) (M : Finset (Fin n)) (r : Fin k → Fin n) (p : Fin k) (b : Fin n)
    (hb : ∀ i, r i ≠ b) (hbM : b ∉ M) (hp : r p ∉ M) :
    W R Out M (Function.update r p b) ≤ W R Out M r := by
  have key (r' : Fin k → Fin n) : 2 * W R Out M r' = ∑ σ : Equiv.Perm (Fin n),
      if ∀ m ∈ M, Out (σ m) then N R (σ ∘ r') + N R (σ ∘ Equiv.swap (r p) b ∘ r') else 0 := by
    have h1 : W R Out M r' = ∑ σ : Equiv.Perm (Fin n),
        if ∀ m ∈ M, Out (σ m) then N R (σ ∘ Equiv.swap (r p) b ∘ r') else 0 := by
      rw [W, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (r p) b))]
      refine sum_congr rfl fun σ _ ↦ if_congr ?_ rfl rfl
      refine forall₂_congr fun m hm ↦ ?_
      rw [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fun e ↦ hp (by rwa [← e])) fun e ↦ hbM (by rwa [← e])]
    rw [two_mul]
    nth_rw 2 [h1]
    rw [W, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ by split_ifs <;> rfl
  refine Nat.le_of_mul_le_mul_left ?_ two_pos
  rw [key, key]
  refine sum_le_sum fun σ _ ↦ ?_
  split_ifs
  · exact N_move R hR r σ p b hb
  · exact le_rfl

/-- All positions outside the rows `M` can be moved to different rows. -/
lemma collapse (hR : ∀ a, ¬ R a a) (hk : k ≤ n) (M : Finset (Fin n)) (r : Fin k → Fin n)
    (hM : M ⊆ univ.image r) : ∃ r' : Fin k → Fin n, W R Out M r' ≤ W R Out M r ∧
      M ⊆ univ.image r' ∧ ∀ i j, r' i = r' j → r' i ∉ M → i = j := by
  induction hm : n - #(univ.image r) using Nat.strong_induction_on generalizing r with
  | _ m ih =>
  by_cases h : ∀ i j, r i = r j → r i ∉ M → i = j
  · exact ⟨r, le_rfl, hM, h⟩
  push Not at h
  obtain ⟨p, p', h1, h2, h3⟩ := h
  have hlt : #(univ.image r) < k := by
    refine lt_of_le_of_ne (card_image_le.trans_eq (card_fin k)) fun e ↦ h3 ?_
    exact card_image_iff.mp (e.trans (card_fin k).symm) (mem_coe.mpr (mem_univ p))
      (mem_coe.mpr (mem_univ p')) h1
  obtain ⟨b, hb⟩ : ∃ b, b ∉ univ.image r := by
    by_contra! hb
    have := card_le_card fun x (_ : x ∈ univ) ↦ hb x
    rw [card_fin] at this
    omega
  have hb' : ∀ i, r i ≠ b := fun i e ↦ hb (e ▸ mem_image_of_mem r (mem_univ i))
  have him : insert b (univ.image r) ⊆ univ.image (Function.update r p b) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_image.mpr ⟨p, mem_univ p, by simp⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      by_cases hi : i = p
      · exact mem_image.mpr ⟨p', mem_univ _, by rw [Function.update_of_ne (Ne.symm h3), hi, h1]⟩
      · exact mem_image.mpr ⟨i, mem_univ _, by rw [Function.update_of_ne hi]⟩
  have hc := card_le_card him
  rw [card_insert_of_notMem hb] at hc
  obtain ⟨r', g1, g2, g3⟩ := ih (n - #(univ.image (Function.update r p b))) (by omega)
    (Function.update r p b) (hM.trans ((subset_insert _ _).trans him)) rfl
  exact ⟨r', g1.trans (W_move R Out hR M r p b hb' (fun h ↦ hb (hM h)) h2), g2, g3⟩

/-- Choices of halves for all places without a conflict between places of `X`. -/
def G (X : Finset (Fin n)) : ℕ := #(univ.filter fun g : Fin n → Bool ↦
  ∀ i ∈ X, ∀ j ∈ X, R i j → ¬ (g i = true ∧ g j = false))

/-- If the positions outside `M` are in different places, only the set of these places matters. -/
lemma N_eq_G (M : Finset (Fin n)) (r : Fin k → Fin n) (σ : Equiv.Perm (Fin n))
    (hO : ∀ a, Out a → ∀ b, ¬ R a b ∧ ¬ R b a) (hσ : ∀ m ∈ M, Out (σ m))
    (hr : ∀ i j, r i = r j → r i ∉ M → i = j) :
    N R (σ ∘ r) * 2 ^ n = 2 ^ k * G R ((univ.image r \ M).map σ.toEmbedding) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : N R (σ ∘ r) = 1 := by
      rw [N, filter_true_of_mem fun h _ i ↦ i.elim0, card_univ, Fintype.card_pi]
      simp
    rw [this]
    simp [G]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set X := (univ.image r \ M).map σ.toEmbedding with hX
  have mX (i : Fin k) (hi : r i ∉ M) : σ (r i) ∈ X := by
    rw [hX, mem_map]
    exact ⟨r i, mem_sdiff.mpr ⟨mem_image_of_mem r (mem_univ i), hi⟩, rfl⟩
  have exX (x) (hx : x ∈ X) : ∃ i, r i ∉ M ∧ σ (r i) = x := by
    rw [hX, mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp h1
    exact ⟨i, h2, rfl⟩
  choose! f hf1 hf2 using exX
  have hf (i : Fin k) (hi : r i ∉ M) : f (σ (r i)) = i :=
    hr _ _ (σ.injective (hf2 _ (mX i hi))) (hf1 _ (mX i hi))
  let Θ : (Fin k → Bool) × (Fin n → Bool) → (Fin k → Bool) × (Fin n → Bool) := fun a ↦
    (fun i ↦ if r i ∈ M then a.1 i else a.2 (σ (r i)), fun x ↦ if x ∈ X then a.1 (f x) else a.2 x)
  have hΘ (a) : Θ (Θ a) = a := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun x ↦ ?_)
    · by_cases hi : r i ∈ M
      · simp [Θ, hi]
      · simp [Θ, hi, mX i hi, hf i hi]
    · by_cases hx : x ∈ X
      · simp [Θ, hx, hf1 x hx, hf2 x hx]
      · simp [Θ, hx]
  have e1 : N R (σ ∘ r) * 2 ^ n =
      #((univ.filter (Good R (σ ∘ r))) ×ˢ (univ : Finset (Fin n → Bool))) := by
    rw [card_product, N, card_univ, Fintype.card_pi]
    simp
  have e2 : 2 ^ k * G R X = #((univ : Finset (Fin k → Bool)) ×ˢ univ.filter fun g : Fin n → Bool ↦
      ∀ i ∈ X, ∀ j ∈ X, R i j → ¬ (g i = true ∧ g j = false)) := by
    rw [card_product, G, card_univ, Fintype.card_pi]
    simp
  rw [e1, e2]
  refine card_nbij' Θ Θ ?_ ?_ (fun a _ ↦ hΘ a) fun a _ ↦ hΘ a
  · rintro ⟨h, g⟩ hh
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hh ⊢
    intro x hx y hy hxy
    simp only [Θ, ite_eq_left hx, ite_eq_left hy]
    exact hh (f x) (f y) (by simpa [hf2 x hx, hf2 y hy] using hxy)
  · rintro ⟨h, g⟩ hh
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hh ⊢
    intro i j hij
    by_cases hi : r i ∈ M
    · exact absurd hij (hO _ (hσ _ hi) _).1
    by_cases hj : r j ∈ M
    · exact absurd hij (hO _ (hσ _ hj) _).2
    simp only [Θ, ite_eq_right hi, ite_eq_right hj]
    exact hh _ (mX i hi) _ (mX j hj) hij

/-! ### Averaging over placements -/

/-- Two disjoint pairs of sets of the same sizes are related by a permutation. -/
lemma exists_perm {M Q M' Q' : Finset (Fin n)} (h : Disjoint M Q) (h' : Disjoint M' Q')
    (e1 : #M = #M') (e2 : #Q = #Q') : ∃ τ : Equiv.Perm (Fin n),
      M.map τ.toEmbedding = M' ∧ Q.map τ.toEmbedding = Q' := by
  classical
  let ty (A B : Finset (Fin n)) (x : Fin n) : Fin 3 := if x ∈ A then 0 else if x ∈ B then 1 else 2
  have c0 (A B : Finset (Fin n)) : univ.filter (fun x ↦ ty A B x = 0) = A := by
    ext x; simp only [ty, mem_filter, mem_univ, true_and]; split_ifs <;> simp_all
  have c1 {A B : Finset (Fin n)} (hd : Disjoint A B) : univ.filter (fun x ↦ ty A B x = 1) = B := by
    ext x
    have : x ∈ A → x ∉ B := fun h ↦ disjoint_left.mp hd h
    simp only [ty, mem_filter, mem_univ, true_and]; split_ifs <;> simp_all
  have c2 {A B : Finset (Fin n)} (hd : Disjoint A B) :
      #(univ.filter fun x ↦ ty A B x = 2) = n - (#A + #B) := by
    rw [← card_union_of_disjoint hd]
    refine Eq.trans ?_ ((card_univ_diff (A ∪ B)).trans (by rw [Fintype.card_fin]))
    congr 1
    ext x
    simp only [ty, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
    split_ifs <;> simp_all
  have hc (c : Fin 3) : Nonempty ({x // ty M Q x = c} ≃ {x // ty M' Q' x = c}) := by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases c
    · simpa [c0] using e1
    · simpa [c1 h, c1 h'] using e2
    · simpa [c2 h, c2 h'] using by rw [e1, e2]
  let τ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun c ↦ (hc c).some
  have hτ (x) : ty M' Q' (τ x) = ty M Q x := Equiv.ofFiberEquiv_map _ x
  have a0 (A B : Finset (Fin n)) (x) : x ∈ A ↔ ty A B x = 0 := by
    have := Finset.ext_iff.mp (c0 A B) x
    rw [← this, mem_filter, and_iff_right (mem_univ x)]
  have a1 {A B : Finset (Fin n)} (hd : Disjoint A B) (x) : x ∈ B ↔ ty A B x = 1 := by
    have := Finset.ext_iff.mp (c1 hd) x
    rw [← this, mem_filter, and_iff_right (mem_univ x)]
  refine ⟨τ, ?_, ?_⟩
  · ext x
    rw [mem_map_equiv, a0 M Q, a0 M' Q', ← hτ, Equiv.apply_symm_apply]
  · ext x
    rw [mem_map_equiv, a1 h, a1 h', ← hτ, Equiv.apply_symm_apply]

/-- The disjoint pairs of sets with given sizes. -/
def pairs (n q m : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (powersetCard q univ ×ˢ powersetCard m univ).filter fun a ↦ Disjoint a.1 a.2

/-- A sum over all placements is a multiple of the sum over the images. -/
lemma average (M Q : Finset (Fin n)) (h : Disjoint M Q) :
    ∃ K, 0 < K ∧ (∀ f : Finset (Fin n) → Finset (Fin n) → ℕ,
      ∑ σ : Equiv.Perm (Fin n), f (M.map σ.toEmbedding) (Q.map σ.toEmbedding) =
        K * ∑ a ∈ pairs n #M #Q, f a.1 a.2) := by
  classical
  let fib (a : Finset (Fin n) × Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ ↦ (M.map σ.toEmbedding, Q.map σ.toEmbedding) = a
  have hm (σ : Equiv.Perm (Fin n)) :
      (M.map σ.toEmbedding, Q.map σ.toEmbedding) ∈ pairs n #M #Q := by
    simp [pairs, mem_powersetCard, h]
  have hfib (a) (ha : a ∈ pairs n #M #Q) : #(fib a) = #(fib (M, Q)) := by
    obtain ⟨M', Q'⟩ := a
    simp only [pairs, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at ha
    obtain ⟨τ, h1, h2⟩ := exists_perm h ha.2 ha.1.1.symm ha.1.2.symm
    symm
    refine card_bij (fun σ _ ↦ τ * σ) ?_ (fun σ _ σ' _ e ↦ mul_left_cancel e) ?_
    · intro σ hσ
      simp only [fib, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hσ ⊢
      rw [← h1, ← h2]
      nth_rw 2 [← hσ.1]
      nth_rw 2 [← hσ.2]
      simp only [map_map]
      exact ⟨rfl, rfl⟩
    · intro σ hσ
      simp only [fib, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      simp only [fib, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      have back {A B C : Finset (Fin n)} (h1 : A.map τ.toEmbedding = B)
          (h2 : C.map σ.toEmbedding = B) : C.map (τ⁻¹ * σ).toEmbedding = A := by
        ext x
        rw [mem_map_equiv, ← mem_map' τ.toEmbedding (s := A), h1, ← h2, mem_map_equiv]
        rfl
      exact ⟨back h1 hσ.1, back h2 hσ.2⟩
  refine ⟨#(fib (M, Q)), card_pos.mpr ⟨1, ?_⟩, fun f ↦ ?_⟩
  · simp only [fib, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor <;> · ext x; rw [mem_map_equiv]; rfl
  · rw [← sum_fiberwise_of_maps_to (t := pairs n #M #Q)
      (g := fun σ : Equiv.Perm (Fin n) ↦ (M.map σ.toEmbedding, Q.map σ.toEmbedding))
      fun σ _ ↦ hm σ, mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [← hfib a ha, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun σ hσ ↦ ?_
    rw [← (mem_filter.mp hσ).2]

end Marks
