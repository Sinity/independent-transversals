import Marks.Formula

/-! # Marked rows in certificates, Theorem 3.1 -/

open Finset

namespace Marks

variable (n L : ℕ)

/-- `n` rows without conflicts. -/
noncomputable def emptySys : Sys n Bool where
  p _ _ := 1 / 2
  pos _ _ := by norm_num
  sum _ := by simp
  edge _ _ := False
  symm h := h
  cross h := h.elim

/-- The conflicts of a ring in the rows `0, …, L - 1`. -/
def RingEdge (x y : Fin n × Bool) : Prop :=
  (Next L x.1 y.1 ∧ x.2 = true ∧ y.2 = false) ∨ (Next L y.1 x.1 ∧ y.2 = true ∧ x.2 = false)

instance : DecidableRel (RingEdge n L) := fun _ _ ↦ by unfold RingEdge; infer_instance

variable {n L} (hL : 2 ≤ L) (hLn : L ≤ n)

/-- A ring of `L` rows and `n - L` rows without conflicts. -/
noncomputable def ringSys (n : ℕ) (hL : 2 ≤ L) : Sys n Bool where
  p _ _ := 1 / 2
  pos _ _ := by norm_num
  sum _ := by simp
  edge := RingEdge n L
  symm h := h.symm
  cross {x y} h e := by
    rcases h with h | h
    · exact next_irrefl hL _ (e ▸ h.1)
    · exact next_irrefl hL _ (e ▸ h.1)

lemma emptySys_half : (emptySys n).HalfMatching := ⟨fun _ _ ↦ rfl, fun _ _ _ h ↦ h.elim⟩

include hL in
lemma next_inj {a a' b : Fin n} (h : Next L a b) (h' : Next L a' b) : a = a' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have e : a.val ≡ a'.val [MOD L] := Nat.ModEq.add_right_cancel' 1 (h2.symm.trans h4)
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt e h1 h3)

lemma ringSys_half : (ringSys n hL).HalfMatching := ⟨fun _ _ ↦ rfl, by
  intro x y z hy hz
  rcases hy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hz with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
  · exact Prod.ext (Fin.ext (h1.2.trans h4.2.symm)) (h3.trans h6.symm)
  · rw [h2] at h6; exact absurd h6 (by decide)
  · rw [h3] at h5; exact absurd h5 (by decide)
  · exact Prod.ext (next_inj hL h1 h4) (h2.trans h5.symm)⟩

lemma load_empty (x : Fin n × Bool) : (emptySys n).load x = 0 := by
  simp [Sys.load, emptySys]

include hLn in
lemma load_ring (x : Fin n × Bool) :
    (ringSys n hL).load x = if Free L x.1 then 0 else 1 / 2 := by
  classical
  have h : (ringSys n hL).load x =
      ∑ y : Fin n × Bool, if RingEdge n L x y then (1 / 2 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Sys.load]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ ?_
    exact if_congr Iff.rfl rfl rfl
  rw [h, ← sum_filter, sum_const]
  split_ifs with hf
  · rw [filter_eq_empty_iff.mpr fun y _ hy ↦ ?_]
    · simp
    · rcases hy with ⟨h, -⟩ | ⟨h, -⟩
      · exact (free_next hL _ hf _).1 h
      · exact (free_next hL _ hf _).2 h
  · have hx : x.1.val < L := not_le.mp hf
    obtain ⟨y, hy⟩ : ∃ y, RingEdge n L x y := by
      obtain ⟨a, b⟩ := x
      cases b with
      | true =>
        have := Nat.mod_lt (a.val + 1) (show 0 < L by omega)
        exact ⟨(⟨(a.val + 1) % L, by omega⟩, false), .inl ⟨⟨hx, rfl⟩, rfl, rfl⟩⟩
      | false =>
        have := Nat.mod_lt (a.val + (L - 1)) (show 0 < L by omega)
        refine ⟨(⟨(a.val + (L - 1)) % L, by omega⟩, true), .inr ⟨⟨this, ?_⟩, rfl, rfl⟩⟩
        rw [Nat.mod_add_mod, show a.val + (L - 1) + 1 = a.val + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hx]
    have : (univ.filter fun y ↦ RingEdge n L x y) = {y} := by
      ext z
      rw [mem_filter, mem_singleton, and_iff_right (mem_univ _)]
      exact ⟨fun hz ↦ (ringSys_half hL).matching x z y hz hy, fun e ↦ e ▸ hy⟩
    rw [this, card_singleton, one_smul]

/-- A term without conflicts. -/
def Term.Free (T : Term n) : Prop := ∀ i j, i < j → (i, j) ∉ T.pattern

lemma F_empty : (emptySys n).F = 2 ^ n := by
  classical
  have h : ∀ v : Fin n → Bool, (∏ i, (emptySys n).p i (v i)) *
      (if ∀ i j, ¬ (emptySys n).edge (i, v i) (j, v j) then 1 else 0) = (1 / 2 : ℝ) ^ n := fun v ↦ by
    simp [emptySys]
  rw [Sys.F, sum_congr rfl fun v _ ↦ h v, sum_const, card_univ, Fintype.card_pi]
  simp

include hLn in
lemma F_ring : 2 ^ (L - 1) * (ringSys n hL).F = 2 ^ n := by
  classical
  have : NeZero L := ⟨by omega⟩
  have key : (univ.filter fun v : Fin n → Bool ↦ ∀ i j, ¬ RingEdge n L (i, v i) (j, v j)) =
      univ.filter fun g ↦ ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)),
        Next L i j → ¬ (g i = true ∧ g j = false) := by
    refine filter_congr fun v _ ↦ ?_
    constructor
    · exact fun h i _ j _ hij hv ↦ h i j (.inl ⟨hij, hv⟩)
    · rintro h i j (⟨hr, hv⟩ | ⟨hr, hv⟩)
      · exact h i (mem_univ _) j (mem_univ _) hr hv
      · exact h j (mem_univ _) i (mem_univ _) hr hv
  have h : ∀ v : Fin n → Bool, (∏ i, (ringSys n hL).p i (v i)) *
      (if ∀ i j, ¬ (ringSys n hL).edge (i, v i) (j, v j) then 1 else 0) =
      if ∀ i j, ¬ RingEdge n L (i, v i) (j, v j) then (1 / 2 : ℝ) ^ n else 0 := fun v ↦ by
    rw [mul_ite, mul_one, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    simp [ringSys]
  have hu : (univ : Finset (Fin n)) = (univ : Finset (Fin L)).map (em hLn) ∪ rest n L := by
    ext x
    rw [mem_union, mem_map]
    refine iff_of_true (mem_univ _) ?_
    by_cases hf : Free L x
    · exact .inr (mem_filter.mpr ⟨mem_univ _, hf⟩)
    · obtain ⟨i, hi⟩ := exists_em hLn x hf
      exact .inl ⟨i, mem_univ _, hi⟩
  have hG : (G (Next L) (univ : Finset (Fin n)) : ℝ) = 2 ^ (n - L) * 2 := by
    have h1 := ring_sum hL hLn (le_refl L)
    rw [← Ring.T_eq (Ring.split_isRing L 1 hL) le_rfl, Ring.T_full (Ring.split_isRing L 1 hL)] at h1
    rw [← h1, hu, G_union hL hLn univ (rest n L) fun x hx ↦ (mem_filter.mp hx).2]
    have : powersetCard L (univ : Finset (Fin L)) = {univ} := by
      have := powersetCard_self (univ : Finset (Fin L))
      rwa [card_univ, Fintype.card_fin] at this
    rw [this, sum_singleton]
  rw [Sys.F, sum_congr rfl fun v _ ↦ h v, ← sum_filter, sum_const, key, nsmul_eq_mul]
  rw [show #(univ.filter fun g : Fin n → Bool ↦ ∀ i ∈ (univ : Finset (Fin n)),
    ∀ j ∈ (univ : Finset (Fin n)), Next L i j → ¬ (g i = true ∧ g j = false)) =
    G (Next L) (univ : Finset (Fin n)) from rfl, hG, one_div_pow]
  have h3 : (2 : ℝ) ^ (L - 1) * (2 ^ (n - L) * 2) = 2 ^ n := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  field_simp
  linear_combination h3

lemma val_empty_free (T : Term n) (hT : T.Free) : (emptySys n).val T = 1 := by
  classical
  have h (σ : Equiv.Perm (Fin n)) : (emptySys n).valAt T σ = 1 := by
    have h : ∀ v : Fin T.k → Bool, (∏ i, (emptySys n).p (σ (T.row i)) (v i)) *
        (if ∀ i j, i < j → ((emptySys n).edge (σ (T.row i), v i) (σ (T.row j), v j) ↔
          (i, j) ∈ T.pattern) then 1 else 0) *
        ∏ l, (1 - 2 * (emptySys n).load (σ (T.row (T.mark l)), v (T.mark l))) = (1 / 2) ^ T.k := by
      intro v
      rw [ite_eq_left fun i j hij ↦ ⟨fun h ↦ h.elim, fun h ↦ hT i j hij h⟩]
      simp only [load_empty]
      simp [emptySys]
    rw [Sys.valAt, sum_congr rfl fun v _ ↦ h v, sum_const, card_univ, Fintype.card_pi]
    simp
  rw [Sys.val, sum_congr rfl fun σ _ ↦ h σ, sum_const, card_univ, Fintype.card_perm]
  simp [Nat.factorial_ne_zero]

lemma val_empty_conflict (T : Term n) (hT : ¬ T.Free) : (emptySys n).val T = 0 := by
  classical
  unfold Term.Free at hT
  push Not at hT
  obtain ⟨i, j, hij, hm⟩ := hT
  have h (σ : Equiv.Perm (Fin n)) : (emptySys n).valAt T σ = 0 := by
    refine sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right fun h ↦ ((h i j hij).mpr hm).elim, mul_zero, zero_mul]
  rw [Sys.val, sum_congr rfl fun σ _ ↦ h σ, sum_const_zero, zero_div]

include hLn in
lemma val_ring_nonneg (T : Term n) : 0 ≤ (ringSys n hL).val T := by
  classical
  refine div_nonneg (sum_nonneg fun σ _ ↦ sum_nonneg fun v _ ↦ ?_) (Nat.cast_nonneg _)
  refine mul_nonneg (mul_nonneg (prod_nonneg fun i _ ↦ (ringSys n hL).pos _ _) ?_)
    (prod_nonneg fun l _ ↦ ?_)
  · split_ifs <;> norm_num
  · rw [load_ring hL hLn]
    split_ifs <;> norm_num

include hL in
lemma good_iff {k : ℕ} (ρ : Fin k → Fin n) (v : Fin k → Bool) :
    (∀ i j, i < j → ¬ RingEdge n L (ρ i, v i) (ρ j, v j)) ↔ Good (Next L) ρ v := by
  have hR := next_irrefl (n := n) hL
  constructor
  · intro h i j hr hv
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h i j hij (.inl ⟨hr, hv⟩)
    · subst hij
      exact hR _ hr
    · exact h j i hij (.inr ⟨hr, hv⟩)
  · rintro h i j - (⟨hr, hv⟩ | ⟨hr, hv⟩)
    · exact h i j hr hv
    · exact h j i hr hv

include hLn in
lemma val_ring_free (T : Term n) (hT : T.Free) :
    (ringSys n hL).val T = W (Next L) (Free L) T.marked T.row / (2 ^ T.k * n.factorial) := by
  classical
  have h (σ : Equiv.Perm (Fin n)) : (ringSys n hL).valAt T σ =
      (1 / 2) ^ T.k * ((if ∀ m ∈ T.marked, Free L (σ m) then N (Next L) (σ ∘ T.row) else 0 : ℕ) : ℝ) := by
    have hm : (∀ m ∈ T.marked, Free L (σ m)) ↔ ∀ l, Free L (σ (T.row (T.mark l))) := by
      simp [Term.marked]
    have h : ∀ v : Fin T.k → Bool, (∏ i, (ringSys n hL).p (σ (T.row i)) (v i)) *
        (if ∀ i j, i < j → ((ringSys n hL).edge (σ (T.row i), v i) (σ (T.row j), v j) ↔
          (i, j) ∈ T.pattern) then 1 else 0) *
        ∏ l, (1 - 2 * (ringSys n hL).load (σ (T.row (T.mark l)), v (T.mark l))) =
        (1 / 2) ^ T.k * ((if Good (Next L) (σ ∘ T.row) v then 1 else 0) *
          if ∀ l, Free L (σ (T.row (T.mark l))) then 1 else 0) := by
      intro v
      have p1 : ∏ i, (ringSys n hL).p (σ (T.row i)) (v i) = (1 / 2) ^ T.k := by simp [ringSys]
      have p2 : ∏ l, (1 - 2 * (ringSys n hL).load (σ (T.row (T.mark l)), v (T.mark l))) =
          if ∀ l, Free L (σ (T.row (T.mark l))) then (1 : ℝ) else 0 := by
        simp only [load_ring hL hLn]
        split_ifs with hf
        · exact prod_eq_one fun l _ ↦ by rw [ite_eq_left (hf l)]; norm_num
        · push Not at hf
          obtain ⟨l, hl⟩ := hf
          exact prod_eq_zero (mem_univ l) (by rw [ite_eq_right hl]; norm_num)
      rw [p1, p2, mul_assoc]
      congr 2
      refine if_congr (Iff.trans ?_ (good_iff hL (σ ∘ T.row) v)) rfl rfl
      exact forall₃_congr fun i j hij ↦ iff_false_right (hT i j hij)
    rw [Sys.valAt, sum_congr rfl fun v _ ↦ h v, ← mul_sum, ← sum_mul, if_congr hm rfl rfl]
    congr 1
    split_ifs
    · rw [mul_one, N, card_filter]
      push_cast
      rfl
    · simp
  rw [Sys.val, sum_congr rfl fun σ _ ↦ h σ, ← mul_sum, W]
  push_cast
  rw [one_div_pow]
  field_simp

include hLn in
/-- **The least mean** of a term without conflicts, with cost at most `n`. -/
theorem ring_ge (T : Term n) (hT : T.Free) (hc : T.cost ≤ n) :
    (R n L #T.marked : ℝ) ≤ 2 ^ (L - 1) * (ringSys n hL).val T := by
  have : NeZero L := ⟨by omega⟩
  have hsub : T.marked ⊆ univ.image T.row := by
    intro x hx
    obtain ⟨l, -, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ _)
  have ht : #T.marked ≤ T.t := card_image_le.trans_eq (card_fin _)
  have h := W_ge hL hLn T.marked T.row hsub (by unfold Term.cost at hc; omega)
  rw [val_ring_free hL hLn T hT, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linear_combination h

/-- **Theorem 3.1.** Suppose `R n L q' ≥ 1` for all `q' < q`, for one ring length `L`. Then a certificate
of cost at most `n` for a positive bound at `n` rows has a term without conflicts with at least `q`
marked rows. It is enough that the identity holds for half-row matchings. -/
theorem marked {q : ℕ} (hL : 2 ≤ L) (hLn : L ≤ n) (hq : ∀ q' < q, 1 ≤ R n L q') {c : ℝ} (hc : 0 < c)
    (C : Certificate n c) : ∃ i, 0 < C.a i ∧ (C.term i).Free ∧ q ≤ #(C.term i).marked := by
  classical
  let _ := C.fin
  by_contra! hno
  have h1 := C.eq (emptySys n) emptySys_half
  have h2 := C.eq (ringSys n hL) (ringSys_half hL)
  have h4 := F_ring hL hLn
  rw [F_empty] at h1
  have h3 : ∑ i, C.a i * (emptySys n).val (C.term i) ≤
      2 ^ (L - 1) * ∑ i, C.a i * (ringSys n hL).val (C.term i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rcases (C.pos i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have : (emptySys n).val (C.term i) ≤ 2 ^ (L - 1) * (ringSys n hL).val (C.term i) := by
      by_cases hT : (C.term i).Free
      · rw [val_empty_free _ hT]
        have h5 : (1 : ℝ) ≤ R n L #(C.term i).marked := by exact_mod_cast hq _ (hno i h0 hT)
        exact h5.trans (ring_ge hL hLn _ hT (C.cost i))
      · rw [val_empty_conflict _ hT]
        exact mul_nonneg (by positivity) (val_ring_nonneg hL hLn _)
    linear_combination C.a i * this
  have h5 : (2 : ℝ) ≤ 2 ^ (L - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← h1, ← h2] at h3
  nlinarith

lemma half_load {n : ℕ} {S : Sys n Bool} (h : S.HalfMatching) (x : Fin n × Bool) :
    S.load x ≤ 1 / 2 := by
  classical
  have e : S.load x = ∑ y : Fin n × Bool, if S.edge x y then (1 / 2 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Sys.load]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ if_congr Iff.rfl (h.half i v) rfl
  rw [e, ← sum_filter, sum_const, nsmul_eq_mul]
  have : #(univ.filter fun y ↦ S.edge x y) ≤ 1 := card_le_one.mpr fun y hy z hz ↦
    h.matching x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have : ((#(univ.filter fun y ↦ S.edge x y) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

/-- The same for an identity that is assumed for all systems with loads at most one half. -/
theorem marked_all {q : ℕ} (hL : 2 ≤ L) (hLn : L ≤ n) (hq : ∀ q' < q, 1 ≤ R n L q') {c : ℝ}
    (hc : 0 < c) {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ι → Term n)
    (hT : ∀ i, (T i).cost ≤ n)
    (h : ∀ (V : Type) [Fintype V] (S : Sys n V), (∀ x, S.load x ≤ 1 / 2) →
      S.F - c = ∑ i, a i * S.val (T i)) :
    ∃ i, 0 < a i ∧ (T i).Free ∧ q ≤ #(T i).marked :=
  marked hL hLn hq hc ⟨ι, a, ha, T, hT, fun S hS ↦ h Bool S (half_load hS)⟩

end Marks
