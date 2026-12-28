import Marks.RingSum

/-! # The least mean of a term without conflicts, formula (3.1) -/

open Finset

namespace Marks

section
open Nat

/-- The number of ways to place the rows, divided by the number of all placements. -/
lemma mult (n q L l : ℕ) (hq : 2 * q ≤ n) (hl : l ≤ L) (hLn : L ≤ n) :
    (if l ≤ n - 2 * q then (n - L).choose q * (n - L - q).choose (n - 2 * q - l) else 0) *
      n.descFactorial L = q.descFactorial (L - l) * (n - 2 * q).descFactorial l *
        (n.choose q * (n - q).choose (n - 2 * q)) := by
  split_ifs with h1
  swap
  · rw [descFactorial_of_lt (n := n - 2 * q) (k := l) (by omega)]; simp
  by_cases h2 : L - l ≤ q
  swap
  · rw [descFactorial_of_lt (n := q) (by omega)]
    by_cases h3 : n - L < q
    · rw [choose_eq_zero_of_lt h3]; simp
    · rw [choose_eq_zero_of_lt (n := n - L - q) (by omega)]; simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_sub_cancel_left] at h2 ⊢
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h1
  obtain rfl : n = l + b + 2 * (j + a) := by omega
  rw [show l + b + 2 * (j + a) - (l + j) = b + a + (j + a) by omega,
    show b + a + (j + a) - (j + a) = b + a by omega,
    show l + b + 2 * (j + a) - 2 * (j + a) = l + b by omega, Nat.add_sub_cancel_left,
    show l + b + 2 * (j + a) - (j + a) = l + b + (j + a) by omega]
  have e1 := add_choose_mul_factorial_mul_factorial (b + a) (j + a)
  have e2 := add_choose_mul_factorial_mul_factorial a b
  have e3 := factorial_mul_descFactorial (show l + j ≤ l + b + 2 * (j + a) by omega)
  have e4 := factorial_mul_descFactorial (show j ≤ j + a by omega)
  have e5 := factorial_mul_descFactorial (show l ≤ l + b by omega)
  have e6 := add_choose_mul_factorial_mul_factorial (l + b + (j + a)) (j + a)
  have e7 := add_choose_mul_factorial_mul_factorial (j + a) (l + b)
  rw [add_comm a b] at e2
  rw [add_comm (j + a) (l + b)] at e7
  rw [show l + b + 2 * (j + a) - (l + j) = b + a + (j + a) by omega] at e3
  rw [Nat.add_sub_cancel_left] at e4 e5
  rw [show l + b + (j + a) + (j + a) = l + b + 2 * (j + a) by omega] at e6
  refine Nat.eq_of_mul_eq_mul_right (show 0 < b ! * a ! * (j + a)! by positivity) ?_
  zify at *
  linear_combination
    ((l + b + 2 * (j + a)).descFactorial (l + j) : ℤ) * (b + a + (j + a)).choose (j + a) * (j + a)! * e2 +
    ((l + b + 2 * (j + a)).descFactorial (l + j) : ℤ) * e1 + e3 -
    (b ! : ℤ) * (l + b).descFactorial l * (j + a)! * (l + b + 2 * (j + a)).choose (j + a) *
      (l + b + (j + a)).choose (l + b) * e4 -
    ((j + a)! : ℤ) ^ 2 * (l + b + 2 * (j + a)).choose (j + a) * (l + b + (j + a)).choose (l + b) * e5 -
    ((j + a)! : ℤ) * (l + b + 2 * (j + a)).choose (j + a) * e7 - e6

end

/-- Formula (3.1): `2 ^ (L - 1)` times the least mean with `q` marked rows, at cost `n`. -/
def R (n L q : ℕ) : ℚ :=
  (∑ j ∈ range (L + 1), (2 ^ j * L / (L + j) : ℚ) * (L + j).choose (2 * j) *
    q.descFactorial j * (n - 2 * q).descFactorial (L - j)) / n.descFactorial L

variable {n L : ℕ}

lemma G_anti (T : Fin n → Fin n → Prop) [DecidableRel T] {X X' : Finset (Fin n)} (h : X ⊆ X') :
    G T X' ≤ G T X :=
  card_le_card fun _ hg ↦ mem_filter.mpr ⟨mem_univ _, fun i hi j hj ↦
    (mem_filter.mp hg).2 i (h hi) j (h hj)⟩

/-- The rows outside the ring. -/
def rest (n L : ℕ) : Finset (Fin n) := univ.filter (Free L)

variable [NeZero L] (hL : 2 ≤ L) (hLn : L ≤ n)

include hLn in
lemma card_rest : #(rest n L) = n - L := by
  have h : (univ.map (em hLn) : Finset (Fin n)) = univ \ rest n L := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_sdiff, rest, mem_filter, Free, not_le]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro h; exact ⟨⟨x, h⟩, rfl⟩
  have := congrArg card h
  rw [card_map, card_univ, Fintype.card_fin, card_univ_diff, Fintype.card_fin] at this
  have := card_le_univ (rest n L)
  rw [Fintype.card_fin] at this
  omega

lemma em_not_free (i : Fin L) : ¬ Free L (em hLn i) := not_le.mpr i.isLt

lemma exists_em (x : Fin n) (h : ¬ Free L x) : ∃ i, em hLn i = x := ⟨⟨x, not_le.mp h⟩, rfl⟩

include hL in
lemma G_union (Y : Finset (Fin L)) (Z : Finset (Fin n)) (hZ : ∀ x ∈ Z, Free L x) :
    G (Next L) (Y.map (em hLn) ∪ Z) = G (Next L) (Y.map (em hLn)) := by
  refine le_antisymm (G_anti _ subset_union_left) ?_
  refine card_le_card fun g hg ↦ mem_filter.mpr ⟨mem_univ _, fun i hi j hj hij ↦ ?_⟩
  rcases mem_union.mp hi with hi | hi
  · rcases mem_union.mp hj with hj | hj
    · exact (mem_filter.mp hg).2 i hi j hj hij
    · exact absurd hij (free_next hL j (hZ j hj) i).2
  · exact absurd hij (free_next hL i (hZ i hi) j).1

/-- The number of pairs with a given part in the ring. -/
lemma card_part (q m : ℕ) (Y : Finset (Fin L)) :
    #(((pairs n q m).filter fun a ↦ ∀ x ∈ a.1, Free L x).filter fun a ↦
      univ.filter (fun i ↦ em hLn i ∈ a.2) = Y) =
      if #Y ≤ m then (n - L).choose q * (n - L - q).choose (m - #Y) else 0 := by
  classical
  have hYZ (Z : Finset (Fin n)) (hZ : ∀ x ∈ Z, Free L x) : Disjoint (Y.map (em hLn)) Z := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact em_not_free hLn i (hZ _ hx')
  have split (Q : Finset (Fin n)) (h : univ.filter (fun i ↦ em hLn i ∈ Q) = Y) :
      Y.map (em hLn) ∪ Q.filter (Free L) = Q := by
    ext x
    rw [mem_union, mem_filter, mem_map, ← h]
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact (mem_filter.mp hi).2
      · exact h.1
    · intro hx
      by_cases hf : Free L x
      · exact .inr ⟨hx, hf⟩
      · obtain ⟨i, rfl⟩ := exists_em hLn x hf
        exact .inl ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have cardQ (Q : Finset (Fin n)) (h : univ.filter (fun i ↦ em hLn i ∈ Q) = Y) :
      #Y + #(Q.filter (Free L)) = #Q := by
    conv_rhs => rw [← split Q h]
    rw [card_union_of_disjoint (hYZ _ fun x hx ↦ (mem_filter.mp hx).2), card_map]
  split_ifs with hm
  swap
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha h
    have := cardQ a.2 h
    simp only [pairs, mem_filter, mem_product, mem_powersetCard] at ha
    omega
  have e : (n - L).choose q * (n - L - q).choose (m - #Y) =
      #((powersetCard q (rest n L)).sigma fun M ↦ powersetCard (m - #Y) (rest n L \ M)) := by
    rw [card_sigma, sum_congr rfl fun M hM ↦ show _ = (n - L - q).choose (m - #Y) by
      rw [card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp hM).1, card_rest hLn,
        (mem_powersetCard.mp hM).2], sum_const, card_powersetCard, card_rest hLn, smul_eq_mul]
  rw [e]
  refine card_bij' (fun a _ ↦ ⟨a.1, a.2.filter (Free L)⟩)
    (fun b _ ↦ (b.1, Y.map (em hLn) ∪ b.2)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    have := cardQ a.2 h2
    simp only [pairs, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at h1
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h1
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, h6 x hx⟩, h3⟩,
      mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by dsimp only; omega⟩⟩
    obtain ⟨h7, h8⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h8⟩, fun h ↦ disjoint_left.mp h5 h h7⟩
  · intro b hb
    obtain ⟨h1, h2⟩ := mem_sigma.mp hb
    obtain ⟨h1, h3⟩ := mem_powersetCard.mp h1
    obtain ⟨h2, h4⟩ := mem_powersetCard.mp h2
    have f1 : ∀ x ∈ b.1, Free L x := fun x hx ↦ (mem_filter.mp (h1 hx)).2
    have f2 : ∀ x ∈ b.2, Free L x := fun x hx ↦ (mem_filter.mp (mem_sdiff.mp (h2 hx)).1).2
    simp only [pairs, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
    refine ⟨⟨⟨⟨h3, ?_⟩, ?_⟩, f1⟩, ?_⟩
    · rw [card_union_of_disjoint (hYZ _ f2), card_map, h4]; omega
    · rw [disjoint_union_right]
      exact ⟨(hYZ _ f1).symm, disjoint_left.mpr fun x h h' ↦ (mem_sdiff.mp (h2 h')).2 h⟩
    · ext i
      rw [mem_filter, mem_union, mem_map' (em hLn)]
      have := em_not_free hLn i
      constructor
      · rintro ⟨-, h | h⟩
        · exact h
        · exact absurd (f2 _ h) this
      · exact fun h ↦ ⟨mem_univ _, .inl h⟩
  · intro a ha
    exact Prod.ext rfl (split a.2 (mem_filter.mp ha).2)
  · intro b hb
    obtain ⟨-, h2⟩ := mem_sigma.mp hb
    have f2 : ∀ x ∈ b.2, Free L x := fun x hx ↦
      (mem_filter.mp (mem_sdiff.mp ((mem_powersetCard.mp h2).1 hx)).1).2
    refine Sigma.ext rfl (heq_of_eq ?_)
    dsimp only
    ext x
    rw [mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · obtain ⟨i, -, rfl⟩ := mem_map.mp h
        exact absurd h' (em_not_free hLn i)
      · exact h
    · exact fun h ↦ ⟨.inr h, f2 x h⟩

include hL in
lemma pairs_sum (q m : ℕ) :
    ∑ a ∈ pairs n q m, (if ∀ x ∈ a.1, Free L x then G (Next L) a.2 else 0) =
      ∑ l ∈ range (L + 1), (if l ≤ m then (n - L).choose q * (n - L - q).choose (m - l) else 0) *
        ∑ Y ∈ powersetCard l (univ : Finset (Fin L)), G (Next L) (Y.map (em hLn)) := by
  classical
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin L)).powerset)
    (g := fun a ↦ univ.filter fun i ↦ em hLn i ∈ a.2) fun a _ ↦ by simp]
  have h := sum_powerset (univ : Finset (Fin L)) fun Y ↦
    (if #Y ≤ m then (n - L).choose q * (n - L - q).choose (m - #Y) else 0) *
      G (Next L) (Y.map (em hLn))
  rw [card_univ, Fintype.card_fin] at h
  refine Eq.trans (sum_congr rfl fun Y _ ↦ ?_) (h.trans (sum_congr rfl fun l _ ↦ ?_))
  · rw [← card_part hLn, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha ↦ ?_
    obtain ⟨-, h2⟩ := mem_filter.mp ha
    rw [← G_union hL hLn Y (a.2.filter (Free L)) fun x hx ↦ (mem_filter.mp hx).2]
    congr 1
    ext x
    rw [mem_union, mem_filter, mem_map, ← h2]
    constructor
    · intro hx
      by_cases hf : Free L x
      · exact .inr ⟨hx, hf⟩
      · obtain ⟨i, rfl⟩ := exists_em hLn x hf
        exact .inl ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact (mem_filter.mp hi).2
      · exact h.1
  · rw [mul_sum]
    exact sum_congr rfl fun Y hY ↦ by rw [(mem_powersetCard.mp hY).2]

include hL hLn in
/-- The mean when all rows outside `M` have one position, up to `#M` rows. -/
theorem mean_eq (M Q : Finset (Fin n)) (hd : Disjoint M Q) (hM : 2 * #M ≤ n)
    (hQ : #Q = n - 2 * #M) :
    2 ^ (L - 1) * ((∑ σ : Equiv.Perm (Fin n), if ∀ x ∈ M.map σ.toEmbedding, Free L x then
      G (Next L) (Q.map σ.toEmbedding) else 0 : ℕ) : ℝ) = 2 ^ n * n.factorial * R n L #M := by
  classical
  obtain ⟨K, -, hav⟩ := average M Q hd
  have e2 : n.factorial = K * (n.choose #M * (n - #M).choose (n - 2 * #M)) := by
    have h1 : #(pairs n #M #Q) = n.choose #M * (n - #M).choose #Q := by
      have h : pairs n #M #Q = ((powersetCard #M univ).sigma fun A ↦ powersetCard #Q (univ \ A)).map
          (Equiv.sigmaEquivProd _ _).toEmbedding := by
        ext ⟨A, B⟩
        simp [pairs, mem_powersetCard, subset_sdiff, disjoint_comm, and_assoc, and_comm,
          and_left_comm]
      rw [h, card_map, card_sigma, sum_congr rfl fun A hA ↦ show _ = (n - #M).choose #Q by
        rw [card_powersetCard, card_univ_diff, Fintype.card_fin, (mem_powersetCard.mp hA).2],
        sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    have := hav fun _ _ ↦ 1
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, sum_const, h1] at this
    simpa [hQ] using this
  rw [hav fun A B ↦ if ∀ x ∈ A, Free L x then G (Next L) B else 0, pairs_sum hL hLn, hQ]
  have hn0 : (n.descFactorial L : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hLn).ne'
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have term : ∀ j ∈ range (L + 1), (2 : ℝ) ^ (L - 1) *
      (((if L - j ≤ n - 2 * #M then (n - L).choose #M * (n - L - #M).choose (n - 2 * #M - (L - j))
        else 0 : ℕ) : ℝ) *
      ((∑ Y ∈ powersetCard (L - j) (univ : Finset (Fin L)), G (Next L) (Y.map (em hLn)) : ℕ) : ℝ)) *
      n.descFactorial L =
      2 ^ n * (n.choose #M * (n - #M).choose (n - 2 * #M)) * ((2 ^ j * L / (L + j)) *
        (L + j).choose (2 * j) * (#M).descFactorial j * (n - 2 * #M).descFactorial (L - j)) := by
    intro j hj
    have hj' : j ≤ L := by have := mem_range.mp hj; omega
    have h1 := mult n #M L (L - j) hM (by omega) hLn
    have h1' : (((if L - j ≤ n - 2 * #M then (n - L).choose #M * (n - L - #M).choose
        (n - 2 * #M - (L - j)) else 0 : ℕ) : ℝ)) * n.descFactorial L = (#M).descFactorial j *
        (n - 2 * #M).descFactorial (L - j) * (n.choose #M * (n - #M).choose (n - 2 * #M)) := by
      rw [show L - (L - j) = j by omega] at h1
      exact_mod_cast h1
    rw [ring_sum hL hLn (by omega)]
    have h2 : ExactRows.System.ringValue L (L - j) = 2 * L / (L + j) * (L + j).choose (2 * j) := by
      rw [ExactRows.System.ringValue, show 2 * L - (L - j) = L + j by omega, Nat.cast_sub hj',
        ← Nat.choose_symm (show L - j ≤ L + j by omega), show L + j - (L - j) = 2 * j by omega]
      congr 2
      ring
    have h3 : (2 : ℝ) ^ (L - 1) * 2 ^ (n - (L - j)) * 2 = 2 ^ n * 2 ^ j := by
      rw [← pow_add, ← pow_succ, ← pow_add]
      congr 1
      omega
    rw [h2]
    linear_combination ((2 : ℝ) ^ (L - 1) * 2 ^ (n - (L - j)) *
      (2 * L / (L + j) * (L + j).choose (2 * j))) * h1' + (L / (L + j) * (L + j).choose (2 * j) *
      ((#M).descFactorial j * (n - 2 * #M).descFactorial (L - j) *
        (n.choose #M * (n - #M).choose (n - 2 * #M))) : ℝ) * h3
  have hsum := sum_congr (rfl : range (L + 1) = _) term
  rw [← sum_mul, ← mul_sum, ← mul_sum] at hsum
  have refl (f : ℕ → ℝ) : ∑ l ∈ range (L + 1), f l = ∑ j ∈ range (L + 1), f (L - j) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun j _ ↦ by rw [show L + 1 - 1 - j = L - j by omega]
  have e2' : (n.factorial : ℝ) = K * (n.choose #M * (n - #M).choose (n - 2 * #M)) := by
    exact_mod_cast e2
  rw [R, e2']
  push_cast at hsum ⊢
  rw [← mul_div_assoc, eq_div_iff hn0, refl]
  linear_combination (K : ℝ) * hsum

/-- Rows outside `M` with more positions, or fewer rows, do not give a smaller mean. -/
theorem W_ge {k : ℕ} (hL : 2 ≤ L) (hLn : L ≤ n) (M : Finset (Fin n)) (r : Fin k → Fin n)
    (hM : M ⊆ univ.image r) (hk : k + #M ≤ n) :
    2 ^ k * n.factorial * (R n L #M : ℝ) ≤ 2 ^ (L - 1) * W (Next L) (Free L) M r := by
  classical
  obtain ⟨r', h1, h2, h3⟩ := collapse (Next L) (Free L) (next_irrefl hL) (by omega) M r hM
  have hd : Disjoint M (univ.image r' \ M) := disjoint_sdiff
  have hcard : #M + #(univ.image r' \ M) ≤ k := by
    rw [← card_union_of_disjoint hd, union_sdiff_of_subset h2]
    exact card_image_le.trans_eq (card_fin k)
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_subsuperset_card_eq (n := n - 2 * #M)
    (show univ.image r' \ M ⊆ univ \ M from sdiff_subset_sdiff (subset_univ _) subset_rfl)
    (by omega) (by rw [card_univ_diff, Fintype.card_fin]; omega)
  have hdQ : Disjoint M Q := disjoint_right.mpr fun x hx ↦ (mem_sdiff.mp (hQ2 hx)).2
  have e1 : 2 ^ k * (∑ σ : Equiv.Perm (Fin n), if ∀ x ∈ M.map σ.toEmbedding, Free L x then
      G (Next L) (Q.map σ.toEmbedding) else 0) ≤ W (Next L) (Free L) M r' * 2 ^ n := by
    rw [W, sum_mul, mul_sum]
    refine sum_le_sum fun σ _ ↦ ?_
    have hiff : (∀ x ∈ M.map σ.toEmbedding, Free L x) ↔ ∀ m ∈ M, Free L (σ m) := forall_mem_map
    rw [if_congr hiff rfl rfl]
    split_ifs with hσ
    · rw [N_eq_G (Next L) (Free L) M r' σ (free_next hL) hσ h3]
      exact Nat.mul_le_mul_left _ (G_anti _ (map_subset_map.mpr hQ1))
    · simp
  have e2 := mean_eq hL hLn M Q hdQ (by omega) hQ3
  have e3 : ((2 ^ k * (∑ σ : Equiv.Perm (Fin n), if ∀ x ∈ M.map σ.toEmbedding, Free L x then
      G (Next L) (Q.map σ.toEmbedding) else 0) : ℕ) : ℝ) ≤
      ((W (Next L) (Free L) M r * 2 ^ n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (e1.trans (Nat.mul_le_mul_right _ h1))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at e3
  have e4 := mul_le_mul_of_nonneg_left e3 (show (0 : ℝ) ≤ 2 ^ (L - 1) by positivity)
  refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ n) ?_ (by positivity)
  linear_combination e4 - 2 ^ k * e2

/-- The value is attained if the rows outside `M` have one position and the cost is `n`. -/
theorem W_eq {k : ℕ} (hL : 2 ≤ L) (hLn : L ≤ n) (M : Finset (Fin n)) (r : Fin k → Fin n)
    (hM : 2 * #M ≤ n) (hr : ∀ i j, r i = r j → r i ∉ M → i = j)
    (hQ : #(univ.image r \ M) = n - 2 * #M) :
    2 ^ (L - 1) * (W (Next L) (Free L) M r : ℝ) = 2 ^ k * n.factorial * R n L #M := by
  classical
  have e1 : W (Next L) (Free L) M r * 2 ^ n = 2 ^ k * (∑ σ : Equiv.Perm (Fin n),
      if ∀ x ∈ M.map σ.toEmbedding, Free L x then
      G (Next L) ((univ.image r \ M).map σ.toEmbedding) else 0) := by
    rw [W, sum_mul, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    have hiff : (∀ x ∈ M.map σ.toEmbedding, Free L x) ↔ ∀ m ∈ M, Free L (σ m) := forall_mem_map
    rw [if_congr hiff rfl rfl]
    split_ifs with hσ
    · exact N_eq_G (Next L) (Free L) M r σ (free_next hL) hσ hr
    · simp
  have e2 := mean_eq hL hLn M _ disjoint_sdiff hM hQ
  have e3 := congrArg (Nat.cast (R := ℝ)) e1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at e3
  refine mul_right_cancel₀ (show (2 : ℝ) ^ n ≠ 0 by positivity) ?_
  linear_combination 2 ^ (L - 1) * e3 + 2 ^ k * e2

end Marks
