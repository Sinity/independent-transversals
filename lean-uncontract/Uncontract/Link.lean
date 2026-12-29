module

public import Uncontract.Basic

/-! # Lemma 0: a complete link contracts without loss -/

@[expose] public section

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

variable {ι V : Type} [Fintype ι] [Fintype V] {row : V → ι} {d : ℕ} {G : SimpleGraph V}
  {A B : ι} {X Y : Finset V}

theorem IsCompleteLink.only_right (hG : IsSystem row d G) (l : IsCompleteLink row d G A B X Y)
    {x z : V} (hx : x ∈ X) (h : G.Adj x z) : z ∈ Y := by
  have hs : (Y : Set V) ⊆ {y | G.Adj x y} := fun y hy => l.complete x hx y hy
  have := Set.eq_of_subset_of_ncard_le hs (by
    rw [Set.ncard_coe_finset, l.right.2]; exact hG.degree x) (Set.toFinite _)
  have hz : z ∈ (Y : Set V) := this ▸ h
  exact hz

theorem IsCompleteLink.only_left (hG : IsSystem row d G) (l : IsCompleteLink row d G A B X Y)
    {y z : V} (hy : y ∈ Y) (h : G.Adj y z) : z ∈ X := by
  have hs : (X : Set V) ⊆ {x | G.Adj y x} := fun x hx => (l.complete x hx y hy).symm
  have := Set.eq_of_subset_of_ncard_le hs (by
    rw [Set.ncard_coe_finset, l.left.2]; exact hG.degree y) (Set.toFinite _)
  have hz : z ∈ (X : Set V) := this ▸ h
  exact hz

theorem contractRow_eq_iff (ne : A ≠ B) (x : {x // x ∉ X ∧ x ∉ Y}) (i : {i // i ≠ B}) :
    contractRow row ne X Y x = i ↔ row x = i ∨ (row x = B ∧ (i : ι) = A) := by
  unfold contractRow
  split_ifs with h
  · constructor
    · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · rintro (h' | ⟨-, h'⟩)
      · exact absurd (h'.symm.trans h) i.2
      · exact Subtype.ext h'.symm
  · simp [Subtype.ext_iff, h]

section
variable (hG : IsSystem row d G) (l : IsCompleteLink row d G A B X Y)
include hG l

/-- The transversals with a label of `A \ X` and a label of `Y`. -/
theorem sum_right (w : V → ℝ) :
    ∑ T ∈ transversals row G with T A ∉ X ∧ T B ∈ Y, ∏ i, w (T i) =
    ∑ T ∈ transversals (contractRow row l.ne X Y) (contract row G l.ne X Y) with
      row (T ⟨A, l.ne⟩) = A, (∏ i, w (T i)) * ∑ y ∈ Y, w y := by
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  refine sum_nbij (fun p i => if h : i = B then p.2 else (p.1 ⟨i, h⟩ : V)) ?_ ?_ ?_ ?_
  · rintro ⟨T, y⟩ h
    simp only [mem_product, mem_filter, mem_transversals] at h ⊢
    obtain ⟨⟨⟨hr, hT⟩, hA⟩, hy⟩ := h
    have hr' : ∀ i : {i // i ≠ B}, row (T i) = i := by
      intro i
      rcases (contractRow_eq_iff l.ne _ _).1 (hr i) with h | ⟨h, h'⟩
      · exact h
      · obtain rfl : i = ⟨A, l.ne⟩ := Subtype.ext h'
        exact hA
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_, ?_⟩
    · split_ifs with h
      · exact (l.right.1 y hy).trans h.symm
      · exact hr' ⟨i, h⟩
    · split_ifs at hij with h1 h2 h2
      · exact G.irrefl hij
      · exact (T ⟨j, h2⟩).2.1 (l.only_left hG hy hij)
      · exact (T ⟨i, h1⟩).2.1 (l.only_left hG hy hij.symm)
      · refine hT ⟨i, h1⟩ ⟨j, h2⟩ ⟨hij, ?_⟩
        rw [hr, hr]
        intro h
        exact G.irrefl (h ▸ hij)
    · simp only [l.ne, dite_false]; exact (T _).2.1
    · simpa using hy
  · rintro ⟨T, y⟩ - ⟨T', y'⟩ - h
    have h' := fun i => congrFun h i
    simp only at h'
    refine Prod.ext (funext fun i => Subtype.ext ?_) ?_
    · have := h' i; simpa [i.2] using this
    · have := h' B; simpa using this
  · intro T h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_transversals] at h
    obtain ⟨⟨hr, hT⟩, hA, hB⟩ := h
    have mem : ∀ i : {i // i ≠ B}, T i ∉ X ∧ T i ∉ Y := by
      refine fun i => ⟨fun hx => hA ?_, fun hy => i.2 ?_⟩
      · rw [← l.left.1 _ hx, hr]; exact hx
      · exact (hr i).symm.trans (l.right.1 _ hy)
    refine ⟨(fun i => ⟨T i, mem i⟩, T B), ?_, ?_⟩
    · simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_transversals]
      refine ⟨⟨⟨fun i => ?_, fun i j hij => hT _ _ hij.1⟩, hr A⟩, hB⟩
      exact (contractRow_eq_iff l.ne _ _).2 (Or.inl (hr i))
    · funext i
      by_cases h : i = B
      · subst h; simp
      · simp [h]
  · rintro ⟨T, y⟩ -
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ B, mul_comm]
    simp only [dite_true]
    congr 1
    exact prod_congr rfl fun i _ => by simp [i.2]

/-- The transversals with a label of `X` and a label of `B \ Y`. -/
theorem sum_left (w : V → ℝ) :
    ∑ T ∈ transversals row G with T A ∈ X, ∏ i, w (T i) =
    ∑ T ∈ transversals (contractRow row l.ne X Y) (contract row G l.ne X Y) with
      ¬ row (T ⟨A, l.ne⟩) = A, (∏ i, w (T i)) * ∑ x ∈ X, w x := by
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  refine sum_nbij (fun p i => if h : i = B then (p.1 ⟨A, l.ne⟩ : V) else
    if i = A then p.2 else (p.1 ⟨i, h⟩ : V)) ?_ ?_ ?_ ?_
  · rintro ⟨T, x⟩ h
    simp only [mem_product, mem_filter, mem_transversals] at h ⊢
    obtain ⟨⟨⟨hr, hT⟩, hA⟩, hx⟩ := h
    have hr' : ∀ i : {i // i ≠ B}, (i : ι) ≠ A → row (T i) = i := fun i hi =>
      ((contractRow_eq_iff l.ne _ _).1 (hr i)).resolve_right fun h => hi h.2
    have hB : row (T ⟨A, l.ne⟩) = B :=
      (((contractRow_eq_iff l.ne _ _).1 (hr ⟨A, l.ne⟩)).resolve_left hA).1
    have hTT : ∀ i j, ¬ G.Adj (T i) (T j) := by
      intro i j hij
      refine hT i j ⟨hij, ?_⟩
      rw [hr, hr]
      intro h
      exact G.irrefl (h ▸ hij)
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · split_ifs with h h'
      · exact hB.trans h.symm
      · exact (l.left.1 x hx).trans h'.symm
      · exact hr' ⟨i, h⟩ h'
    · split_ifs at hij
      all_goals first
        | exact G.irrefl hij
        | exact hTT _ _ hij
        | exact (T _).2.2 (l.only_right hG hx hij)
        | exact (T _).2.2 (l.only_right hG hx hij.symm)
    · simpa [l.ne] using hx
  · rintro ⟨T, y⟩ - ⟨T', y'⟩ - h
    have h' := fun i => congrFun h i
    simp only at h'
    refine Prod.ext (funext fun i => Subtype.ext ?_) ?_
    · by_cases hi : (i : ι) = A
      · obtain rfl : i = ⟨A, l.ne⟩ := Subtype.ext hi
        have := h' B; simpa using this
      · have := h' i; simpa [i.2, hi] using this
    · have := h' A; simpa [l.ne] using this
  · intro T h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_transversals] at h
    obtain ⟨⟨hr, hT⟩, hA⟩ := h
    have mem : ∀ i : {i // i ≠ B}, (if (i : ι) = A then T B else T i) ∉ X ∧
        (if (i : ι) = A then T B else T i) ∉ Y := by
      intro i
      split_ifs with h
      · refine ⟨fun hx => l.ne ?_, fun hy => hT A B (l.complete _ hA _ hy)⟩
        rw [← l.left.1 _ hx, hr]
      · refine ⟨fun hx => h ?_, fun hy => i.2 ?_⟩
        · rw [← l.left.1 _ hx, hr]
        · exact (hr i).symm.trans (l.right.1 _ hy)
    refine ⟨(fun i => ⟨if (i : ι) = A then T B else T i, mem i⟩, T A), ?_, ?_⟩
    · simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_transversals]
      refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩, hA⟩
      · rw [contractRow_eq_iff]
        by_cases h : (i : ι) = A
        · right; simp [h, hr]
        · left; simp [h, hr]
      · have := hij.1
        simp only at this
        split_ifs at this <;> exact hT _ _ this
      · simpa [hr] using l.ne.symm
    · funext i
      by_cases h : i = B
      · subst h; simp
      · by_cases h' : i = A
        · subst h'; simp [h]
        · simp [h, h']
  · rintro ⟨T, y⟩ -
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ B,
      ← mul_prod_erase univ (fun i : {i // i ≠ B} => w (T i)) (mem_univ ⟨A, l.ne⟩),
      ← mul_prod_erase univ (fun i : {i // i ≠ B} => w _) (mem_univ ⟨A, l.ne⟩)]
    simp only [dite_true, l.ne, dite_false, ite_true]
    have : ∏ i ∈ univ.erase (⟨A, l.ne⟩ : {i // i ≠ B}), w (T i) =
        ∏ i ∈ univ.erase (⟨A, l.ne⟩ : {i // i ≠ B}), w (if h : (i : ι) = B then (T ⟨A, l.ne⟩ : V)
          else if (i : ι) = A then y else (T ⟨i, h⟩ : V)) := by
      refine prod_congr rfl fun i hi => ?_
      have : (i : ι) ≠ A := fun h => (ne_of_mem_erase hi) (Subtype.ext h)
      simp [i.2, this]
    rw [this]
    ring

/-- The weight of the transversals of `G`, sorted by the use of the shores. -/
theorem total_link (w : V → ℝ) :
    total row G w =
      ∑ T ∈ transversals (contractRow row l.ne X Y) (contract row G l.ne X Y),
        (∏ i, w (T i)) * (if row (T ⟨A, l.ne⟩) = A then ∑ y ∈ Y, w y else ∑ x ∈ X, w x) +
      ∑ T ∈ transversals row G with T A ∉ X ∧ T B ∉ Y, ∏ i, w (T i) := by
  have h1 : total row G w =
      ∑ T ∈ transversals row G with T A ∈ X, ∏ i, w (T i) +
      (∑ T ∈ transversals row G with T A ∉ X ∧ T B ∈ Y, ∏ i, w (T i) +
      ∑ T ∈ transversals row G with T A ∉ X ∧ T B ∉ Y, ∏ i, w (T i)) := by
    rw [total, ← sum_filter_add_sum_filter_not _ (fun T => T A ∈ X)]
    congr 1
    rw [← sum_filter_add_sum_filter_not _ (fun T : ι → V => T B ∈ Y), filter_filter,
      filter_filter]
  rw [h1, sum_left hG l, sum_right hG l, ← add_assoc]
  congr 1
  rw [add_comm, ← sum_filter_add_sum_filter_not
    (transversals (contractRow row l.ne X Y) (contract row G l.ne X Y))
    (fun T => row (T ⟨A, l.ne⟩) = A) (fun T => (∏ i, w (T i)) *
      (if row (T ⟨A, l.ne⟩) = A then ∑ y ∈ Y, w y else ∑ x ∈ X, w x))]
  congr 1
  · exact sum_congr rfl fun T hT => by rw [ite_eq_left (mem_filter.1 hT).2]
  · exact sum_congr rfl fun T hT => by rw [ite_eq_right (mem_filter.1 hT).2]

theorem ncard_row_sdiff_left (hd : 0 < d) :
    #{x : {x // x ∉ X ∧ x ∉ Y} | row x = A} = d := by
  have h1 : #{x | row x = A} = 2 * d := by
    rw [← hG.size A, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have h2 : ({x : {x // x ∉ X ∧ x ∉ Y} | row x = A} : Finset _).map (Function.Embedding.subtype _) =
      ({x | row x = A} : Finset V) \ X := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, mem_sdiff]
    constructor
    · rintro ⟨y, h, h', rfl⟩; exact ⟨h', h.1⟩
    · rintro ⟨h, h'⟩
      exact ⟨x, ⟨h', fun hy => l.ne (h.symm.trans (l.right.1 x hy))⟩, h, rfl⟩
  rw [← card_map, h2, card_sdiff_of_subset (fun x hx => by simpa using l.left.1 x hx), h1, l.left.2]
  omega

theorem ncard_row_sdiff_right (hd : 0 < d) :
    #{x : {x // x ∉ X ∧ x ∉ Y} | row x = B} = d := by
  have h1 : #{x | row x = B} = 2 * d := by
    rw [← hG.size B, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have h2 : ({x : {x // x ∉ X ∧ x ∉ Y} | row x = B} : Finset _).map (Function.Embedding.subtype _) =
      ({x | row x = B} : Finset V) \ Y := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      Subtype.exists, mem_sdiff]
    constructor
    · rintro ⟨y, h, h', rfl⟩; exact ⟨h', h.2⟩
    · rintro ⟨h, h'⟩
      exact ⟨x, ⟨fun hy => l.ne ((l.left.1 x hy).symm.trans h), h'⟩, h, rfl⟩
  rw [← card_map, h2, card_sdiff_of_subset (fun x hx => by simpa using l.right.1 x hx), h1,
    l.right.2]
  omega

/-- The contracted system is a system. -/
theorem contract_isSystem (hd : 0 < d) :
    IsSystem (contractRow row l.ne X Y) d (contract row G l.ne X Y) where
  size i := by
    have h0 : {x | contractRow row l.ne X Y x = i} =
        ({x | row x = i ∨ (row x = B ∧ (i : ι) = A)} : Finset {x // x ∉ X ∧ x ∉ Y}) := by
      ext x; simp [contractRow_eq_iff]
    rw [h0, Set.ncard_coe_finset]
    by_cases h : (i : ι) = A
    · simp only [h, and_true]
      rw [filter_or, card_union_of_disjoint, ncard_row_sdiff_left hG l hd,
        ncard_row_sdiff_right hG l hd, two_mul]
      rw [disjoint_filter]
      exact fun x _ h1 h2 => l.ne (h1.symm.trans h2)
    · simp only [h, and_false, or_false]
      have h1 : #{x | row x = i} = 2 * d := by
        rw [← hG.size i, ← Set.ncard_coe_finset]; congr 1; ext; simp
      rw [← h1, ← card_map (Function.Embedding.subtype _)]
      congr 1
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
        Subtype.exists]
      constructor
      · rintro ⟨y, h, h', rfl⟩; exact h'
      · exact fun h' => ⟨x, ⟨fun hx => h (h'.symm.trans (l.left.1 x hx)),
          fun hx => i.2 (h'.symm.trans (l.right.1 x hx))⟩, h', rfl⟩
  rows x y h := h.2
  degree x := by
    refine le_trans ?_ (hG.degree x)
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨y, hy, rfl⟩
    exact hy.1

theorem prod_labels (w : V → ℝ) :
    ∏ x, w x = (∏ x : {x // x ∉ X ∧ x ∉ Y}, w x) * ((∏ x ∈ X, w x) * ∏ y ∈ Y, w y) := by
  have hXY : Disjoint X Y := by
    rw [disjoint_left]
    exact fun x hx hy => l.ne ((l.left.1 x hx).symm.trans (l.right.1 x hy))
  rw [← prod_union hXY, ← prod_mul_prod_compl (X ∪ Y), mul_comm]
  congr 1
  refine prod_subtype _ (fun x => ?_) _
  simp

/-- Contraction does not raise `C`. -/
theorem C_contract_le (hd : 0 < d) :
    C (contractRow row l.ne X Y) d (contract row G l.ne X Y) ≤ C row d G := by
  refine le_C row d G fun w hw => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hXp : 0 < ∑ x ∈ X, w x := sum_pos (fun x _ => hw x) (card_pos.1 (by rw [l.left.2]; exact hd))
  have hYp : 0 < ∑ y ∈ Y, w y := sum_pos (fun x _ => hw x) (card_pos.1 (by rw [l.right.2]; exact hd))
  set SX := ∑ x ∈ X, w x
  set SY := ∑ y ∈ Y, w y
  let f : {x // x ∉ X ∧ x ∉ Y} → ℝ := fun x =>
    if row x = A then SY else if row x = B then SX else 1
  let w' : {x // x ∉ X ∧ x ∉ Y} → ℝ := fun x => w x * f x
  have hf : ∀ x, 0 < f x := by intro x; simp only [f]; split_ifs <;> first | assumption | norm_num
  have hw' : ∀ x, 0 < w' x := fun x => mul_pos (hw _) (hf x)
  refine (C_le _ d _ hw').trans ?_
  -- the sums over the transversals
  have hsum : total (contractRow row l.ne X Y) (contract row G l.ne X Y) w' ≤ total row G w := by
    rw [total_link hG l w]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hw _).le)
    refine sum_congr rfl fun T hT => ?_
    have hr := (mem_transversals.1 hT).1
    rw [prod_mul_distrib]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ (⟨A, l.ne⟩ : {i // i ≠ B})), prod_eq_one, mul_one]
    · have := (contractRow_eq_iff l.ne _ _).1 (hr ⟨A, l.ne⟩)
      simp only [f]
      by_cases h : row (T ⟨A, l.ne⟩) = A
      · simp [h, SY]
      · have h' := (this.resolve_left h).1
        simp [h', l.ne.symm, SX]
    · intro i hi
      have hi' : (i : ι) ≠ A := fun h => (ne_of_mem_erase hi) (Subtype.ext h)
      have := ((contractRow_eq_iff l.ne _ _).1 (hr i)).resolve_right fun h => hi' h.2
      simp [f, this, hi', i.2]
  -- the geometric means
  have hprodf : ∏ x, f x = SY ^ d * SX ^ d := by
    have : ∀ x, f x = (if row x = A then SY else 1) * (if row x = B then SX else 1) := by
      intro x
      simp only [f]
      by_cases h : row x = A
      · simp [h, l.ne]
      · simp [h]
    simp_rw [this, prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const,
      ncard_row_sdiff_left hG l hd, ncard_row_sdiff_right hG l hd]
  have hgm : (d : ℝ) * geomMeans row d w ≤ geomMeans (contractRow row l.ne X Y) d w' := by
    rw [geomMeans_eq row d fun x => (hw x).le, geomMeans_eq _ d fun x => (hw' x).le]
    have hP : 0 ≤ ∏ x, w x := prod_nonneg fun x _ => (hw x).le
    have e : (d : ℝ) = ((d : ℝ) ^ (2 * d)) ^ (1 / (2 * d) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd'.le]
      push_cast
      rw [mul_one_div_cancel (by positivity), Real.rpow_one]
    nth_rw 1 [e]
    rw [← Real.mul_rpow (by positivity) hP]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [prod_mul_distrib, hprodf, prod_labels hG l w]
    have hX := pow_card_mul_prod_le X w fun x _ => (hw x).le
    have hY := pow_card_mul_prod_le Y w fun x _ => (hw x).le
    rw [l.left.2] at hX
    rw [l.right.2] at hY
    calc (d : ℝ) ^ (2 * d) * ((∏ x : {x // x ∉ X ∧ x ∉ Y}, w x) *
          ((∏ x ∈ X, w x) * ∏ y ∈ Y, w y))
        = (∏ x : {x // x ∉ X ∧ x ∉ Y}, w x) *
          (((d : ℝ) ^ d * ∏ y ∈ Y, w y) * ((d : ℝ) ^ d * ∏ x ∈ X, w x)) := by ring
      _ ≤ (∏ x : {x // x ∉ X ∧ x ∉ Y}, w x) * (SY ^ d * SX ^ d) := by
        have h0 : 0 ≤ ∏ x : {x // x ∉ X ∧ x ∉ Y}, w x := prod_nonneg fun x _ => (hw _).le
        have h1 : 0 ≤ ∏ x ∈ X, w x := prod_nonneg fun x _ => (hw _).le
        gcongr
  have hcard : Fintype.card ι = Fintype.card {i // i ≠ B} + 1 := by
    rw [← Fintype.card_congr (Equiv.optionSubtypeNe B), Fintype.card_option]
  rw [Z_eq, Z_eq, hcard, pow_succ, div_div, div_div, mul_assoc]
  have h0 := geomMeans_pos row d hw
  exact div_le_div₀ (total_nonneg _ _ fun x => (hw x).le) hsum (by positivity)
    (mul_le_mul_of_nonneg_left hgm (by positivity))

/-- Contraction does not lower `C`. -/
theorem C_le_contract (hd : 0 < d) :
    C row d G ≤ C (contractRow row l.ne X Y) d (contract row G l.ne X Y) := by
  refine le_C _ d _ fun w' hw' => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- weight `1` on the shores and `ε w'` on the other labels of the two rows
  let W : ℝ → V → ℝ := fun ε x => if h : x ∉ X ∧ x ∉ Y then
    (if row x = A ∨ row x = B then ε else 1) * w' ⟨x, h⟩ else 1
  have hW : ∀ ε, 0 < ε → ∀ x, 0 < W ε x := by
    intro ε hε x
    simp only [W]
    split_ifs
    · exact mul_pos hε (hw' _)
    · exact mul_pos one_pos (hw' _)
    · exact one_pos
  have hWsub : ∀ ε (x : {x // x ∉ X ∧ x ∉ Y}),
      W ε x = (if row x = A ∨ row x = B then ε else 1) * w' x := fun ε x => by simp [W, x.2]
  set S := total (contractRow row l.ne X Y) (contract row G l.ne X Y) w'
  set D := ∑ T ∈ transversals row G with T A ∉ X ∧ T B ∉ Y, ∏ i, W 1 (T i)
  have hD : 0 ≤ D := sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hW 1 one_pos _).le
  have hSX : ∀ ε, ∑ x ∈ X, W ε x = d := fun ε => by
    rw [← l.left.2, card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun x hx => by simp [W, hx]
  have hSY : ∀ ε, ∑ x ∈ Y, W ε x = d := fun ε => by
    rw [← l.right.2, card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun x hx => by simp [W, hx]
  have htotal : ∀ ε, total row G (W ε) = ε * d * S + ε ^ 2 * D := by
    intro ε
    rw [total_link hG l, hSX, hSY]
    congr 1
    · simp only [ite_self, S, total, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      have hr := (mem_transversals.1 hT).1
      simp_rw [hWsub, prod_mul_distrib]
      rw [← mul_prod_erase univ _ (mem_univ (⟨A, l.ne⟩ : {i // i ≠ B})), prod_eq_one]
      · have := (contractRow_eq_iff l.ne _ _).1 (hr ⟨A, l.ne⟩)
        rw [ite_eq_left (this.imp id And.left)]
        ring
      · intro i hi
        have hi' : (i : ι) ≠ A := fun h => (ne_of_mem_erase hi) (Subtype.ext h)
        have := ((contractRow_eq_iff l.ne _ _).1 (hr i)).resolve_right fun h => hi' h.2
        rw [ite_eq_right (by rw [this]; exact not_or.2 ⟨hi', i.2⟩)]
    · simp only [D, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hT, hA, hB⟩ := mem_filter.1 hT
      have hr := (mem_transversals.1 hT).1
      have : ∀ i, W ε (T i) = (if i = A then ε else 1) * (if i = B then ε else 1) * W 1 (T i) := by
        intro i
        by_cases h : T i ∉ X ∧ T i ∉ Y
        · simp only [W, h, not_false_eq_true, and_self, dite_true, hr, ite_self, one_mul]
          by_cases h1 : i = A
          · simp [h1, l.ne]
          · simp [h1]
        · have h1 : i ≠ A := by
            rintro rfl
            exact h ⟨hA, fun hy => l.ne ((hr _).symm.trans (l.right.1 _ hy))⟩
          have h2 : i ≠ B := by
            rintro rfl
            exact h ⟨fun hx => l.ne ((l.left.1 _ hx).symm.trans (hr _)), hB⟩
          simp [W, h, h1, h2]
      simp_rw [this, prod_mul_distrib, prod_ite_eq' univ, ite_eq_left (mem_univ _)]
      ring
  have hgm : ∀ ε, 0 < ε → geomMeans row d (W ε) = ε * geomMeans (contractRow row l.ne X Y) d w' := by
    intro ε hε
    rw [geomMeans_eq row d fun x => (hW ε hε x).le, geomMeans_eq _ d fun x => (hw' x).le,
      prod_labels hG l]
    have h1 : ∏ x ∈ X, W ε x = 1 := prod_eq_one fun x hx => by simp [W, hx]
    have h2 : ∏ x ∈ Y, W ε x = 1 := prod_eq_one fun x hx => by simp [W, hx]
    have h3 : ∏ x : {x // x ∉ X ∧ x ∉ Y}, (if row x = A ∨ row x = B then ε else 1) =
        ε ^ (2 * d) := by
      rw [prod_ite, prod_const_one, mul_one, prod_const, filter_or, card_union_of_disjoint,
        ncard_row_sdiff_left hG l hd, ncard_row_sdiff_right hG l hd, two_mul]
      rw [disjoint_filter]
      exact fun x _ h1 h2 => l.ne (h1.symm.trans h2)
    simp_rw [hWsub]
    rw [h1, h2, one_mul, mul_one, prod_mul_distrib, h3,
      Real.mul_rpow (by positivity) (prod_nonneg fun x _ => (hw' x).le)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    push_cast
    rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have hcard : Fintype.card ι = Fintype.card {i // i ≠ B} + 1 := by
    rw [← Fintype.card_congr (Equiv.optionSubtypeNe B), Fintype.card_option]
  have hM := geomMeans_pos (contractRow row l.ne X Y) d hw'
  set M := geomMeans (contractRow row l.ne X Y) d w'
  set E := D / ((d : ℝ) ^ Fintype.card ι * M)
  have hE : 0 ≤ E := by positivity
  have key : ∀ ε, 0 < ε → C row d G ≤
      Z (contractRow row l.ne X Y) d (contract row G l.ne X Y) w' / M + ε * E := by
    intro ε hε
    refine (C_le row d G (hW ε hε)).trans (le_of_eq ?_)
    rw [Z_eq, Z_eq, htotal, hgm ε hε, show E = D / ((d : ℝ) ^ Fintype.card ι * M) from rfl, hcard,
      pow_succ, show total (contractRow row l.ne X Y) (contract row G l.ne X Y) w' = S from rfl]
    field_simp
    ring
  refine le_of_forall_pos_le_add fun η hη => ?_
  refine (key (η / (E + 1)) (by positivity)).trans ?_
  have : η / (E + 1) * E ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end

/-- **Lemma 0.** -/
theorem lemmaZero : LemmaZero := by
  intro ι V _ _ row d G A B X Y hd hG l
  exact ⟨contract_isSystem hG l hd, le_antisymm (C_le_contract hG l hd) (C_contract_le hG l hd)⟩

end Uncontract
