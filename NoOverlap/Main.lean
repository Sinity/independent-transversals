module

public import NoOverlap.Count
public import NoOverlap.Heavy

@[expose] public section

/-!
# Labels whose neighbours in different rows are adjacent

The count of a graph is the count of a system (`cnt_eq_total`). Its resources are the colours of the
wide labels, and one more resource for each pair of rows. The latter has slots of masses `s` and `t`
with `s * t = μ`, where `μ` is the mass of the conflicts between labels of the two rows that are not
wide. If `μ > 1`, it is a heavy pair, with `s = t = √μ`. The bound of `Heavy` gives the theorem.
-/

noncomputable section
open Classical Finset
namespace NoOverlap

-- `cnt_row` and `cnt_erase` use the classical decidable equality of the resources.
attribute [-instance] instDecidableEqSum

/-! ## The slots of a pair of rows -/

/-- The slot of a row with mass `u`, where the other row has mass `v` and the conflicts `μ`. -/
def pairSlot (μ u v : ℝ) : ℝ := if 1 < μ then √μ else min 1 u * √(μ / (min 1 u * min 1 v))

section
variable {μ u v : ℝ}

theorem pairSlot_nonneg (hu : 0 ≤ u) : 0 ≤ pairSlot μ u v := by
  unfold pairSlot
  split_ifs
  exacts [Real.sqrt_nonneg _, mul_nonneg (le_min zero_le_one hu) (Real.sqrt_nonneg _)]

theorem le_min_mul_min (h1 : μ ≤ 1) (hu : μ ≤ u) (hv : μ ≤ v) (huv : μ ≤ u * v) :
    μ ≤ min 1 u * min 1 v := by
  rcases min_choice 1 u with h | h <;> rcases min_choice 1 v with h' | h' <;> rw [h, h'] <;>
    linarith

theorem pairSlot_le (h0 : 0 ≤ μ) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : μ ≤ u) (hv : μ ≤ v)
    (huv : μ ≤ u * v) : pairSlot μ u v ≤ u ∧ (¬1 < μ → pairSlot μ u v ≤ 1) := by
  unfold pairSlot
  split_ifs with h
  · refine ⟨le_trans ?_ hu, fun h' => absurd h h'⟩
    rw [Real.sqrt_le_left h0]
    nlinarith
  · have h1 : √(μ / (min 1 u * min 1 v)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact div_le_one_of_le₀ (le_min_mul_min (not_lt.mp h) hu hv huv)
        (mul_nonneg (le_min zero_le_one u0) (le_min zero_le_one v0))
    have h2 := mul_le_mul_of_nonneg_left h1 (le_min zero_le_one u0)
    rw [mul_one] at h2
    exact ⟨h2.trans (min_le_right _ _), fun _ => h2.trans (min_le_left _ _)⟩

theorem pairSlot_mul (h0 : 0 ≤ μ) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : μ ≤ u) (hv : μ ≤ v)
    (huv : μ ≤ u * v) : pairSlot μ u v * pairSlot μ v u = μ := by
  unfold pairSlot
  split_ifs with h
  · exact Real.mul_self_sqrt h0
  · have h1 := le_min_mul_min (not_lt.mp h) hu hv huv
    have h2 : 0 ≤ min 1 u * min 1 v :=
      mul_nonneg (le_min zero_le_one u0) (le_min zero_le_one v0)
    rw [mul_comm (min 1 v) (min 1 u), mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg h0 h2)]
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3] at h1 ⊢
      rw [zero_mul]
      exact le_antisymm h0 h1
    · exact mul_div_cancel₀ _ h3.ne'

theorem pairSlot_zero : pairSlot 0 u v = 0 := by simp [pairSlot]

end

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

/-! ## Numbers of labels and edges -/

/-- The number of labels of row `i` that are not wide and have a neighbour in row `k`. -/
def narrow (G : SimpleGraph (Σ r, L r)) (i k : R) : ℝ :=
  ∑ a : L i, if ¬Wide G ⟨i, a⟩ ∧ ∃ b, Cross G ⟨i, a⟩ ⟨k, b⟩ then 1 else 0

omit [Fintype R] in
theorem wide_nonneg (i : R) (c : Set (Σ r, L r)) : 0 ≤ wide G i c :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype R] in
theorem narrow_nonneg (i k : R) : 0 ≤ narrow G i k :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype R] in
theorem edges_nonneg (i k : R) : 0 ≤ edges G i k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [Fintype R] in
theorem edges_self (i : R) : edges G i i = 0 :=
  sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => h.2.1 rfl

omit [Fintype R] in
theorem edges_symm (hG : Closed G) (i k : R) : edges G i k = edges G k i := by
  unfold edges
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  congr 1
  rw [eq_iff_iff]
  exact ⟨fun h => ⟨fun h' => h.1 (h'.cross hG h.2.symm), h.2.symm⟩,
    fun h => ⟨fun h' => h.1 (h'.cross hG h.2.symm), h.2.symm⟩⟩

omit [Fintype R] in
theorem edges_le_mul (hG : Closed G) (i k : R) : edges G i k ≤ narrow G i k * narrow G k i := by
  unfold edges narrow
  rw [sum_mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases h : ¬Wide G ⟨i, a⟩ ∧ Cross G ⟨i, a⟩ ⟨k, b⟩
  · have h' : ¬Wide G ⟨k, b⟩ := fun h' => h.1 (h'.cross hG h.2.symm)
    rw [ite_eq_left h, ite_eq_left ⟨h.1, b, h.2⟩, ite_eq_left ⟨h', a, h.2.symm⟩, one_mul]
  · rw [ite_eq_right h]
    exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

/-- The maximum degree, for neighbours in other rows. -/
def DegreeLe (G : SimpleGraph (Σ r, L r)) (d : ℕ) : Prop :=
  ∀ v, (univ.filter fun u => Cross G v u).card ≤ d

theorem edges_le (hdeg : DegreeLe G d) (i k : R) : edges G i k ≤ d * narrow G i k := by
  unfold edges narrow
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases h : ¬Wide G ⟨i, a⟩ ∧ ∃ b, Cross G ⟨i, a⟩ ⟨k, b⟩
  · rw [ite_eq_left h, mul_one]
    have h1 : (univ.filter fun b : L k => Cross G ⟨i, a⟩ ⟨k, b⟩).card ≤ d := by
      refine (card_le_card_of_injOn (fun b => (⟨k, b⟩ : Σ r, L r)) (fun b hb => ?_)
        fun b _ b' _ h => ?_).trans (hdeg ⟨i, a⟩)
      · have := (mem_filter.mp (mem_coe.mp hb)).2
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, this⟩)
      · simpa using h
    have h2 : ∑ b : L k, (if ¬Wide G ⟨i, a⟩ ∧ Cross G ⟨i, a⟩ ⟨k, b⟩ then (1 : ℝ) else 0) =
        (univ.filter fun b : L k => Cross G ⟨i, a⟩ ⟨k, b⟩).card := by
      simp [h.1]
    rw [h2]
    exact_mod_cast h1
  · rw [ite_eq_right h, mul_zero]
    refine (sum_eq_zero fun b _ => ite_eq_right fun h' => h ⟨h'.1, b, h'.2⟩).le

/-- The labels of a row, by their kinds. -/
theorem sum_narrow_le (rows : ∀ r, Fintype.card (L r) = 2 * d) (i : R) :
    ∑ k, narrow G i k ≤ 2 * d - ∑ c, wide G i c := by
  have h := sum_wide G univ i fun _ => 1
  simp only [mul_one, mem_univ, ite_true] at h
  have hc : (2 * d : ℝ) = ∑ _a : L i, 1 := by
    rw [sum_const, card_univ, rows i]
    simp
  rw [h, hc, ← sum_sub_distrib]
  unfold narrow
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : Wide G ⟨i, a⟩
  · simp [ha]
  · simp only [ha, not_false_eq_true, true_and, ite_false, sub_zero]
    by_cases h0 : ∃ k, ∃ b, Cross G ⟨i, a⟩ ⟨k, b⟩
    · obtain ⟨k, b, hb⟩ := h0
      rw [sum_eq_single k (fun l _ hl => ite_eq_right fun h' => ?_) (by simp)]
      · split_ifs <;> norm_num
      · obtain ⟨b', hb'⟩ := h'
        exact hl (row_eq ha hb' hb)
    · push Not at h0
      rw [sum_eq_zero fun k _ => ite_eq_right fun h' => ?_]
      · norm_num
      · obtain ⟨b, hb⟩ := h'
        exact h0 k b hb

/-- Seen from a wide label, the other labels of its colour are neighbours. -/
theorem sum_wide_le (hG : Closed G) (hdeg : DegreeLe G d) {i : R} {c : Set (Σ r, L r)}
    (h : 0 < wide G i c) : ∑ k, wide G k c ≤ d + wide G i c := by
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  have ha : Wide G ⟨i, a⟩ ∧ color G ⟨i, a⟩ = c := by
    by_contra h'
    exact ha (ite_eq_right h')
  have h1 : ∑ k ∈ univ.erase i, wide G k c ≤ ∑ k, ∑ b : L k,
      if Cross G ⟨i, a⟩ ⟨k, b⟩ then 1 else 0 := by
    refine (sum_le_sum fun k hk => sum_le_sum fun b _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) fun k _ _ =>
        sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    by_cases hb : Wide G ⟨k, b⟩ ∧ color G ⟨k, b⟩ = c
    · rw [ite_eq_left hb, ite_eq_left ((cross_iff hG ha.1 (ne_of_mem_erase hk).symm).mpr
        ⟨hb.1, hb.2.trans ha.2.symm⟩)]
    · rw [ite_eq_right hb]
      split_ifs <;> norm_num
  have h2 : ∑ k, ∑ b : L k, (if Cross G ⟨i, a⟩ ⟨k, b⟩ then (1 : ℝ) else 0) ≤ d := by
    rw [← Fintype.sum_sigma' fun k (b : L k) => if Cross G ⟨i, a⟩ ⟨k, b⟩ then (1 : ℝ) else 0,
      sum_boole]
    exact_mod_cast hdeg ⟨i, a⟩
  rw [← add_sum_erase _ _ (mem_univ i)]
  linarith

/-! ## The system of a graph -/

/-- The mass of the conflicts between two rows. -/
def mass (G : SimpleGraph (Σ r, L r)) (d : ℕ) (i k : R) : ℝ := edges G i k / d ^ 2

/-- The slot of row `i` in the resource of the rows `i` and `k`. -/
def link (G : SimpleGraph (Σ r, L r)) (d : ℕ) (i k : R) : ℝ :=
  pairSlot (mass G d i k) (narrow G i k / d) (narrow G k i / d)

/-- The slots: colours of wide labels, and pairs of rows. -/
def slots (G : SimpleGraph (Σ r, L r)) (d : ℕ) (i : R) : Set (Σ r, L r) ⊕ Sym2 R → ℝ
  | Sum.inl c => wide G i c / d
  | Sum.inr e => ∑ k, if s(i, k) = e then link G d i k else 0

/-- The private masses. -/
def rest (G : SimpleGraph (Σ r, L r)) (d : ℕ) (i : R) : ℝ :=
  2 - ∑ c, wide G i c / d - ∑ k, link G d i k

section
variable (hG : Closed G) (hd : 0 < d) (hdeg : DegreeLe G d)
include hG hd hdeg

theorem mass_bounds (i k : R) : 0 ≤ mass G d i k ∧ mass G d i k ≤ narrow G i k / d ∧
    mass G d i k ≤ narrow G k i / d ∧ mass G d i k ≤ narrow G i k / d * (narrow G k i / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ i k, mass G d i k ≤ narrow G i k / d := fun i k => by
    rw [mass, div_le_div_iff₀ (by positivity) hd']
    nlinarith [edges_le hdeg i k]
  refine ⟨div_nonneg (edges_nonneg i k) (by positivity), h i k, ?_, ?_⟩
  · have := h k i
    rwa [mass, edges_symm hG k i] at this
  · rw [mass, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right (edges_le_mul hG i k) (by positivity)

omit [Fintype R] hd hdeg in
theorem mass_symm (i k : R) : mass G d i k = mass G d k i := by
  rw [mass, mass, edges_symm hG]

omit [Fintype R] hG hd hdeg in
theorem link_nonneg (i k : R) : 0 ≤ link G d i k :=
  pairSlot_nonneg (div_nonneg (narrow_nonneg _ _) (Nat.cast_nonneg _))

theorem link_le (i k : R) :
    link G d i k ≤ narrow G i k / d ∧ (¬1 < mass G d i k → link G d i k ≤ 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := mass_bounds hG hd hdeg i k
  exact pairSlot_le h0 (h0.trans h1) (h0.trans h2) h1 h2 h3

theorem link_mul (i k : R) : link G d i k * link G d k i = mass G d i k := by
  obtain ⟨h0, h1, h2, h3⟩ := mass_bounds hG hd hdeg i k
  rw [link, link, mass_symm hG k i]
  exact pairSlot_mul h0 (h0.trans h1) (h0.trans h2) h1 h2 h3

omit [Fintype R] hG hd hdeg in
theorem link_self (i : R) : link G d i i = 0 := by
  rw [link, mass, edges_self, zero_div, pairSlot_zero]

omit hG hd hdeg in
theorem slots_left (i k : R) : slots G d i (Sum.inr s(i, k)) = link G d i k := by
  simp only [slots, Sym2.congr_right]
  rw [sum_ite_eq', ite_eq_left (mem_univ k)]

omit hG hd hdeg in
theorem slots_right (i k : R) : slots G d k (Sum.inr s(i, k)) = link G d k i := by
  rw [Sym2.eq_swap, slots_left]

omit hG hd hdeg in
theorem slots_other {i k l : R} (hi : l ≠ i) (hk : l ≠ k) :
    slots G d l (Sum.inr s(i, k)) = 0 := by
  refine sum_eq_zero fun q _ => ite_eq_right fun h => ?_
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [hi h1, hk h1]

omit hG hd hdeg in
theorem sum_pairs (i : R) (g : Sym2 R → ℝ) :
    ∑ e, slots G d i (Sum.inr e) * g e = ∑ k, link G d i k * g s(i, k) := by
  simp only [slots, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

omit hG hd hdeg in
theorem rest_add (i : R) : rest G d i + ∑ j, slots G d i j = 2 := by
  have h := sum_pairs (G := G) (d := d) i fun _ => 1
  simp only [mul_one] at h
  rw [Fintype.sum_sum_type, h]
  simp only [slots, rest]
  ring

omit hG hd hdeg in
theorem slots_nonneg (i : R) (j : Set (Σ r, L r) ⊕ Sym2 R) : 0 ≤ slots G d i j := by
  rcases j with c | e
  · exact div_nonneg (wide_nonneg i c) (Nat.cast_nonneg _)
  · refine sum_nonneg fun k _ => ?_
    split_ifs
    exacts [link_nonneg i k, le_rfl]

theorem le_rest (rows : ∀ r, Fintype.card (L r) = 2 * d) (i k : R) :
    0 ≤ narrow G i k / d - link G d i k ∧ narrow G i k / d - link G d i k ≤ rest G d i := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : ∀ k, 0 ≤ narrow G i k / d - link G d i k := fun k =>
    sub_nonneg.mpr (link_le hG hd hdeg i k).1
  refine ⟨h0 k, (single_le_sum (fun k _ => h0 k) (mem_univ k)).trans ?_⟩
  have h1 := div_le_div_of_nonneg_right (sum_narrow_le (G := G) rows i) hd'.le
  rw [sub_div, mul_div_cancel_right₀ _ hd'.ne'] at h1
  rw [sum_sub_distrib, ← sum_div, rest, ← sum_div]
  linarith

/-! ## The count of the graph is the count of the system -/

theorem cnt_eq_total (rows : ∀ r, Fintype.card (L r) = 2 * d) (n : ℕ) : ∀ (S : Finset R)
    (U : Finset (Set (Σ r, L r))), S.card = n →
      cnt (slots G d) (rest G d) S (U.disjSum univ) = total G d S U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S U hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [cnt_empty, total_empty hd rows]
  have lt1 : (S.erase i).card < n := hS ▸ card_erase_lt_of_mem hi
  have ih1 : ∀ U, cnt (slots G d) (rest G d) (S.erase i) (U.disjSum univ) =
      total G d (S.erase i) U := fun U => ih _ lt1 _ U rfl
  -- the resource of the rows `i` and `k`
  have pair : ∀ k, link G d i k *
      cnt (slots G d) (rest G d) (S.erase i) ((U.disjSum univ).erase (Sum.inr s(i, k))) =
        link G d i k * total G d (S.erase i) U -
          if k ∈ S.erase i then mass G d i k * total G d ((S.erase i).erase k) U else 0 := by
    intro k
    have hT : Sum.inr s(i, k) ∈ U.disjSum (univ : Finset (Sym2 R)) := by simp
    by_cases hk : k ∈ S.erase i
    · have h1 := RegularPieces.m_col (w := slots G d) (α := rest G d) (β := fun _ => 1)
        (S.erase i) hT
      rw [one_mul, sum_eq_single_of_mem k hk fun l hl hlk => by
        rw [slots_other (ne_of_mem_erase hl) hlk, zero_mul], slots_right] at h1
      have h2 : cnt (slots G d) (rest G d) ((S.erase i).erase k)
          ((U.disjSum univ).erase (Sum.inr s(i, k))) = total G d ((S.erase i).erase k) U := by
        rw [cnt_erase (fun l hl => slots_other (ne_of_mem_erase (mem_of_mem_erase hl))
          (ne_of_mem_erase hl)) hT]
        exact ih _ ((card_erase_lt_of_mem hk).trans lt1) _ U rfl
      have h3 := ih1 U
      unfold cnt at h2 h3 ⊢
      rw [h2, h3] at h1
      rw [ite_eq_left hk, h1, ← link_mul hG hd hdeg i k]
      ring
    · rw [ite_eq_right hk, sub_zero, cnt_erase (fun l hl => slots_other (ne_of_mem_erase hl)
        fun h : _ = k => hk (h ▸ hl)) hT, ih1]
  rw [cnt_row hi, sum_disjSum, ih1, total_row hG hd rows hi]
  have h1 : ∑ c ∈ U, slots G d i (Sum.inl c) *
      cnt (slots G d) (rest G d) (S.erase i) ((U.disjSum univ).erase (Sum.inl c)) =
        ∑ c ∈ U, wide G i c / d * total G d (S.erase i) (U.erase c) :=
    sum_congr rfl fun c _ => by rw [erase_disjSum, ih1]; rfl
  rw [h1, sum_pairs i fun e =>
    cnt (slots G d) (rest G d) (S.erase i) ((U.disjSum univ).erase (Sum.inr e))]
  simp only [pair]
  rw [sum_sub_distrib, ← sum_mul, sum_ite_mem, univ_inter, rest]
  simp only [mass]
  ring

/-! ## Heavy pairs -/

/-- A row belongs to at most one heavy pair. -/
theorem heavy_unique (rows : ∀ r, Fintype.card (L r) = 2 * d) {i k l : R} (h1 : 1 < mass G d i k)
    (h2 : 1 < mass G d i l) : k = l := by
  by_contra hkl
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have b1 := h1.trans_le (mass_bounds hG hd hdeg i k).2.1
  have b2 := h2.trans_le (mass_bounds hG hd hdeg i l).2.1
  rw [lt_div_iff₀ hd', one_mul] at b1 b2
  have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ {k, l}) fun q _ _ =>
    narrow_nonneg (G := G) i q
  rw [sum_pair hkl] at h3
  have h4 := sum_narrow_le (G := G) rows i
  have h5 : 0 ≤ ∑ c, wide G i c := sum_nonneg fun c _ => wide_nonneg i c
  linarith

theorem two_le_total [Nonempty R] (rows : ∀ r, Fintype.card (L r) = 2 * d) :
    2 ≤ total G d univ univ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let H : Finset (Set (Σ r, L r) ⊕ Sym2 R) :=
    univ.filter fun j => ∃ i k, j = Sum.inr s(i, k) ∧ 1 < mass G d i k
  have ex : ∀ j, ∃ p : R × R, j ∈ H → j = Sum.inr s(p.1, p.2) ∧ 1 < mass G d p.1 p.2 := by
    intro j
    by_cases hj : j ∈ H
    · obtain ⟨i, k, h⟩ := (mem_filter.mp hj).2
      exact ⟨(i, k), fun _ => h⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hj⟩
  choose e he using ex
  have r0 : ∀ i, 0 ≤ rest G d i := fun i =>
    (le_rest hG hd hdeg rows i i).1.trans (le_rest hG hd hdeg rows i i).2
  have heavy : ∀ i k, 1 < mass G d i k → link G d i k = √(mass G d i k) := fun i k h =>
    ite_eq_left h
  have priv : ∀ i k, 1 < mass G d i k → mass G d i k - √(mass G d i k) ≤ rest G d i := by
    intro i k h
    have h1 := (le_rest hG hd hdeg rows i k).2
    rw [heavy i k h] at h1
    linarith [(mass_bounds hG hd hdeg i k).2.1]
  have sym := mass_symm (d := d) hG
  have hne : ∀ i k, 1 < mass G d i k → i ≠ k := by
    rintro i k h rfl
    rw [mass, edges_self, zero_div] at h
    linarith
  have sys : HeavySys univ H (slots G d) (rest G d) (fun _ => 0)
      (fun j => mass G d (e j).1 (e j).2) (fun j => (e j).1) fun j => (e j).2 := by
    refine ⟨slots_nonneg, fun _ => le_rfl, r0, fun i _ => ?_, ?_, fun _ _ => mem_univ _,
      fun _ _ => mem_univ _, fun j hj => hne _ _ (he j hj).2, fun j hj => (he j hj).2, ?_, ?_, ?_,
      fun j hj => priv _ _ (he j hj).2, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · rw [rest_add, sub_zero]
    · rintro (c | q) hj i _ hpos
      · have h1 : 0 < wide G i c := by
          by_contra h
          have : wide G i c = 0 := le_antisymm (not_lt.mp h) (wide_nonneg i c)
          simp only [slots, this, zero_div] at hpos
          exact lt_irrefl _ hpos
        have h2 := div_le_div_of_nonneg_right (sum_wide_le hG hdeg h1) hd'.le
        rw [add_div, div_self hd'.ne', sum_div] at h2
        exact h2
      · obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
        obtain ⟨rfl, hl⟩ : s(i, k) = q ∧ link G d i k ≠ 0 := by
          by_cases h : s(i, k) = q
          · exact ⟨h, by rwa [ite_eq_left h] at hk⟩
          · exact absurd (ite_eq_right h) hk
        have hik : i ≠ k := by
          rintro rfl
          exact hl (link_self i)
        have light : ¬1 < mass G d i k := fun h =>
          hj (mem_filter.mpr ⟨mem_univ _, i, k, rfl, h⟩)
        refine pair_col (S := univ) (f := fun p => slots G d p (Sum.inr s(i, k)))
          (mem_univ i) (mem_univ k) hik
          (fun l _ h1 h2 => slots_other h1 h2) ?_ ?_ i (mem_univ i) hpos
        · simp only [slots_left]
          exact (link_le hG hd hdeg i k).2 light
        · simp only [slots_right]
          exact (link_le hG hd hdeg k i).2 (by rwa [sym])
    · intro j hj
      obtain ⟨h1, h2⟩ := he j hj
      have h3 := slots_left (G := G) (d := d) (e j).1 (e j).2
      rw [← h1] at h3
      rw [h3, heavy _ _ h2]
    · intro j hj
      obtain ⟨h1, h2⟩ := he j hj
      have h3 := slots_right (G := G) (d := d) (e j).1 (e j).2
      rw [← h1] at h3
      rw [h3, heavy _ _ (by rwa [sym]), sym]
    · intro j hj i _ h1 h2
      rw [(he j hj).1]
      exact slots_other h1 h2
    · intro j hj
      rw [sym]
      exact priv _ _ (by rw [sym]; exact (he j hj).2)
    · intro j hj l hl hjl
      obtain ⟨j1, j2⟩ := he j hj
      obtain ⟨l1, l2⟩ := he l hl
      have uniq := @heavy_unique _ _ _ _ G d hG hd hdeg rows
      have j3 : 1 < mass G d (e j).2 (e j).1 := by rwa [sym]
      have l3 : 1 < mass G d (e l).2 (e l).1 := by rwa [sym]
      refine ⟨fun h => hjl ?_, fun h => hjl ?_, fun h => hjl ?_, fun h => hjl ?_⟩
      · have h' : (e j).2 = (e l).2 := uniq (by rw [← h]; exact j2) l2
        rw [j1, l1, h, h']
      · have h' : (e j).2 = (e l).1 := uniq (by rw [← h]; exact j2) l3
        rw [j1, l1, h, h', Sym2.eq_swap]
      · have h' : (e j).1 = (e l).2 := uniq (by rw [← h]; exact j3) l2
        rw [j1, l1, h, h', Sym2.eq_swap]
      · have h' : (e j).1 = (e l).1 := uniq (by rw [← h]; exact j3) l3
        rw [j1, l1, h, h']
  have h := HeavySys.max_le_cnt _ H univ _ _ _ rfl univ_nonempty sys
  rw [sum_const_zero, sub_zero, ← univ_disjSum_univ,
    cnt_eq_total hG hd hdeg rows _ univ univ rfl] at h
  exact (le_max_right _ _).trans h

end

/-- **Theorem.** At least `2 * d ^ n` independent transversals. -/
theorem count_bound [Nonempty R] (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (closed : ∀ u v w : Σ r, L r, u.1 ≠ v.1 → w.1 ≠ v.1 → u.1 ≠ w.1 → G.Adj v u → G.Adj v w →
      G.Adj u w) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero, mul_zero]
    exact Nat.zero_le _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hG : Closed G := fun u v w h1 h2 h => ⟨h, closed u v w h1.1.symm h2.1.symm h h1.2 h2.2⟩
  have hdeg : DegreeLe G d := by
    intro v
    refine le_trans (le_of_eq ?_) (degree v)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    rw [mem_coe, mem_filter]
    exact ⟨fun h => ⟨h.2.1.symm, h.2.2⟩, fun h => ⟨mem_univ _, h.1.symm, h.2⟩⟩
  have h := two_le_total hG hd hdeg rows
  have h1 : num G univ univ =
      ({x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard : ℝ) := by
    rw [num, sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext x
    simp [Good, Cross]
  rw [total, h1, card_univ, mul_pow, mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ (by positivity)] at h
  exact_mod_cast h

end NoOverlap
