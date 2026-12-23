module

public import ConstantTen.Upper

@[expose] public section

/-! # Counting agreements with a member of the family -/

namespace ConstantTen

open Finset Function Nat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {X₀ : ι → κ} {F : Finset (ι → κ)}

noncomputable section

/-- The number of pairs of a set of `r` rows and a member of `F` that agrees there with `X₀`. -/
def agree (F : Finset (ι → κ)) (X₀ : ι → κ) (r : ℕ) : ℝ :=
  ∑ D ∈ powersetCard r univ, (#(ext F X₀ D) : ℝ)

theorem sum_erase_rows (g : Finset ι → ℝ) (r : ℕ) :
    ∑ D ∈ powersetCard (r + 1) (univ : Finset ι), ∑ i ∈ D, g (D.erase i) =
      (Fintype.card ι - r) * ∑ E ∈ powersetCard r (univ : Finset ι), g E := by
  have h1 : ∑ D ∈ powersetCard (r + 1) (univ : Finset ι), ∑ i ∈ D, g (D.erase i) =
      ∑ E ∈ powersetCard r (univ : Finset ι), ∑ _i ∈ Eᶜ, g E := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun a _ ↦ ⟨a.1.erase a.2, a.2⟩) (fun b _ ↦ ⟨insert b.2 b.1, b.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨D, i⟩ h
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at h
      simp [mem_powersetCard, card_erase_of_mem h.2, h.1]
    · rintro ⟨E, i⟩ h
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h
      simp [mem_powersetCard, card_insert_of_notMem h.2, h.1]
    · rintro ⟨D, i⟩ h
      simp only [mem_sigma] at h
      simp [insert_erase h.2]
    · rintro ⟨E, i⟩ h
      simp only [mem_sigma, mem_compl] at h
      simp [erase_insert h.2]
    · intros; rfl
  rw [h1, mul_sum]
  refine sum_congr rfl fun E hE ↦ ?_
  have hc := (mem_powersetCard.1 hE).2
  have : r ≤ Fintype.card ι := hc ▸ card_le_univ E
  rw [sum_const, card_compl, hc, nsmul_eq_mul, Nat.cast_sub this]

omit [Fintype κ] in
theorem agree_of_rule {a c : ℝ} {r : ℕ}
    (hr : ∀ D : Finset ι, #D = r + 1 →
      a * d * #(ext F X₀ D) ≤ c * ∑ i ∈ D, (#(ext F X₀ (D.erase i)) : ℝ)) :
    a * d * agree F X₀ (r + 1) ≤ c * ((Fintype.card ι - r) * agree F X₀ r) := by
  unfold agree
  rw [← sum_erase_rows, mul_sum, mul_sum]
  exact sum_le_sum fun D hD ↦ hr D (mem_powersetCard.1 hD).2

/-- A telescoping product. -/
theorem phase (a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (p q T : ℕ) (hT : T ≤ q)
    (hs : ∀ t < T, c * ((q - t : ℕ) : ℝ) * a t ≤ ((p + t + 1 : ℕ) : ℝ) * a (t + 1)) :
    c ^ T * (p ! * q !) * a 0 ≤ (p + T)! * (q - T)! * a T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 := ih (by omega) fun t ht ↦ hs t (by omega)
    have h2 := hs T (by omega)
    obtain ⟨m, hm⟩ : ∃ m, q - T = m + 1 := ⟨q - T - 1, by omega⟩
    have hm' : q - (T + 1) = m := by omega
    rw [hm, Nat.factorial_succ] at h1
    rw [hm] at h2
    rw [hm', ← add_assoc, Nat.factorial_succ, pow_succ]
    push_cast at h1 h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (p + T)! * m !)
    linarith

/-- With `24 * m` rows, the number of agreements on a quarter of the rows. -/
theorem Closed.agree_ge (h : Closed G d F) (hX : X₀ ∈ F) {m : ℕ}
    (hm : Fintype.card ι = 24 * m) :
    (d : ℝ) ^ (18 * m) * (64 / 99) ^ (6 * m) * 2 ^ (8 * m) *
        ((6 * m)! * (8 * m)! * (12 * m)!) ≤
      (18 * m)! * (4 * m)! ^ 2 * agree F X₀ (6 * m) := by
  have hN : (Fintype.card ι : ℝ) = 24 * m := by exact_mod_cast hm
  have hd := h.d_pos
  have h0 : 1 ≤ agree F X₀ (24 * m) := by
    have h1 : X₀ ∈ ext F X₀ univ := mem_ext.2 ⟨hX, fun _ _ ↦ rfl⟩
    have h2 : (1 : ℝ) ≤ #(ext F X₀ univ) := by exact_mod_cast card_pos.2 ⟨_, h1⟩
    refine h2.trans (single_le_sum (f := fun D ↦ (#(ext F X₀ D) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) ?_)
    simp [mem_powersetCard, hm]
  have p1 := phase (fun t ↦ agree F X₀ (24 * m - t)) (c := 2 * d) (by positivity) 0 (12 * m)
    (8 * m) (by omega) fun t ht ↦ by
      have e : 24 * m - t = 24 * m - (t + 1) + 1 := by omega
      have := agree_of_rule (F := F) (X₀ := X₀) (r := 24 * m - (t + 1)) (d := d)
        (a := 2 * (24 * m - t) - 24 * m) (c := 1) fun D hD ↦ by
          have h1 := h.direct_rule (D := D) (X₀ := X₀)
          rw [hD, ← e, hN, Nat.cast_sub (by omega)] at h1
          push_cast at h1
          linarith
      rw [← e, hN, Nat.cast_sub (by omega)] at this
      rw [Nat.cast_sub (by omega)]
      push_cast at this ⊢
      linarith
  have p2 := phase (fun t ↦ agree F X₀ (16 * m - t)) (c := d) (by positivity) (8 * m) (8 * m)
    (4 * m) (by omega) fun t ht ↦ by
      have e : 16 * m - t = 16 * m - (t + 1) + 1 := by omega
      have := agree_of_rule (F := F) (X₀ := X₀) (r := 16 * m - (t + 1)) (d := d)
        (a := 3 * (16 * m - t) - 24 * m) (c := 3) fun D hD ↦ by
          have h1 := h.single_rule (D := D) (X₀ := X₀)
          rw [hD, ← e, hN, Nat.cast_sub (by omega)] at h1
          push_cast at h1
          linarith
      rw [← e, hN, Nat.cast_sub (by omega)] at this
      rw [Nat.cast_sub (by omega)]
      push_cast at this ⊢
      linarith
  have p3 := phase (fun t ↦ agree F X₀ (12 * m - t)) (c := 64 / 99 * d) (by positivity) (12 * m)
    (6 * m) (6 * m) le_rfl fun t ht ↦ by
      have e : 12 * m - t = 12 * m - (t + 1) + 1 := by omega
      have := agree_of_rule (F := F) (X₀ := X₀) (r := 12 * m - (t + 1)) (d := d)
        (a := 4 * (12 * m - t) - 24 * m) (c := 99 / 16) fun D hD ↦ by
          have h1 := h.allSteps_rule (D := D) (X₀ := X₀)
          rw [hD, ← e, hN, Nat.cast_sub (by omega)] at h1
          push_cast at h1
          linarith
      rw [← e, hN, Nat.cast_sub (by omega)] at this
      rw [Nat.cast_sub (by omega)]
      push_cast at this ⊢
      linarith
  have e1 : 24 * m - 8 * m = 16 * m := by omega
  have e2 : 16 * m - 4 * m = 12 * m := by omega
  have e3 : 12 * m - 6 * m = 6 * m := by omega
  have e4 : 12 * m - 8 * m = 4 * m := by omega
  have e5 : 8 * m - 4 * m = 4 * m := by omega
  have e6 : 8 * m + 4 * m = 12 * m := by omega
  have e7 : 12 * m + 6 * m = 18 * m := by omega
  simp only [Nat.sub_zero, zero_add, e1, e2, e3, e4, e5, e6, e7, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one, one_mul, mul_one, mul_pow] at p1 p2 p3
  set A6 := agree F X₀ (6 * m)
  set A12 := agree F X₀ (12 * m)
  set A16 := agree F X₀ (16 * m)
  have f4 : (0 : ℝ) < (4 * m)! := by positivity
  have f6 : (0 : ℝ) < (6 * m)! := by positivity
  have f8 : (0 : ℝ) < (8 * m)! := by positivity
  have f12 : (0 : ℝ) < (12 * m)! := by positivity
  have q1 : (2 : ℝ) ^ (8 * m) * d ^ (8 * m) * (12 * m)! ≤ (8 * m)! * (4 * m)! * A16 :=
    (le_mul_of_one_le_right (by positivity) h0).trans p1
  have q2 : (d : ℝ) ^ (4 * m) * (8 * m)! * (2 ^ (8 * m) * d ^ (8 * m) * (12 * m)!) ≤
      (4 * m)! * ((12 * m)! * (4 * m)! * A12) := by
    refine (mul_le_mul_of_nonneg_left q1 (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left p2 f4.le)
    ring
  have q3 : (d : ℝ) ^ (4 * m) * (8 * m)! * (2 ^ (8 * m) * d ^ (8 * m)) ≤
      (4 * m)! ^ 2 * A12 := by
    refine le_of_mul_le_mul_right ?_ f12
    linarith
  have q4 := mul_le_mul_of_nonneg_left p3 (by positivity : (0 : ℝ) ≤ (4 * m)! ^ 2)
  have q5 := mul_le_mul_of_nonneg_left q3
    (by positivity : (0 : ℝ) ≤ (64 / 99) ^ (6 * m) * d ^ (6 * m) * ((12 * m)! * (6 * m)!))
  have e8 : (d : ℝ) ^ (18 * m) = d ^ (6 * m) * d ^ (4 * m) * d ^ (8 * m) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e8]
  linarith

/-- The sum of the products of scores over all sets of `r` rows. -/
def layer (F : Finset (ι → κ)) (r : ℕ) (w : ι × κ → ℝ) : ℝ :=
  ∑ Y ∈ F, ∑ D ∈ powersetCard r univ, ∏ i ∈ D, w (i, Y i)

omit [Fintype κ] in
theorem layer_ge (r : ℕ) {w : ι × κ → ℝ} (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) :
    (∏ i, w (i, X₀ i)) * agree F X₀ r ≤ layer F r w := by
  unfold layer agree
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun D _ ↦ ?_
  have h1 : ∏ i, w (i, X₀ i) ≤ ∏ i ∈ D, w (i, X₀ i) :=
    prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ ↦ (hw _).1) fun _ _ _ ↦ (hw _).2
  calc
    _ ≤ (∏ i ∈ D, w (i, X₀ i)) * #(ext F X₀ D) := by gcongr
    _ = ∑ Y ∈ ext F X₀ D, ∏ i ∈ D, w (i, Y i) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun Y hY ↦ prod_congr rfl fun i hi ↦ by rw [(mem_ext.1 hY).2 i hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
      prod_nonneg fun _ _ ↦ (hw _).1

end

end ConstantTen
