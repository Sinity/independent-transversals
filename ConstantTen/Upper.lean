module

public import ConstantTen.Lower

@[expose] public section

/-!
# Backwards

A step is determined by the row of the new label, the transversal after the step, the old label of
that row, and the old labels of the helpers, which are neighbours of new labels. So the total
weight of the steps that lead to a given transversal is at most `99 / 16`.
-/

namespace ConstantTen

open Finset Function

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X₀ : ι → κ}
  {F : Finset (ι → κ)}

/-- The members of `F` that agree with `X₀` on `D`. -/
def ext (F : Finset (ι → κ)) (X₀ : ι → κ) (D : Finset ι) : Finset (ι → κ) :=
  {Y ∈ F | ∀ i ∈ D, Y i = X₀ i}

omit [Fintype κ] in
theorem mem_ext {Y : ι → κ} : Y ∈ ext F X₀ D ↔ Y ∈ F ∧ ∀ i ∈ D, Y i = X₀ i := by simp [ext]

theorem sum_transfer {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β} (e : α → β)
    (e' : β → α) (he : ∀ a ∈ s, e a ∈ t) (hinv : ∀ a ∈ s, e' (e a) = a) {f : α → ℝ} {g : β → ℝ}
    (hg : ∀ b ∈ t, 0 ≤ g b) (hfg : ∀ a ∈ s, f a ≤ g (e a)) : ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  have inj : Set.InjOn e s := fun a ha b hb hab ↦ by rw [← hinv a ha, hab, hinv b hb]
  calc
    _ ≤ ∑ a ∈ s, g (e a) := sum_le_sum hfg
    _ = ∑ b ∈ s.image e, g b := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 he) fun b hb _ ↦ hg b hb

noncomputable section

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_neighbours (u : ι × κ) (f : ι → ℝ) :
    ∑ x with G.Adj u x, f x.1 = ∑ j, deg G u j * f j := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  show (∑ b, if G.Adj u (j, b) then f j else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

namespace Closed

variable (h : Closed G d F)
include h

theorem direct_transfer :
    ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, direct G X u ≤
      ∑ i ∈ D, ∑ _Z ∈ ext F X₀ (D.erase i), (1 : ℝ) := by
  let A : Finset (Σ _ : ι → κ, ι × κ) :=
    (ext F X₀ D).sigma fun X ↦ {u | u.1 ∈ D ∧ bl G X u = ∅}
  let T : Finset (Σ _ : ι, ι → κ) := D.sigma fun i ↦ ext F X₀ (D.erase i)
  have e1 : ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, direct G X u = ∑ _a ∈ A, (1 : ℝ) := by
    simp only [A, sum_sigma, direct, ← sum_filter, filter_filter]
  have e2 : ∑ i ∈ D, ∑ _Z ∈ ext F X₀ (D.erase i), (1 : ℝ) = ∑ _b ∈ T, (1 : ℝ) := by
    simp only [T, sum_sigma]
  rw [e1, e2]
  refine sum_transfer (fun a ↦ ⟨a.2.1, update a.1 a.2.1 a.2.2⟩)
    (fun b ↦ ⟨update b.2 b.1 (X₀ b.1), (b.1, b.2 b.1)⟩) ?_ ?_ (fun _ _ ↦ zero_le_one)
    fun _ _ ↦ le_rfl
  · rintro ⟨X, u⟩ ha
    simp only [A, T, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha ⊢
    obtain ⟨⟨hX, hXD⟩, huD, hu⟩ := ha
    refine ⟨huD, h.move X hX u hu, fun k hk ↦ ?_⟩
    rw [update_of_ne (ne_of_mem_erase hk)]
    exact hXD k (mem_of_mem_erase hk)
  · rintro ⟨X, u⟩ ha
    simp only [A, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha
    obtain ⟨⟨hX, hXD⟩, huD, hu⟩ := ha
    simp [← hXD _ huD]

theorem single_transfer {φ : ι × κ → ι → ℝ} (hφ : ∀ u j, 0 ≤ φ u j) :
    ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, single G D X φ u ≤
      ∑ i ∈ D, ∑ Z ∈ ext F X₀ (D.erase i), ∑ x with G.Adj (i, Z i) x, φ (i, Z i) x.1 := by
  let A : Finset (Σ _ : ι → κ, Σ _ : ι × κ, ι × κ) :=
    (ext F X₀ D).sigma fun X ↦ ({u | u.1 ∈ D} : Finset (ι × κ)).sigma fun u ↦
      {y | IsSingle G D X u y}
  let T : Finset (Σ _ : ι, Σ _ : ι → κ, ι × κ) :=
    D.sigma fun i ↦ (ext F X₀ (D.erase i)).sigma fun Z ↦ {x | G.Adj (i, Z i) x}
  have e1 : ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, single G D X φ u =
      ∑ a ∈ A, φ a.2.1 a.2.2.1 := by
    simp only [A, sum_sigma, single, ← sum_filter]
  have e2 : ∑ i ∈ D, ∑ Z ∈ ext F X₀ (D.erase i), ∑ x with G.Adj (i, Z i) x, φ (i, Z i) x.1 =
      ∑ b ∈ T, φ (b.1, b.2.1 b.1) b.2.2.1 := by
    simp only [T, sum_sigma]
  rw [e1, e2]
  refine sum_transfer
    (fun a ↦ ⟨a.2.1.1, update (update a.1 a.2.2.1 a.2.2.2) a.2.1.1 a.2.1.2,
      (a.2.2.1, a.1 a.2.2.1)⟩)
    (fun b ↦ ⟨update (update b.2.1 b.1 (X₀ b.1)) b.2.2.1 b.2.2.2, (b.1, b.2.1 b.1),
      (b.2.2.1, b.2.1 b.2.2.1)⟩) ?_ ?_ (fun _ _ ↦ hφ _ _) ?_
  · rintro ⟨X, u, y⟩ ha
    simp only [A, T, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha ⊢
    obtain ⟨⟨hX, hXD⟩, huD, hyD, hu, hy, huy⟩ := ha
    refine ⟨huD, ⟨h.move_two hX hy hu.le huy, fun k hk ↦ ?_⟩, ?_⟩
    · have hkD := mem_of_mem_erase hk
      have n1 : k ≠ y.1 := by rintro rfl; exact hyD hkD
      rw [update_of_ne (ne_of_mem_erase hk), update_of_ne n1]
      exact hXD k hkD
    · rw [update_self]
      exact mem_bl.1 (hu ▸ mem_singleton_self _)
  · rintro ⟨X, u, y⟩ ha
    simp only [A, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha
    obtain ⟨⟨hX, hXD⟩, huD, hyD, hu, hy, huy⟩ := ha
    have hne : y.1 ≠ u.1 := fun e ↦ hyD (e ▸ huD)
    have e3 : update (update (update (update X y.1 y.2) u.1 u.2) u.1 (X₀ u.1)) y.1 (X y.1) = X := by
      funext k
      simp only [update_apply]
      split_ifs <;> simp_all
    simp only [update_self, update_of_ne hne, e3]
  · rintro ⟨X, u, y⟩ -
    simp

theorem fork_transfer :
    ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, fork G d D X u ≤
      ∑ i ∈ D, ∑ Z ∈ ext F X₀ (D.erase i), ∑ x with G.Adj (i, Z i) x,
        ∑ x' with G.Adj (i, Z i) x' ∧ x.1 ≠ x'.1, forkWeight G d (i, Z i) x.1 x'.1 := by
  let A : Finset (Σ _ : ι → κ, Σ _ : ι × κ, Σ _ : ι × κ, ι × κ) :=
    (ext F X₀ D).sigma fun X ↦ ({u | u.1 ∈ D} : Finset (ι × κ)).sigma fun u ↦
      (univ : Finset (ι × κ)).sigma fun y ↦ {z | IsFork G D X u y z}
  let T : Finset (Σ _ : ι, Σ _ : ι → κ, Σ _ : ι × κ, ι × κ) :=
    D.sigma fun i ↦ (ext F X₀ (D.erase i)).sigma fun Z ↦
      ({x | G.Adj (i, Z i) x} : Finset (ι × κ)).sigma fun x ↦
        {x' | G.Adj (i, Z i) x' ∧ x.1 ≠ x'.1}
  have e1 : ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, fork G d D X u =
      ∑ a ∈ A, forkWeight G d a.2.1 a.2.2.1.1 a.2.2.2.1 := by
    simp only [A, sum_sigma, fork, ← sum_filter]
  have e2 : ∑ i ∈ D, ∑ Z ∈ ext F X₀ (D.erase i), ∑ x with G.Adj (i, Z i) x,
        ∑ x' with G.Adj (i, Z i) x' ∧ x.1 ≠ x'.1, forkWeight G d (i, Z i) x.1 x'.1 =
      ∑ b ∈ T, forkWeight G d (b.1, b.2.1 b.1) b.2.2.1.1 b.2.2.2.1 := by
    simp only [T, sum_sigma]
  rw [e1, e2]
  refine sum_transfer
    (fun a ↦ ⟨a.2.1.1, update (update (update a.1 a.2.2.2.1 a.2.2.2.2) a.2.2.1.1 a.2.2.1.2)
      a.2.1.1 a.2.1.2, (a.2.2.1.1, a.1 a.2.2.1.1), (a.2.2.2.1, a.1 a.2.2.2.1)⟩)
    (fun b ↦ ⟨update (update (update b.2.1 b.1 (X₀ b.1)) b.2.2.1.1 b.2.2.1.2) b.2.2.2.1 b.2.2.2.2,
      (b.1, b.2.1 b.1), (b.2.2.1.1, b.2.1 b.2.2.1.1), (b.2.2.2.1, b.2.1 b.2.2.2.1)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨X, u, y, z⟩ ha
    simp only [A, T, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha ⊢
    obtain ⟨⟨hX, hXD⟩, huD, hyD, hzD, hyz, hu, hy, hz, huy, huz, hnyz⟩ := ha
    refine ⟨huD, ⟨h.move_three hX hz (by simp [hy]) hnyz hu.le huy huz, fun k hk ↦ ?_⟩, ?_, ?_, hyz⟩
    · have hkD := mem_of_mem_erase hk
      have n1 : k ≠ y.1 := by rintro rfl; exact hyD hkD
      have n2 : k ≠ z.1 := by rintro rfl; exact hzD hkD
      rw [update_of_ne (ne_of_mem_erase hk), update_of_ne n1, update_of_ne n2]
      exact hXD k hkD
    · rw [update_self]
      exact mem_bl.1 (hu ▸ mem_insert_self _ _)
    · rw [update_self]
      exact mem_bl.1 (hu ▸ mem_insert_of_mem (mem_singleton_self _))
  · rintro ⟨X, u, y, z⟩ ha
    simp only [A, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha
    obtain ⟨⟨hX, hXD⟩, huD, hyD, hzD, hyz, hu, hy, hz, huy, huz, hnyz⟩ := ha
    have h1 : y.1 ≠ u.1 := fun e ↦ hyD (e ▸ huD)
    have h2 : z.1 ≠ u.1 := fun e ↦ hzD (e ▸ huD)
    have e3 : update (update (update (update (update (update X z.1 z.2) y.1 y.2) u.1 u.2)
        u.1 (X₀ u.1)) y.1 (X y.1)) z.1 (X z.1) = X := by
      funext k
      simp only [update_apply]
      split_ifs <;> simp_all
    simp only [update_self, update_of_ne h1, update_of_ne h2, update_of_ne hyz.symm, e3]
  · rintro ⟨i, Z, x, x'⟩ hb
    simp only [T, mem_sigma, mem_filter, mem_univ, true_and] at hb
    exact h.forkWeight_nonneg _ hb.2.2.2.2
  · rintro ⟨X, u, y, z⟩ -
    simp

theorem chain_transfer :
    ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, chain G d D X u ≤
      ∑ i ∈ D, ∑ Z ∈ ext F X₀ (D.erase i), ∑ x with G.Adj (i, Z i) x,
        ∑ _x' with G.Adj (x.1, Z x.1) _x', 1 / (d : ℝ) ^ 2 := by
  let A : Finset (Σ _ : ι → κ, Σ _ : ι × κ, Σ _ : ι × κ, ι × κ) :=
    (ext F X₀ D).sigma fun X ↦ ({u | u.1 ∈ D} : Finset (ι × κ)).sigma fun u ↦
      (univ : Finset (ι × κ)).sigma fun y ↦ {z | IsChain G D X u y z}
  let T : Finset (Σ _ : ι, Σ _ : ι → κ, Σ _ : ι × κ, ι × κ) :=
    D.sigma fun i ↦ (ext F X₀ (D.erase i)).sigma fun Z ↦
      ({x | G.Adj (i, Z i) x} : Finset (ι × κ)).sigma fun x ↦ {x' | G.Adj (x.1, Z x.1) x'}
  have e1 : ∑ X ∈ ext F X₀ D, ∑ u with u.1 ∈ D, chain G d D X u =
      ∑ _a ∈ A, 1 / (d : ℝ) ^ 2 := by
    simp only [A, sum_sigma, chain, ← sum_filter]
  have e2 : ∑ i ∈ D, ∑ Z ∈ ext F X₀ (D.erase i), ∑ x with G.Adj (i, Z i) x,
        ∑ _x' with G.Adj (x.1, Z x.1) _x', 1 / (d : ℝ) ^ 2 = ∑ _b ∈ T, 1 / (d : ℝ) ^ 2 := by
    simp only [T, sum_sigma]
  rw [e1, e2]
  refine sum_transfer
    (fun a ↦ ⟨a.2.1.1, update (update (update a.1 a.2.2.2.1 a.2.2.2.2) a.2.2.1.1 a.2.2.1.2)
      a.2.1.1 a.2.1.2, (a.2.2.1.1, a.1 a.2.2.1.1), (a.2.2.2.1, a.1 a.2.2.2.1)⟩)
    (fun b ↦ ⟨update (update (update b.2.1 b.1 (X₀ b.1)) b.2.2.1.1 b.2.2.1.2) b.2.2.2.1 b.2.2.2.2,
      (b.1, b.2.1 b.1), (b.2.2.1.1, b.2.1 b.2.2.1.1), (b.2.2.2.1, b.2.1 b.2.2.2.1)⟩) ?_ ?_
    (fun _ _ ↦ by positivity) fun _ _ ↦ le_rfl
  · rintro ⟨X, u, y, z⟩ ha
    simp only [A, T, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha ⊢
    obtain ⟨⟨hX, hXD⟩, huD, hyD, hzD, hu, hy, hz, huy, huz, hnyz⟩ := ha
    have h1 : y.1 ≠ u.1 := fun e ↦ hyD (e ▸ huD)
    refine ⟨huD, ⟨h.move_three hX hz hy.le hnyz (by simp [hu]) huy huz, fun k hk ↦ ?_⟩, ?_, ?_⟩
    · have hkD := mem_of_mem_erase hk
      have n1 : k ≠ y.1 := by rintro rfl; exact hyD hkD
      have n2 : k ≠ z.1 := by rintro rfl; exact hzD hkD
      rw [update_of_ne (ne_of_mem_erase hk), update_of_ne n1, update_of_ne n2]
      exact hXD k hkD
    · rw [update_self]
      exact mem_bl.1 (hu ▸ mem_singleton_self _)
    · rw [update_of_ne h1, update_self]
      exact mem_bl.1 (hy ▸ mem_singleton_self _)
  · rintro ⟨X, u, y, z⟩ ha
    simp only [A, mem_sigma, mem_filter, mem_univ, true_and, mem_ext] at ha
    obtain ⟨⟨hX, hXD⟩, huD, hyD, hzD, hu, hy, hz, huy, huz, hnyz⟩ := ha
    have h1 : y.1 ≠ u.1 := fun e ↦ hyD (e ▸ huD)
    have h2 : z.1 ≠ u.1 := fun e ↦ hzD (e ▸ huD)
    have hyz : y.1 ≠ z.1 := fun e ↦ h.self_notMem X y (by simp [hy, e])
    have e3 : update (update (update (update (update (update X z.1 z.2) y.1 y.2) u.1 u.2)
        u.1 (X₀ u.1)) y.1 (X y.1)) z.1 (X z.1) = X := by
      funext k
      simp only [update_apply]
      split_ifs <;> simp_all
    simp only [update_self, update_of_ne h1, update_of_ne h2, update_of_ne hyz.symm, e3]

omit [DecidableEq κ] in
theorem sum_neighbours_one_le (u : ι × κ) : ∑ x with G.Adj u x, 1 / (d : ℝ) ≤ 1 := by
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one h.d_pos]
  exact_mod_cast h.degree u

omit [DecidableEq κ] in
theorem chains_back_le (u : ι × κ) (Z : ι → κ) :
    ∑ x with G.Adj u x, ∑ _x' with G.Adj (x.1, Z x.1) _x', 1 / (d : ℝ) ^ 2 ≤ 1 := by
  have hd := h.d_pos
  refine le_trans (sum_le_sum fun x _ ↦ ?_) (h.sum_neighbours_one_le u)
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) hd]
  have : (#{x' | G.Adj (x.1, Z x.1) x'} : ℝ) ≤ d := by exact_mod_cast h.degree (x.1, Z x.1)
  nlinarith

omit [DecidableEq κ] in
theorem weights_back_le (u : ι × κ) :
    ∑ x with G.Adj u x, singleWeight G d u x.1 +
      ∑ x with G.Adj u x, ∑ x' with G.Adj u x' ∧ x.1 ≠ x'.1, forkWeight G d u x.1 x'.1 ≤
        19 / 16 := by
  have hd := h.d_pos
  have h1 : ∑ j, (deg G u j : ℝ) / d ≤ 1 := by
    rw [← sum_div, div_le_one hd]
    exact_mod_cast h.sum_deg_le u
  refine le_of_eq_of_le ?_ (weights_le (fun j ↦ (deg G u j : ℝ) / d)
    (fun _ ↦ by positivity) h1)
  congr 1
  · rw [sum_neighbours]
    refine sum_congr rfl fun j _ ↦ ?_
    have : (deg G u j : ℝ) ≤ d := by exact_mod_cast h.deg_le u j
    have h2 : (2 * d - deg G u j : ℝ) ≠ 0 := by linarith
    have h3 : (2 - deg G u j / d : ℝ) = (2 * d - deg G u j) / d := by field_simp
    rw [singleWeight, h3]
    field_simp
  · have inner (x : ι × κ) : ∑ x' with G.Adj u x' ∧ x.1 ≠ x'.1, forkWeight G d u x.1 x'.1 =
        ∑ k ∈ univ.erase x.1, deg G u k * forkWeight G d u x.1 k := by
      rw [← filter_filter, sum_filter,
        sum_neighbours u fun k ↦ if x.1 ≠ k then forkWeight G d u x.1 k else 0]
      simp only [mul_ite, mul_zero, ← sum_filter, filter_ne]
    simp only [inner]
    rw [sum_neighbours u fun j ↦ ∑ k ∈ univ.erase j, deg G u k * forkWeight G d u j k]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have := h.deg_add_le u (ne_of_mem_erase hk).symm
    have h2 : (2 * d - (deg G u j + deg G u k) : ℝ) ≠ 0 := by linarith
    have h3 : (2 - deg G u j / d - deg G u k / d : ℝ) =
        (2 * d - (deg G u j + deg G u k)) / d := by field_simp; ring
    rw [forkWeight, h3]
    field_simp

/-- **The three rules.** The number of members of `F` that agree with `X₀` on `D` is bounded by
the numbers for `D` without one row. -/
theorem direct_rule :
    (2 * #D - Fintype.card ι : ℝ) * d * #(ext F X₀ D) ≤
      ∑ i ∈ D, (#(ext F X₀ (D.erase i)) : ℝ) := by
  have h1 := sum_le_sum fun X (_ : X ∈ ext F X₀ D) ↦ h.direct_sum_ge (D := D) (X := X)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h1
  refine h1.trans (h.direct_transfer.trans_eq ?_)
  simp

theorem single_rule :
    (3 * #D - Fintype.card ι : ℝ) * d * #(ext F X₀ D) ≤
      3 * ∑ i ∈ D, (#(ext F X₀ (D.erase i)) : ℝ) := by
  have h1 := sum_le_sum fun X (_ : X ∈ ext F X₀ D) ↦ h.single_sum_ge (D := D) (X := X)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h1
  refine h1.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have h2 := h.direct_transfer (D := D) (X₀ := X₀)
  have h3 := h.single_transfer (D := D) (X₀ := X₀) (φ := fun _ _ ↦ 1 / (d : ℝ))
    fun _ _ ↦ by positivity
  have h4 := h3.trans (sum_le_sum fun i _ ↦ sum_le_sum fun Z _ ↦
    h.sum_neighbours_one_le (i, Z i))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h2 h4
  linarith

theorem allSteps_rule :
    (4 * #D - Fintype.card ι : ℝ) * d * #(ext F X₀ D) ≤
      99 / 16 * ∑ i ∈ D, (#(ext F X₀ (D.erase i)) : ℝ) := by
  have h1 := sum_le_sum fun X (_ : X ∈ ext F X₀ D) ↦ h.allSteps_sum_ge (D := D) (X := X)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h1
  refine h1.trans ?_
  simp only [allSteps, sum_add_distrib, ← mul_sum]
  have h2 := h.direct_transfer (D := D) (X₀ := X₀)
  have h3 := h.single_transfer (D := D) (X₀ := X₀) (φ := fun _ _ ↦ 1 / (d : ℝ))
    fun _ _ ↦ by positivity
  have h4 := h3.trans (sum_le_sum fun i _ ↦ sum_le_sum fun Z _ ↦
    h.sum_neighbours_one_le (i, Z i))
  have h5 := h.chain_transfer (D := D) (X₀ := X₀) |>.trans (sum_le_sum fun i _ ↦
    sum_le_sum fun Z _ ↦ h.chains_back_le (i, Z i) Z)
  have h6 := h.single_transfer (D := D) (X₀ := X₀) h.singleWeight_nonneg
  have h6' := h.fork_transfer (D := D) (X₀ := X₀)
  have h7 := sum_le_sum fun i (_ : i ∈ D) ↦ sum_le_sum fun Z (_ : Z ∈ ext F X₀ (D.erase i)) ↦
    h.weights_back_le (i, Z i)
  simp only [sum_add_distrib] at h7
  simp only [sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at h2 h4 h5 h7
  linarith

end Closed

end

end ConstantTen
