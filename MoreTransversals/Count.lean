module

public import MoreTransversals.LevelCount
public import MoreTransversals.Rule
public import MoreTransversals.TiltMain
public import ConstantTen.Copies

@[expose] public section

/-!
# The count

Many disjoint copies of the graph remove a constant factor and the condition on the number of rows.
-/

namespace MoreTransversals

open Finset Function Filter
open ConstantTen (Closed copies power card_power)

/-- A constant factor does not matter for all large powers. -/
theorem le_of_pow_le {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (t₀ : ℕ)
    (H : ∀ t : ℕ, t₀ ≤ t → x ^ t ≤ c * y ^ t) : x ≤ y := by
  by_contra! hlt
  have h1 := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hy).2 hlt)
  obtain ⟨t, ht, ht'⟩ := ((h1.eventually_gt_atTop c).and (eventually_ge_atTop t₀)).exists
  have h2 := H t ht'
  rw [div_pow, lt_div_iff₀ (by positivity)] at ht
  linarith

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}

/-- A bound for many rows with a constant factor gives the bound for all numbers of rows. -/
theorem count_of_large {C c : ℝ} (hC : 0 < C) (N : ℕ)
    (H : ∀ (t : ℕ), N ≤ Fintype.card (Fin t × ι) → Closed (copies G t) d (power F t) →
      (power F t).Nonempty →
        (d : ℝ) ^ Fintype.card (Fin t × ι) ≤ c * (C ^ Fintype.card (Fin t × ι) * #(power F t)))
    (h : Closed G d F) (hF : F.Nonempty) : (d / C : ℝ) ^ Fintype.card ι ≤ #F := by
  have hF' : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · rw [hn, pow_zero]
    exact_mod_cast hF.card_pos
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
  refine le_of_pow_le (c := c) (by positivity) (by positivity) N fun t ht ↦ ?_
  have e : Fintype.card (Fin t × ι) = Fintype.card ι * t := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have h1 := H t (by rw [e]; nlinarith) (h.power t) (by
    rw [← card_pos, card_power]
    exact pow_pos hF.card_pos t)
  rw [e, card_power, pow_mul, pow_mul] at h1
  push_cast at h1
  rwa [mul_pow]

/-- **The count for closed families of independent transversals.** -/
theorem count (h : Closed G d F) (hF : F.Nonempty) : (d / 6.5 : ℝ) ^ Fintype.card ι ≤ #F :=
  count_of_large (c := 2) (by norm_num) 5000 (fun _ hN h' hF' ↦
    Palette.count_levels h' hN hF' fun X _ hs ↦ three_rule h' X hs) h hF

end MoreTransversals
