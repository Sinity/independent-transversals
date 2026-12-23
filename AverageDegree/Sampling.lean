module

public import AverageDegree.Rows
public import AverageDegree.Selection

/-!
# Sampling with replacement

Replace every row of `r` labels by `s` slots, each filled with a uniform random label of the row.
Most samples keep the total degrees, the degrees into single rows and the row averages in
proportion, up to a small error, and the expected number of independent transversals scales
exactly by `(s / r) ^ n`.
-/

namespace AverageDegree
open Finset Real Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

variable {ι : Type} [Fintype ι] {r s : ℕ}

/-- The graph on slots: two slots are adjacent if their labels are. -/
def pull (G : SimpleGraph (ι × Fin r)) (w : ι × Fin s → Fin r) : SimpleGraph (ι × Fin s) :=
  G.comap fun v => (v.1, w v)

private theorem avg_sum {Ω β : Type} [Fintype Ω] (S : Finset β) (g : β → Ω → ℝ) :
    avg (fun u => ∑ i ∈ S, g i u) = ∑ i ∈ S, avg (g i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private theorem avg_assignment (hr : 0 < r) (f : ι → Fin s) (g : ι → Fin r) :
    avg (fun w : ι × Fin s → Fin r => if (fun i => w (i, f i)) = g then (1 : ℝ) else 0) =
      (1 / (r : ℝ)) ^ Fintype.card ι := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let h : ι × Fin s → Fin r → ℝ := fun v x => if x = g v.1 then 1 else 0
  have inj : Function.Injective fun i => (i, f i) := fun _ _ he => congrArg Prod.fst he
  have av (v) : avg (h v) = 1 / (r : ℝ) := by simp [avg, h]
  have hp := avg_product (univ.image fun i => (i, f i)) h
  rw [prod_image inj.injOn] at hp
  simp only [av, prod_const, card_univ] at hp
  rw [← hp]
  congr 1
  funext w
  rw [prod_image inj.injOn]
  simp only [h, Fintype.prod_boole, funext_iff]

theorem avg_count_pull (hr : 0 < r) (G : SimpleGraph (ι × Fin r)) :
    avg (fun w : ι × Fin s → Fin r => (count (pull G w) : ℝ)) =
      ((s : ℝ) / r) ^ Fintype.card ι * count G := by
  let S : Finset (ι → Fin r) := {g | ∀ i j, ¬ G.Adj (i, g i) (j, g j)}
  have h (w : ι × Fin s → Fin r) : (count (pull G w) : ℝ) =
      ∑ f : ι → Fin s, ∑ g ∈ S, if (fun i => w (i, f i)) = g then (1 : ℝ) else 0 := by
    simp only [sum_ite_eq, S, mem_filter, mem_univ, true_and, sum_boole]
    rfl
  simp_rw [h, avg_sum, avg_assignment hr]
  change _ = _ * (#S : ℝ)
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_one_div, mul_pow]
  push_cast
  ring

/-- The three kinds of loads: the neighbours of a label in all sampled rows, its neighbours in one
sampled row, and the sum of the degrees in a sampled row, divided by `r`. -/
private def sampleWeight (G : SimpleGraph (ι × Fin r)) :
    (ι × Fin r) ⊕ ((ι × Fin r) × ι) ⊕ ι → ι × Fin s → Fin r → ℝ
  | .inl v => fun i x => if G.Adj v (i.1, x) then 1 else 0
  | .inr (.inl (v, j)) => fun i x => if i.1 = j ∧ G.Adj v (i.1, x) then 1 else 0
  | .inr (.inr j) => fun i x => if i.1 = j then deg G (j, x) / r else 0

private theorem avg_boole (p : Fin r → Prop) :
    avg (fun x => if p x then (1 : ℝ) else 0) = #{x | p x} / r := by
  simp [avg]

theorem sampling (hr : 0 < r) {G : SimpleGraph (ι × Fin r)} (hrow : RowFree G)
    {M μ₁ μ₂ μ₃ η h z q Q : ℝ} (hM : 1 ≤ M) (h₁M : μ₁ ≤ M)
    (h₁ : ∀ v, (deg G v : ℝ) ≤ μ₁ * r) (h₂ : ∀ v j, (ldeg G v j : ℝ) ≤ μ₂ * r)
    (h₃ : ∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ μ₃ * r * r)
    (hη : 0 ≤ η) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hh : (exp h - 1) * M ≤ η / 2)
    (hz : 0 ≤ z) (htune : (3 * M) * (exp z - 1 - z) ≤ η / 2 * z / 2)
    (hq : exp (-(η / 2 * z / 2) * s / M) ≤ q) (hq1 : q < 1)
    (hsum : q * (2 * M * r ^ 2 + 1) ≤ h / 2) (hQ0 : 0 ≤ Q)
    (hQ : ∀ G' : SimpleGraph (ι × Fin s), RowFree G' →
      (∀ v, (deg G' v : ℝ) ≤ (μ₁ + η) * s) → (∀ v j, (ldeg G' v j : ℝ) ≤ (μ₂ + η) * s) →
      (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤ (μ₃ + 2 * η) * s * s) → Q ≤ count G') :
    exp (-(h * s)) ^ Fintype.card ι * Q ≤ ((s : ℝ) / r) ^ Fintype.card ι * count G := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hdegM (v) : (deg G v : ℝ) ≤ M * r := (h₁ v).trans (by gcongr)
  have hdiv (v) : (deg G v : ℝ) / r ≤ M := by rw [div_le_iff₀ hr0]; exact hdegM v
  let w := sampleWeight (s := s) G
  -- the means
  have m1 (v) : avg (load (w (.inl v))) = s * (deg G v / r) := by
    rw [avg_load, Fintype.sum_prod_type]
    simp only [w, sampleWeight, avg_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, ← sum_div]
    rw [deg_eq_sum]; push_cast; rfl
  have m2 (v j) : avg (load (w (.inr (.inl (v, j))))) = s * (ldeg G v j / r) := by
    rw [avg_load, Fintype.sum_prod_type, sum_eq_single j]
    · simp only [w, sampleWeight, true_and, avg_boole, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rfl
    · intro i _ hi; simp [w, sampleWeight, hi, avg]
    · simp
  have m3 (j) : avg (load (w (.inr (.inr j)))) = s * ((∑ x, (deg G (j, x) : ℝ)) / r / r) := by
    rw [avg_load, Fintype.sum_prod_type, sum_eq_single j]
    · simp only [w, sampleWeight, ite_true, avg, ← sum_div, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro i _ hi; simp [w, sampleWeight, hi, avg]
    · simp
  have hsel := selection_loads h0 h1 w (L := M) (D := s) (M := M) (by linarith) (by
      rintro (v | ⟨v, j⟩ | j) i x
      · simp only [w, sampleWeight]; split <;> constructor <;> linarith
      · simp only [w, sampleWeight]; split <;> constructor <;> linarith
      · simp only [w, sampleWeight]; split
        · exact ⟨by positivity, hdiv _⟩
        · constructor <;> linarith) hs0 (by linarith) hη hh hz htune hq hq1 (by
      rintro (v | ⟨v, j⟩ | j)
      · rw [m1, mul_comm]; exact mul_le_mul_of_nonneg_right (hdiv v) hs0
      · rw [m2, mul_comm]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (hdiv v)) hs0
        gcongr
        rw [deg_eq_sum]
        exact single_le_sum (f := fun j => ldeg G v j) (fun _ _ => Nat.zero_le _) (mem_univ j)
      · rw [m3, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hs0
        rw [div_le_iff₀ hr0, sum_div]
        refine (sum_le_card_nsmul univ _ M fun x _ => hdiv _).trans_eq ?_
        simp [mul_comm]) (by
      intro i
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ((exp_pos _).le.trans hq)) hsum
      let A : Finset (ι × Fin r) := {v | ldeg G v i.1 ≠ 0}
      refine (Nat.cast_le.mpr (card_le_card
        (t := A.disjSum ((A ×ˢ {i.1}).disjSum {i.1})) ?_)).trans ?_
      · have hA (v x) (h : G.Adj v (i.1, x)) : v ∈ A :=
          mem_filter.mpr ⟨mem_univ _, card_ne_zero.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
        rintro (v | ⟨v, j⟩ | j) hj
        · obtain ⟨x, hx⟩ := of_mem_filter hj
          have : G.Adj v (i.1, x) := by by_contra h; simp [w, sampleWeight, h] at hx
          simp [hA v x this]
        · obtain ⟨x, hx⟩ := of_mem_filter hj
          have : i.1 = j ∧ G.Adj v (i.1, x) := by
            by_contra h; exact hx (by simp only [w, sampleWeight, ite_eq_right h])
          simp [hA v x this.2, this.1]
        · obtain ⟨x, hx⟩ := of_mem_filter hj
          have : i.1 = j := by by_contra h; simp [w, sampleWeight, h] at hx
          simp [this]
      · have hΔ (v) : deg G v ≤ ⌊M * r⌋₊ := Nat.le_floor (hdegM v)
        have a1 : (#A : ℝ) ≤ r * (⌊M * r⌋₊ : ℝ) := by exact_mod_cast card_touching_le hΔ i.1
        have a2 : (r : ℝ) * ⌊M * r⌋₊ ≤ r * (M * r) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hr0.le
        simp only [card_disjSum, card_product, card_singleton, mul_one]
        push_cast
        linarith)
  set good := (univ.filter fun u : ι × Fin s → Fin r =>
    ∀ j, load (w j) u ≤ avg (load (w j)) + η * s) with hgood
  have each : ∀ u ∈ good, Q ≤ count (pull G u) := by
    intro u hu
    have hu := (mem_filter.mp hu).2
    have b1 (v : ι × Fin s) : (deg (pull G u) v : ℝ) ≤ s * (deg G (v.1, u v) / r) + η * s := by
      have := hu (.inl (v.1, u v))
      rw [m1] at this
      refine le_trans (le_of_eq ?_) this
      simp only [load, w, sampleWeight, sum_boole]; rfl
    have b2 (v : ι × Fin s) (j) :
        (ldeg (pull G u) v j : ℝ) ≤ s * (ldeg G (v.1, u v) j / r) + η * s := by
      have := hu (.inr (.inl ((v.1, u v), j)))
      rw [m2] at this
      refine le_trans (le_of_eq ?_) this
      simp only [load, w, sampleWeight]
      rw [Fintype.sum_prod_type, sum_eq_single j]
      · simp only [true_and, sum_boole]; rfl
      · intro i _ hi; simp [hi]
      · simp
    have b3 (j) : ∑ x, (deg G (j, u (j, x)) : ℝ) / r ≤
        s * ((∑ x, (deg G (j, x) : ℝ)) / r / r) + η * s := by
      have := hu (.inr (.inr j))
      rw [m3] at this
      refine le_trans (le_of_eq ?_) this
      simp only [load, w, sampleWeight]
      rw [Fintype.sum_prod_type, sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    refine hQ _ (fun a b hab => hrow _ _ hab) (fun v => (b1 v).trans ?_)
      (fun v j => (b2 v j).trans ?_) (fun j => ?_)
    · have : (deg G (v.1, u v) : ℝ) / r ≤ μ₁ := by rw [div_le_iff₀ hr0]; exact h₁ _
      nlinarith
    · have : (ldeg G (v.1, u v) j : ℝ) / r ≤ μ₂ := by rw [div_le_iff₀ hr0]; exact h₂ _ _
      nlinarith
    · have c1 : (∑ x, (deg G (j, x) : ℝ)) / r / r ≤ μ₃ := by
        rw [div_le_iff₀ hr0, div_le_iff₀ hr0]; exact h₃ j
      have c2 := (sum_le_sum fun x (_ : x ∈ univ) => b1 (j, x))
      rw [sum_add_distrib, ← mul_sum] at c2
      have c3 := mul_le_mul_of_nonneg_left (b3 j) hs0
      have c4 := mul_le_mul_of_nonneg_left c1 (mul_nonneg hs0 hs0)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at c2
      nlinarith
  have hcard : (0 : ℝ) < Fintype.card (ι × Fin s → Fin r) := by positivity
  rw [← avg_count_pull hr, avg, le_div_iff₀ hcard]
  calc _ = (Fintype.card (Fin r) * exp (-h)) ^ Fintype.card (ι × Fin s) * Q := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_pow,
          show -(h * s) = (s : ℝ) * -h by ring, exp_natCast_mul, ← pow_mul,
          mul_comm s (Fintype.card ι)]
        push_cast; ring
    _ ≤ #good * Q := mul_le_mul_of_nonneg_right hsel hQ0
    _ = ∑ _u ∈ good, Q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ good, (count (pull G u) : ℝ) := sum_le_sum each
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _

end
end AverageDegree
