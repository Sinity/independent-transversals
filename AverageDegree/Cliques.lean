module

public import AverageDegree.Main
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The base is best possible

Take `k` groups of `d + 1` rows with the labels `0, ..., r - 1` and join equal labels of different
rows in a group. Every label has degree `d`, with one neighbour in each other row of its group,
and an independent transversal chooses distinct labels in each group.
-/

namespace AverageDegree
open Finset Real Filter Topology Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

/-- Disjoint cliques of `d + 1` equal labels. -/
def cliques (k d r : ℕ) : SimpleGraph ((Fin k × Fin (d + 1)) × Fin r) where
  Adj u v := u.1.1 = v.1.1 ∧ u.1.2 ≠ v.1.2 ∧ u.2 = v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

theorem deg_cliques (k d r : ℕ) (v) : deg (cliques k d r) v = d := by
  have : ({u | (cliques k d r).Adj v u} : Finset ((Fin k × Fin (d + 1)) × Fin r)) =
      (univ.erase v.1.2).image fun i => ((v.1.1, i), v.2) := by
    ext ⟨⟨a, i⟩, x⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2, h3⟩ : v.1.1 = a ∧ v.1.2 ≠ i ∧ v.2 = x := (mem_filter.mp h).2
      exact mem_image.mpr ⟨i, mem_erase.mpr ⟨h2.symm, mem_univ _⟩, by rw [h1, h3]⟩
    · obtain ⟨j, hj, h⟩ := mem_image.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact mem_filter.mpr ⟨mem_univ _, rfl, (mem_erase.mp hj).1.symm, rfl⟩
  rw [deg, this, card_image_of_injective _ fun i j h => by simpa using h,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

theorem ldeg_cliques_le (k d r : ℕ) (v j) : ldeg (cliques k d r) v j ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy =>
    (mem_filter.mp hx).2.2.2.symm.trans (mem_filter.mp hy).2.2.2

theorem count_cliques (k d r : ℕ) : count (cliques k d r) = r.descFactorial (d + 1) ^ k := by
  have h0 : count (cliques k d r) = Fintype.card {f : Fin k × Fin (d + 1) → Fin r //
      ∀ i j, ¬ (cliques k d r).Adj (i, f i) (j, f j)} := by
    rw [Fintype.card_subtype]; unfold count; congr!
  have h1 : count (cliques k d r) = Fintype.card (Fin k → (Fin (d + 1) ↪ Fin r)) := by
    refine h0.trans (Fintype.card_congr
      { toFun := fun f a => ⟨fun i => f.1 (a, i), fun i j h => by_contra fun hij =>
          f.2 (a, i) (a, j) ⟨rfl, hij, h⟩⟩
        invFun := fun f => ⟨fun p => f p.1 p.2, fun p q h => h.2.1 ((f q.1).injective ?_)⟩
        left_inv := fun f => rfl
        right_inv := fun f => rfl })
    have h1 : p.1 = q.1 := h.1
    have h2 : f p.1 p.2 = f q.1 q.2 := h.2.2
    rwa [h1] at h2
  rw [h1, Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]

theorem log_le_prim {u : ℝ} (hu : 0 < u) : log u ≤ prim (u + 1) - prim u := by
  have := prim_sub_le hu (show 0 < u + 1 by linarith); linarith

theorem descFactorial_le {r k : ℕ} (hk : k < r) :
    (r.descFactorial k : ℝ) ≤ exp (prim (r + 1) - prim (r + 1 - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : (k : ℝ) + 1 < r := by exact_mod_cast hk
    have h0 : (0 : ℝ) < r - k := by linarith
    have h1 := log_le_prim h0
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
    calc ((r : ℝ) - k) * r.descFactorial k
        ≤ exp (log (r - k)) * exp (prim (r + 1) - prim (r + 1 - k)) := by
          rw [exp_log h0]; exact mul_le_mul_of_nonneg_left (ih (by omega)) h0.le
      _ ≤ _ := by
          rw [← exp_add]
          refine exp_le_exp.mpr ?_
          have e1 : (r : ℝ) + 1 - (k + 1 : ℕ) = r - k := by push_cast; ring
          have e2 : (r : ℝ) - k + 1 = r + 1 - k := by ring
          rw [e1]; rw [e2] at h1; linarith

theorem prim_mul {d y : ℝ} (hd : 0 < d) (hy : 0 < y) :
    prim (d * y) = d * y * log d + d * prim y := by
  rw [prim, prim, log_mul hd.ne' hy.ne']; ring

theorem cliques_upper {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k : ℕ,
    (count (cliques k d ⌈c * d⌉₊) : ℝ) ≤ (d * exp (rate c + ε)) ^ (k * (d + 1)) := by
  -- the exponent per row tends to `log d + rate c`
  have h0 : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h0
  have hceil : Tendsto (fun d : ℕ => (⌈c * d⌉₊ : ℝ) / d) atTop (𝓝 c) :=
    (tendsto_nat_ceil_mul_div_atTop (by linarith : (0 : ℝ) ≤ c)).comp h0
  have hy : Tendsto (fun d : ℕ => (⌈c * d⌉₊ : ℝ) / d + 1 / d) atTop (𝓝 c) := by
    simpa using hceil.add hinv
  have hw : Tendsto (fun d : ℕ => (⌈c * d⌉₊ : ℝ) / d - 1) atTop (𝓝 (c - 1)) :=
    hceil.sub_const 1
  have hlim : Tendsto (fun d : ℕ => prim ((⌈c * d⌉₊ : ℝ) / d + 1 / d) -
      prim ((⌈c * d⌉₊ : ℝ) / d - 1) - (rate c + ε) * (1 + 1 / d)) atTop (𝓝 (-ε)) := by
    have := (((continuousAt_prim (show 0 < c by linarith)).tendsto.comp hy).sub
      ((continuousAt_prim (show 0 < c - 1 by linarith)).tendsto.comp hw)).sub
      ((hinv.const_add 1).const_mul (rate c + ε))
    refine this.congr' (Eventually.of_forall fun d => rfl) |>.trans_eq ?_
    rw [← rate_eq]; congr 1; ring
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp ((hlim.eventually (gt_mem_nhds (neg_lt_zero.mpr hε))).and
    ((hw.eventually (lt_mem_nhds (show (0 : ℝ) < c - 1 by linarith))).and
      ((h0.eventually_gt_atTop (1 / (c - 1))).and (eventually_gt_atTop 0))))
  refine ⟨d₀, fun d hd k => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hd₀ d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast g4
  set r := ⌈c * d⌉₊
  have hr : c * d ≤ r := Nat.le_ceil _
  have hdr : d + 1 < r := by
    rw [div_lt_iff₀ (by linarith)] at g3
    have : (d : ℝ) + 1 < r := by linarith
    exact_mod_cast this
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [count_cliques, mul_comm k, pow_mul, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((descFactorial_le hdr).trans ?_) k
  have e1 : (r : ℝ) + 1 = d * (r / d + 1 / d) := by field_simp
  have e2 : (r : ℝ) + 1 - (d + 1 : ℕ) = d * (r / d - 1) := by push_cast; field_simp; ring
  rw [e2, e1, prim_mul hdR (by positivity), prim_mul hdR g2]
  have e3 : ((d : ℝ) * exp (rate c + ε)) ^ (d + 1) = exp ((d + 1) * (log d + (rate c + ε))) := by
    rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, exp_natCast_mul,
      exp_add (log d), exp_log hdR]
  rw [e3]
  refine exp_le_exp.mpr ?_
  have e4 := mul_lt_mul_of_pos_left g1 hdR
  have e5 : (d : ℝ) * ((rate c + ε) * (1 + 1 / d)) = (d + 1) * (rate c + ε) := by field_simp
  have e6 : (d : ℝ) * (r / d + 1 / d) * log d - d * (r / d - 1) * log d = (d + 1) * log d := by
    field_simp; ring
  rw [mul_zero, mul_sub, mul_sub, e5] at e4
  linarith

end
end AverageDegree
