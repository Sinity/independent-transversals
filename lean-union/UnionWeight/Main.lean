module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import UnionWeight.Certificate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weight of the union terms

Suppose that a certificate holds for all graphs on `n` rows. For `k` disjoint cliques both sides are
polynomials in `t = 1 / k`, so they are equal for every real `t`. Near `t = 1 / n` the squares and
the densities of the patterns are not negative. So the rest of the identity has a minimum at
`1 / n`, where it is `0`, and its derivative there is `0`.

* `Pattern.exists_poly`: the density of a pattern of at most `n + 1` labels is not negative near
  `1 / n`.
* `union_weight`: the sum of the coefficients, weighted with the densities for `n` cliques.
-/

@[expose] public section

namespace UnionWeight

open Finset Filter Topology

variable {n v : ℕ}

/-- The signs that are needed near `1 / n`. -/
lemma eventually_signs (hn : 0 < n) : ∀ᶠ t : ℝ in 𝓝 (1 / n),
    0 ≤ t ∧ (∀ j < n, j * t ≤ 1) ∧ 0 ≤ t + (1 - n * t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ᶠ t : ℝ in 𝓝 (1 / n), 0 < t := lt_mem_nhds (by positivity)
  have h2 : ∀ᶠ t : ℝ in 𝓝 (1 / n), (n - 1) * t < 1 := by
    have c : Continuous fun t : ℝ ↦ (n - 1) * t := by fun_prop
    refine c.continuousAt.tendsto.eventually_lt_const ?_
    rw [mul_one_div, div_lt_one hn']
    linarith
  filter_upwards [h1, h2] with t ht h
  refine ⟨ht.le, fun j hj ↦ ?_, by linarith⟩
  have : (j : ℝ) ≤ n - 1 := by
    have : (j + 1 : ℝ) ≤ n := by exact_mod_cast hj
    linarith
  nlinarith

/-! ### Patterns -/

/-- The same pattern with its labels in another order. -/
def Pattern.reorder (P : Pattern n v) (e : Equiv.Perm (Fin v)) : Pattern n v where
  row a := P.row (e a)
  conflict := {p | (e p.1, e p.2) ∈ P.conflict}
  free := {p | (e p.1, e p.2) ∈ P.free}

lemma Pattern.average_reorder (P : Pattern n v) (e : Equiv.Perm (Fin v)) (k : ℕ) :
    average k v (P.reorder e).indicator = average k v P.indicator := by
  classical
  have fits (c : Fin v → ℕ) : (P.reorder e).Fits (c ∘ e) ↔ P.Fits c :=
    ⟨fun h a b ↦ by simpa [reorder] using h (e.symm a) (e.symm b), fun h a b ↦ h (e a) (e b)⟩
  rw [average, average, ← (e.symm.arrowCongr (Equiv.refl (Fin k))).sum_comp]
  exact congrArg _ (sum_congr rfl fun d _ ↦ if_congr (fits fun a ↦ d a) rfl rfl)

/-- If the last label shares its row with another one, the next step has the right sign. -/
lemma Pattern.step_nonneg (P : Pattern n (n + 1)) {r : Fin n}
    (hr : P.row (Fin.castSucc r) = P.row (Fin.last n)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j < n, j * t ≤ 1) (h' : 0 ≤ t + (1 - n * t)) (c : Fin n → ℕ) :
    0 ≤ step t P.indicator c := by
  classical
  have card : #(univ.image c) ≤ n := card_image_le.trans_eq (by simp)
  have old : 0 ≤ ∑ d ∈ univ.image c, P.indicator (snoc c d) :=
    sum_nonneg fun _ _ ↦ P.indicator_nonneg _
  rcases card.lt_or_eq with hc | hc
  · exact add_nonneg (mul_nonneg ht old)
      (mul_nonneg (sub_nonneg.mpr (h _ hc)) (P.indicator_nonneg _))
  have inj : Function.Injective c := fun a b h ↦
    card_image_iff.mp (hc.trans (by simp)) (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) h
  have new_inj : Function.Injective (snoc c (fresh c)) := by
    refine Fin.snoc_injective_iff.mpr ⟨inj, fun ⟨i, hi⟩ ↦ fresh_notMem c ?_⟩
    exact mem_image.mpr ⟨i, mem_univ i, hi⟩
  let g : Fin (n + 1) → Fin n := Fin.snoc (α := fun _ ↦ Fin n) id r
  have hg : snoc c (c r) = c ∘ g := (Fin.comp_snoc c id r).symm
  have row (a : Fin (n + 1)) : P.row (Fin.castSucc (g a)) = P.row a := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simpa [g] using hr
    · simp [g]
  have le : P.indicator (snoc c (fresh c)) ≤ P.indicator (snoc c (c r)) := by
    by_cases hf : P.Fits (snoc c (fresh c))
    · have : P.Fits (snoc c (c r)) := fun a b hab ↦
        ⟨fun h ↦ absurd (congrArg P.row (new_inj ((hf a b hab).1 h))) hab, fun _ h ↦ hab (by
          rw [hg] at h
          rw [← row a, ← row b, inj h])⟩
      simp [indicator, hf, this]
    · rw [indicator, ite_eq_right hf]
      exact P.indicator_nonneg _
  have le' := le.trans (single_le_sum (f := fun d ↦ P.indicator (snoc c d))
    (fun _ _ ↦ P.indicator_nonneg _) (mem_image_of_mem c (mem_univ r)))
  have h1 := mul_le_mul_of_nonneg_left le' ht
  have h2 := mul_nonneg h' (P.indicator_nonneg (snoc c (fresh c)))
  rw [step, hc]
  linarith

/-- **Near `1 / n` the density of a pattern of at most `n + 1` labels is not negative.** -/
theorem Pattern.exists_poly (hn : 0 < n) (P : Pattern n v) (hv : v ≤ n + 1) :
    ∃ f, IsPoly f ∧ (∀ k : ℕ, 0 < k → f (1 / k) = average k v P.indicator) ∧
      ∀ᶠ t in 𝓝 (1 / n : ℝ), 0 ≤ f t := by
  rcases hv.lt_or_eq with hv | rfl
  · refine ⟨fun t ↦ run t v P.indicator, IsPoly.run fun _ ↦ .const _,
      fun k hk ↦ run_eq_average hk P.indicator_invariant, ?_⟩
    filter_upwards [eventually_signs hn] with t ht
    exact run_nonneg ht.1 (fun j hj ↦ ht.2.1 j (by omega)) P.indicator_nonneg
  obtain ⟨a, b, hab, hrow⟩ := Fintype.exists_ne_map_eq_of_card_lt P.row (by simp)
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap b (Fin.last n)
  have hb : e (Fin.last n) = b := Equiv.swap_apply_right _ _
  obtain ⟨r, hr⟩ : ∃ r, Fin.castSucc r = e.symm a := Fin.exists_castSucc_eq.mpr fun h ↦
    hab (by rw [← hb, ← h, Equiv.apply_symm_apply])
  have row : (P.reorder e).row (Fin.castSucc r) = (P.reorder e).row (Fin.last n) := by
    simp only [reorder, hr, Equiv.apply_symm_apply, hb, hrow]
  refine ⟨fun t ↦ run t (n + 1) (P.reorder e).indicator, IsPoly.run fun _ ↦ .const _,
    fun k hk ↦ ?_, ?_⟩
  · exact (run_eq_average hk (P.reorder e).indicator_invariant).trans (P.average_reorder e k)
  filter_upwards [eventually_signs hn] with t ht
  rw [run_succ]
  exact run_nonneg ht.1 ht.2.1 ((P.reorder e).step_nonneg row ht.1 ht.2.1 ht.2.2)

/-! ### Squares -/

lemma Square.form_invariant (S : Square n) (t : ℝ) : Invariant (S.form t) := by
  intro σ c
  have (i : Fin S.dim) := (S.pattern i).indicator_invariant.extend (t := t) σ c
  simp only [form, this, S.root.indicator_invariant σ c]

/-- **Near `1 / n` the squares are not negative.** -/
theorem Square.exists_poly (hn : 0 < n) (S : Square n) :
    ∃ f, IsPoly f ∧ (∀ k : ℕ, 0 < k → f (1 / k) = S.value (uniform n k) (cliques n k)) ∧
      ∀ᶠ t in 𝓝 (1 / n : ℝ), 0 ≤ f t := by
  refine ⟨fun t ↦ run t S.size (S.form t), IsPoly.run fun c ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have (i : Fin S.dim) : IsPoly fun t ↦ extend t (S.extra i) (S.pattern i).indicator c :=
      IsPoly.extend (F := fun _ ↦ (S.pattern i).indicator) (fun _ ↦ .const _) c
    exact (IsPoly.const _).mul
      (.sum _ fun i ↦ .sum _ fun j ↦ ((this i).mul (.const _)).mul (this j))
  · rw [S.value_cliques hk]
    exact run_eq_average hk (S.form_invariant _)
  filter_upwards [eventually_signs hn] with t ht
  exact run_nonneg ht.1 (fun j hj ↦ ht.2.1 j (hj.trans S.size_lt)) fun c ↦
    mul_nonneg (S.root.indicator_nonneg c) (S.nonneg _)

/-! ### The derivative of the probability of no conflict -/

lemma sum_div_eq (hn : 0 < n) :
    ∑ j ∈ range n, (j : ℝ) / (1 - j * (1 / n)) = n ^ 2 * (harmonic n - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ range n, 1 / ((n : ℝ) - j) := by
    rw [harmonic, ← sum_range_reflect]
    push_cast
    refine sum_congr rfl fun j hj ↦ ?_
    have : n - 1 - j + 1 = n - j := by have := mem_range.mp hj; omega
    rw [one_div, ← Nat.cast_sub (mem_range.mp hj).le, ← this]
    push_cast
    rfl
  have term (j : ℕ) (hj : j ∈ range n) :
      (j : ℝ) / (1 - j * (1 / n)) = n ^ 2 * (1 / ((n : ℝ) - j)) - n := by
    have : (n : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (mem_range.mp hj).ne')
    have : 1 - j * (1 / n : ℝ) = (n - j) / n := by field_simp
    rw [this]
    field_simp
    ring
  rw [sum_congr rfl term, sum_sub_distrib, ← mul_sum, ← h, sum_const, card_range, nsmul_eq_mul]
  ring

lemma hasDerivAt_prod (hn : 0 < n) : HasDerivAt (fun t : ℝ ↦ ∏ j ∈ range n, (1 - j * t))
    (-(∏ j ∈ range n, (1 - j * (1 / n : ℝ))) * (n ^ 2 * (harmonic n - 1))) (1 / n) := by
  have h := HasDerivAt.fun_finsetProd (u := range n) (x := (1 / n : ℝ))
    (f := fun (j : ℕ) (t : ℝ) ↦ 1 - j * t) (f' := fun j ↦ -(j : ℝ))
    fun j _ ↦ by simpa using ((hasDerivAt_id (1 / n : ℝ)).const_mul (j : ℝ)).const_sub 1
  refine h.congr_deriv ?_
  rw [← sum_div_eq hn, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 1 - j * (1 / n : ℝ) ≠ 0 := by
    have : (j : ℝ) < n := by exact_mod_cast mem_range.mp hj
    rw [mul_one_div]
    exact (sub_pos.mpr ((div_lt_one hn').mpr this)).ne'
  rw [← mul_prod_erase _ _ hj, smul_eq_mul]
  generalize ∏ i ∈ (range n).erase j, (1 - i * (1 / n : ℝ)) = E
  generalize 1 - j * (1 / n : ℝ) = d at this ⊢
  field_simp

/-! ### The weight -/

/-- **The weight of the union terms in the extreme case is forced.** -/
theorem union_weight (hn : 0 < n) (C : Certificate n)
    (valid : ∀ (L : Fin n → Type) [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
      (G : SimpleGraph (Σ i, L i)), (∀ v, 0 ≤ w v) → (∀ i, ∑ l, w ⟨i, l⟩ = 1) →
        noConflict w G - n.factorial / n ^ n = C.value w G) :
    ∑ i, (C.union i).coeff * (C.union i).pattern.density (uniform n n) (cliques n n) =
      n * (harmonic n - 1) * (n.factorial / n ^ n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let U (t : ℝ) : ℝ := ∑ i, (C.union i).coeff * run t _ (C.union i).pattern.indicator
  have hU : IsPoly U := .sum _ fun _ ↦ (IsPoly.const _).mul (.run fun _ ↦ .const _)
  have hUk (k : ℕ) (hk : 0 < k) : U (1 / k) =
      ∑ i, (C.union i).coeff * (C.union i).pattern.density (uniform n k) (cliques n k) :=
    sum_congr rfl fun i _ ↦ by
      rw [run_eq_average hk (C.union i).pattern.indicator_invariant, Pattern.density_cliques]
  choose S hS hSk hS0 using fun s ↦ (C.square s).exists_poly hn
  choose D hD hDk hD0 using fun j ↦
    (C.pattern j).pattern.exists_poly hn (C.pattern j).size_le
  let p (t : ℝ) : ℝ := ∏ j ∈ range n, (1 - j * t)
  have hp : IsPoly p := .prod _ fun _ ↦ (IsPoly.const 1).sub ((IsPoly.const _).mul .id)
  let W (t : ℝ) : ℝ := p t - n.factorial / n ^ n - (1 - n * t) * U t
  let R (t : ℝ) : ℝ := ∑ s, S s t + ∑ j, (C.pattern j).coeff * D j t
  have hW : IsPoly W :=
    (hp.sub (.const _)).sub (((IsPoly.const 1).sub ((IsPoly.const _).mul .id)).mul hU)
  have hR : IsPoly R := (IsPoly.sum _ hS).add (.sum _ fun j ↦ (IsPoly.const _).mul (hD j))
  have eq (t : ℝ) : W t = R t := by
    refine sub_eq_zero.mp ((hW.sub hR).eq_zero (fun k hk ↦ ?_) t)
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have h := valid (fun _ ↦ Fin k) (uniform n k) (cliques n k)
      (fun _ ↦ by unfold uniform; positivity) (fun _ ↦ by simp [uniform, hk'])
    rw [noConflict_cliques hk, Certificate.value] at h
    have h1 : ∑ i, (C.union i).value (uniform n k) (cliques n k) =
        (1 - n * (1 / k : ℝ)) * U (1 / k) := by
      rw [hUk k hk, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [UnionTerm.value_cliques, Pattern.density_cliques]
      ring
    have h2 : R (1 / k) = ∑ s, (C.square s).value (uniform n k) (cliques n k) +
        ∑ j, (C.pattern j).coeff * (C.pattern j).pattern.density (uniform n k) (cliques n k) := by
      simp only [R, hSk _ k hk, hDk _ k hk, Pattern.density_cliques]
    rw [h2]
    simp only [W, p]
    linarith
  have value : p (1 / n) = n.factorial / n ^ n := by
    simp only [p]
    rw [prod_eq_descFactorial hn, Nat.descFactorial_self]
  have zero : W (1 / n) = 0 := by
    simp only [W, value]
    field_simp
    ring
  have min : IsLocalMin W (1 / n) := by
    filter_upwards [eventually_all.mpr hS0, eventually_all.mpr hD0] with t h1 h2
    rw [zero, eq]
    exact add_nonneg (sum_nonneg fun s _ ↦ h1 s)
      (sum_nonneg fun j _ ↦ mul_nonneg (C.pattern j).coeff_nonneg (h2 j))
  obtain ⟨P, hP⟩ := hU
  have dU : HasDerivAt U (P.derivative.eval (1 / n)) (1 / n) := by
    rw [show U = fun t ↦ P.eval t from funext hP]
    exact P.hasDerivAt _
  have dl : HasDerivAt (fun t : ℝ ↦ 1 - n * t) (-n) (1 / n) := by
    simpa using ((hasDerivAt_id (1 / n : ℝ)).const_mul (n : ℝ)).const_sub 1
  have d := min.hasDerivAt_eq_zero (((hasDerivAt_prod hn).sub_const _).sub (dl.mul dU))
  rw [show ∏ j ∈ range n, (1 - j * (1 / n : ℝ)) = _ from value] at d
  rw [← hUk n hn]
  have one : 1 - n * (1 / n : ℝ) = 0 := by field_simp; ring
  rw [one, zero_mul, add_zero] at d
  refine mul_left_cancel₀ hn' ?_
  linear_combination d

end UnionWeight
