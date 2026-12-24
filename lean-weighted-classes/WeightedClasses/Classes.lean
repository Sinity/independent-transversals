module

public import UnusedClasses.Graph
public import WeightedClasses.Heavy

/-!
# Theorem 8.5 of the counting paper, with weights

If two neighbours of a label in different rows are always adjacent, there are at least `2 * d ^ n`
transversals, and the same holds with masses and weights on the labels.
-/

@[expose] public noncomputable section
open Finset Real
open UnusedClasses (transversals)
open scoped Classical
namespace WeightedClasses

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {G : SimpleGraph (Σ r, L r)}

theorem capacity' {ι J : Type*} [Fintype ι] [Fintype J] {p w : ι → J → ℝ}
    (nonneg : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) (column : ∀ j, ∑ i, p i j ≤ 1)
    (w0 : ∀ i j, 0 ≤ w i j) (w1 : ∀ i j, p i j ≠ 0 → w i j ≠ 0) :
    exp (∑ j, (negMulLog (1 - ∑ i, p i j) - ∑ i, negMulLog (1 - p i j))) *
      ∏ i, ∏ j, (w i j / p i j) ^ p i j ≤
        ∑ f : ι → J with Function.Injective f, ∏ i, w i (f i) := by
  have h := capacity nonneg row column (w := w) ⟨w0, w1⟩
  have e : -loss p = ∑ j, (negMulLog (1 - ∑ i, p i j) - ∑ i, negMulLog (1 - p i j)) := by
    rw [loss, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [cost, sum_sub_distrib]
    ring
  rwa [e] at h

theorem matchings {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] {p w : ι → J → ℝ}
    (nonneg : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) (column : ∀ j, ∑ i, p i j ≤ 1)
    (large : ∀ j, 3 ≤ #{i | p i j ≠ 0} → ∑ i, p i j ≤ 3 / 4) (w0 : ∀ i j, 0 ≤ w i j)
    (w1 : ∀ i j, p i j ≠ 0 → w i j ≠ 0) :
    2 * ∏ i, ∏ j, (w i j / p i j) ^ p i j ≤
      2 ^ Fintype.card ι * ∑ f : ι → J with Function.Injective f, ∏ i, w i (f i) := by
  refine bound ⟨nonneg, row, fun j => ?_⟩ w ⟨w0, w1⟩
  unfold cap
  split_ifs with h
  · exact column j
  · exact large j (by unfold arity at h; omega)

theorem components_weights [Nonempty R] {m w : (Σ r, L r) → ℝ}
    (links : ∀ v a b, a.1 ≠ v.1 → b.1 ≠ v.1 → a.1 ≠ b.1 → G.Adj v a → G.Adj v b → G.Adj a b)
    (h0 : ∀ v, 0 ≤ m v) (h1 : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u with u.1 ≠ v.1 ∧ G.Adj v u, m u ≤ 1) (hw : ∀ v, 0 < w v) :
    2 * ∏ v, w v ^ (m v / 2) ≤ ∑ x ∈ transversals G, ∏ r, m ⟨r, x r⟩ * w ⟨r, x r⟩ := by
  let H : SimpleGraph (Σ r, L r) :=
    { Adj := fun u v => u.1 ≠ v.1 ∧ G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have rowsum : ∀ (f : (Σ r, L r) → ℝ) (i : R),
      ∑ v : Σ r, L r, (if v.1 = i then f v else 0) = ∑ a, f ⟨i, a⟩ := by
    intro f i
    rw [Fintype.sum_sigma, sum_eq_single i]
    · simp
    · exact fun j _ hj => sum_eq_zero fun a _ => ite_eq_right hj
    · exact fun h => absurd (mem_univ _) h
  have hS : Sys (Sigma.fst : (Σ r, L r) → R) H fun v => m v / 2 := by
    refine ⟨fun v => div_nonneg (h0 v) zero_le_two, fun i => ?_, fun u v h => h.1,
      fun v a b ha hb hab => ⟨hab, links v a b ha.1.symm hb.1.symm hab ha.2 hb.2⟩, fun v => ?_⟩
    · rw [rowsum, ← sum_div, h1, div_self two_ne_zero]
    · have h2 := load v
      rw [sum_filter] at h2
      calc _ = (∑ u, if u.1 ≠ v.1 ∧ G.Adj v u then m u else 0) / 2 := by
            rw [sum_div]
            refine sum_congr rfl fun u _ => ?_
            by_cases h : u.1 ≠ v.1 ∧ G.Adj v u
            · rw [ite_eq_left h]; exact ite_eq_left ⟨h.1.symm, h.2⟩
            · rw [ite_eq_right h, zero_div]; exact ite_eq_right fun h' => h ⟨h'.1.symm, h'.2⟩
        _ ≤ _ := by linarith
  -- labels of mass zero get a small weight, which then tends to zero
  have key : ∀ ε : ℝ, 0 < ε → 2 * ∏ v, w v ^ (m v / 2) ≤
      ∑ x ∈ transversals G, ∏ r, (m ⟨r, x r⟩ * w ⟨r, x r⟩ + ε) := by
    intro ε hε
    have h2 := sysBound hS (fun v => (m v * w v + ε) / 2) fun v => by
      have := mul_nonneg (h0 v) (hw v).le
      positivity
    have h3 : ∏ v, w v ^ (m v / 2) ≤ ∏ v, ((m v * w v + ε) / 2 / (m v / 2)) ^ (m v / 2) := by
      refine prod_le_prod₀ (fun v _ => rpow_nonneg (hw v).le _) fun v _ => ?_
      rcases (h0 v).eq_or_lt with h | h
      · simp [← h]
      · refine rpow_le_rpow (hw v).le ?_ (by positivity)
        rw [le_div_iff₀ (by positivity)]
        linarith
    have h4 : 2 ^ Fintype.card R * ∑ f ∈ choices (Sigma.fst : (Σ r, L r) → R) H,
        ∏ i, (m (f i) * w (f i) + ε) / 2 =
          ∑ x ∈ transversals G, ∏ r, (m ⟨r, x r⟩ * w ⟨r, x r⟩ + ε) := by
      rw [mul_sum]
      symm
      refine sum_bij (fun x _ r => (⟨r, x r⟩ : Σ r, L r)) (fun x hx => ?_) (fun x _ y _ h => ?_)
        (fun f hf => ?_) fun x _ => ?_
      · have hx := (mem_filter.mp hx).2
        exact mem_choices.mpr ⟨fun i => rfl, fun i j h => hx i j h.1 h.2⟩
      · funext r
        exact eq_of_heq (Sigma.mk.inj (congrFun h r)).2
      · obtain ⟨hf, hadj⟩ := mem_choices.mp hf
        have h5 : ∀ r, ∃ a : L r, f r = ⟨r, a⟩ := fun r => by
          have h6 := hf r
          rcases h7 : f r with ⟨s, a⟩
          rw [h7] at h6
          obtain rfl : s = r := h6
          exact ⟨a, rfl⟩
        choose x hx using h5
        refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun i j hij h => ?_⟩, funext fun r => (hx r).symm⟩
        refine hadj i j ?_
        rw [hx, hx]
        exact ⟨hij, h⟩
      · rw [prod_div_distrib, prod_const, card_univ, mul_div_cancel₀ _ (by positivity)]
    rw [h4] at h2
    exact (mul_le_mul_of_nonneg_left h3 zero_le_two).trans h2
  have cont : Continuous fun ε : ℝ =>
      ∑ x ∈ transversals G, ∏ r, (m ⟨r, x r⟩ * w ⟨r, x r⟩ + ε) := by fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall key)

/-- Theorem 8.5: the count. -/
theorem components [Nonempty R] {d : ℕ} (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (links : ∀ v a b, a.1 ≠ v.1 → b.1 ≠ v.1 → a.1 ≠ b.1 → G.Adj v a → G.Adj v b → G.Adj a b)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    2 * d ^ Fintype.card R ≤ #(transversals G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero, mul_zero]
    exact Nat.zero_le _
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := components_weights (G := G) (m := fun _ => 1 / d) (w := fun _ => 1) links
    (fun _ => by positivity) (fun r => by
      rw [sum_const, card_univ, rows, nsmul_eq_mul]
      push_cast
      field_simp) (fun v => by
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one d0]
      exact_mod_cast degree v) fun _ => one_pos
  simp only [one_rpow, prod_const_one, mul_one, prod_const, card_univ, sum_const,
    nsmul_eq_mul, one_div, inv_pow] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos d0 _)] at h
  exact_mod_cast h

end WeightedClasses
