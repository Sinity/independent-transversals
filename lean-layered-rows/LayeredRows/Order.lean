module

public import WeightedClasses.Core

/-!
# Layers of rows in random order

The rows outside a core `M` are filled layer by layer, and inside every layer in a uniformly random
order. Row `i` has the links `e i` from earlier rows outside its layer and `f i` from its own layer,
and contributes `rowGain (e i) (f i)`.
-/

@[expose] public noncomputable section
open Finset Real
open UnusedClasses (transversals)
open WeightedClasses
open scoped Classical
namespace LayeredRows

/-- What a row contributes to the logarithm of the number of transversals, divided by `d ^ n`. -/
def rowGain (e f : ℝ) : ℝ :=
  if f ≤ 1 then (log (2 - e) + log (2 - e - f)) / 2
  else log ((2 - e) * (2 - e - f)) / 3 + log ((1 - e) * (3 - e - f)) / 6

variable {R : Type*} [Fintype R]

/-- The mean contribution of a row, over all orders and their reverses. -/
theorem sum_log_ge {g : R → ℝ} {i : R} {e f : ℝ} (hi : g i = 0) (nonneg : ∀ j, 0 ≤ g j)
    (le_one : ∀ j, g j ≤ 1) (hf : ∑ j, g j = f) (lt : e + f < 2) :
    Fintype.card (R ≃ Fin (Fintype.card R)) * (2 * rowGain e f) ≤
      ∑ o : R ≃ Fin (Fintype.card R),
        (log (2 - e - ∑ j with o j < o i, g j) + log (2 - e - ∑ j with o i < o j, g j)) := by
  have hs0 : 0 ≤ f := hf ▸ sum_nonneg fun j _ ↦ nonneg j
  set a := 2 - e with ha
  set p := (f ^ 2 - ∑ j, g j ^ 2) / 2 with hp
  set N := Fintype.card (R ≃ Fin (Fintype.card R))
  have h3 (o : R ≃ Fin (Fintype.card R)) : 0 ≤ ∑ j with o j < o i, g j :=
    sum_nonneg fun j _ ↦ nonneg j
  have h4 (o : R ≃ Fin (Fintype.card R)) : 0 ≤ ∑ j with o i < o j, g j :=
    sum_nonneg fun j _ ↦ nonneg j
  have join (o : R ≃ Fin (Fintype.card R)) :
      log (a - ∑ j with o j < o i, g j) + log (a - ∑ j with o i < o j, g j) =
        log (a * (a - f) + (∑ j with o j < o i, g j) * ∑ j with o i < o j, g j) := by
    have h := split_sum hi o
    rw [hf] at h
    rw [← log_mul (by linarith [h4 o]) (by linarith [h3 o])]
    congr 1
    rw [h]
    ring
  simp only [join]
  have a0 : 0 < a := by linarith
  have af : 0 < a - f := by linarith
  have b0 : 0 < a * (a - f) := mul_pos a0 af
  by_cases h1 : f ≤ 1
  · rw [rowGain, ite_eq_left h1, ← ha, mul_div_cancel₀ _ two_ne_zero, ← log_mul a0.ne' af.ne',
      ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun o _ ↦ log_le_log b0 ?_
    linarith [mul_nonneg (h3 o) (h4 o)]
  have h1' : 1 < f := not_le.mp h1
  have term (o : R ≃ Fin (Fintype.card R)) : log (a * (a - f)) +
      (∑ j with o j < o i, g j) * (∑ j with o i < o j, g j) / p *
        (log (a * (a - f) + p) - log (a * (a - f))) ≤
      log (a * (a - f) + (∑ j with o j < o i, g j) * ∑ j with o i < o j, g j) := by
    refine log_add_ge b0 (mul_nonneg (h3 o) (h4 o)) ?_
    have hq := split_sum (f := fun j ↦ g j ^ 2) (i := i) (by simp [hi]) o
    have h5 := sum_sq_le_sq_sum_of_nonneg (s := ({j | o j < o i} : Finset R)) fun j _ ↦ nonneg j
    have h6 := sum_sq_le_sq_sum_of_nonneg (s := ({j | o i < o j} : Finset R)) fun j _ ↦ nonneg j
    rw [hp, hq, ← hf, split_sum hi o]
    linarith
  have mean : ∑ o : R ≃ Fin (Fintype.card R),
      (∑ j with o j < o i, g j) * (∑ j with o i < o j, g j) = N * (p / 3) := by
    rw [sum_before_mul_after hi, hp, hf]
    ring
  have h := sum_le_sum fun o (_ : o ∈ univ) ↦ term o
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← sum_div, mean] at h
  refine le_trans ?_ h
  have hP : f - 1 ≤ p := by
    have := sum_sub_one_le nonneg le_one
    rwa [hf] at this
  have p0 : 0 < p := by linarith
  have c0 : 0 < (1 - e) * (3 - e - f) := mul_pos (by linarith) (by linarith)
  have h7 : log ((1 - e) * (3 - e - f)) ≤ log (a * (a - f) + p) :=
    log_le_log c0 (by rw [ha]; linarith)
  have h9 : N * log (a * (a - f)) + N * (p / 3) / p * (log (a * (a - f) + p) - log (a * (a - f)))
      = N * (2 * (log (a * (a - f)) / 3 + log (a * (a - f) + p) / 6)) := by
    field_simp
    ring
  rw [h9, rowGain, ite_eq_right h1, ← ha]
  gcongr

variable {L : R → Type*} [∀ r, Fintype (L r)]

/-- **Layers after a core.** -/
theorem layers_core (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (size : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (M : Finset R) (layer : R → ℕ) {e f : R → ℝ}
    (he : ∀ i ∉ M, ∑ j ∈ M, D j i + ∑ j ∈ Mᶜ with layer j < layer i, D j i = e i)
    (hf : ∀ i ∉ M, ∑ j ∈ Mᶜ with j ≠ i ∧ layer j = layer i, D j i = f i)
    (le_one : ∀ i ∉ M, ∀ j ∉ M, j ≠ i → layer j = layer i → D j i ≤ 1)
    (lt_two : ∀ i ∉ M, e i + f i < 2) :
    #(transversals (coreGraph G M)) * (d : ℝ) ^ #Mᶜ * exp (∑ i ∈ Mᶜ, rowGain (e i) (f i)) ≤
      #(transversals G) := by
  have hCeq := card_free G size M
  have hMc : Fintype.card R - #M = #Mᶜ := (card_compl M).symm
  rw [hMc] at hCeq
  rcases Nat.eq_zero_or_pos #(transversals (coreGraph G M)) with h0 | core
  · rw [h0]; simp
  rcases Mᶜ.eq_empty_or_nonempty with hM | hM
  · have : M = univ := compl_eq_empty_iff M |>.mp hM
    rw [hM, card_empty, pow_zero, mul_one] at hCeq
    rw [← free_univ G, ← hCeq, hM, this]
    simp
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [Nat.cast_zero, zero_pow (card_pos.mpr hM).ne']
    simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let g (i j : R) : ℝ := if j ∉ M ∧ j ≠ i ∧ layer j = layer i then D j i else 0
  have g0 (i j : R) : 0 ≤ g i j := by
    simp only [g]; split_ifs
    exacts [nonneg j i, le_rfl]
  have gall (i : R) (hi : i ∉ M) : ∑ j, g i j = f i := by
    rw [← hf i hi, sum_filter, ← univ_inter Mᶜ, ← sum_ite_mem]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j ∈ M <;> simp [g, h1]
  -- the rows before `i`, if the order is `o` in every layer
  have gsum (i : R) (P : R → Prop) [DecidablePred P] (B : R → Prop) [DecidablePred B] (hP : ¬P i)
      (hB : ∀ j, B j ↔ layer j < layer i ∨ (layer j = layer i ∧ P j)) :
      ∑ j ∈ Mᶜ with B j, D j i = ∑ j ∈ Mᶜ with layer j < layer i, D j i + ∑ j with P j, g i j := by
    have e1 : ∑ j with P j, g i j = ∑ j ∈ Mᶜ, if layer j = layer i ∧ P j then D j i else 0 := by
      rw [sum_filter, ← univ_inter Mᶜ, ← sum_ite_mem]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : j ∈ M
      · simp [g, h1]
      · by_cases h2 : j = i
        · subst h2; simp [hP]
        · by_cases h3 : P j <;> simp [g, h1, h2, h3]
    rw [e1, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : layer j < layer i
    · simp [hB, h1, h1.ne]
    · simp [hB, h1]
  have part (A : Finset R) (i : R) (hi : i ∉ M) : e i + ∑ j ∈ A, g i j < 2 := by
    have := sum_le_univ_sum_of_nonneg (s := A) (g0 i)
    rw [gall i hi] at this
    linarith [lt_two i hi]
  set C := (#(free G M) : ℝ) with hC
  set T := (#(free G univ) : ℝ) with hT
  have C0 : 0 < C := by
    rw [hC, hCeq]
    exact_mod_cast Nat.mul_pos core (by positivity)
  have order {α : Type} [LinearOrder α] (o : R → α) (ho : Function.Injective o) :
      0 < T ∧ ∑ i ∈ Mᶜ, log (2 - e i - ∑ j with o j < o i, g i j) ≤
        log (T / C * 2 ^ #Mᶜ) := by
    let ρ : R → ℕ ×ₗ α := fun r => toLex (layer r, o r)
    have hρ : Function.Injective ρ := fun r s h => ho (Prod.mk.inj (toLex.injective h)).2
    have before (i : R) (hi : i ∉ M) : ∑ j ∈ M, D j i + ∑ j ∈ Mᶜ with ρ j < ρ i, D j i =
        e i + ∑ j with o j < o i, g i j := by
      rw [gsum i (fun j => o j < o i) (fun j => ρ j < ρ i) (lt_irrefl _)
        (fun j => Prod.Lex.toLex_lt_toLex), ← add_assoc, he i hi]
    have pos (i : R) (hi : i ∈ Mᶜ) : 0 < 2 - e i - ∑ j with o j < o i, g i j := by
      linarith [part {j | o j < o i} i (mem_compl.mp hi)]
    have h := card_free_mul_prod_le hρ G hd size nonneg links M fun i hi => by
      rw [before i hi]
      exact (part _ i hi).le
    have h2 : ∏ i ∈ Mᶜ, ((2 - ∑ j ∈ M, D j i - ∑ j ∈ Mᶜ with ρ j < ρ i, D j i) / 2) =
        (∏ i ∈ Mᶜ, (2 - e i - ∑ j with o j < o i, g i j)) / 2 ^ #Mᶜ := by
      rw [← prod_const, ← prod_div_distrib]
      refine prod_congr rfl fun i hi => ?_
      rw [sub_sub, before i (mem_compl.mp hi), sub_sub]
    rw [h2] at h
    have hprod := prod_pos pos
    refine ⟨(mul_pos C0 (div_pos hprod (by positivity))).trans_le h, ?_⟩
    rw [← log_prod fun i hi => (pos i hi).ne']
    refine log_le_log hprod ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀' C0]
    exact h
  let N := Fintype.card (R ≃ Fin (Fintype.card R))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Fintype.equivFin R⟩)
  have upper : ∑ i ∈ Mᶜ, ∑ o : R ≃ Fin (Fintype.card R),
      (log (2 - e i - ∑ j with o j < o i, g i j) + log (2 - e i - ∑ j with o i < o j, g i j)) ≤
        N * (2 * log (T / C * 2 ^ #Mᶜ)) := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun o _ ↦ ?_
    have before := (order o o.injective).2
    have after := (order (Fin.rev ∘ o) (Fin.rev_injective.comp o.injective)).2
    simp only [Function.comp_apply, Fin.rev_lt_rev] at after
    rw [sum_add_distrib, two_mul]
    exact add_le_add before after
  have lower : ∑ i ∈ Mᶜ, N * (2 * rowGain (e i) (f i)) ≤
      ∑ i ∈ Mᶜ, ∑ o : R ≃ Fin (Fintype.card R),
        (log (2 - e i - ∑ j with o j < o i, g i j) +
          log (2 - e i - ∑ j with o i < o j, g i j)) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_compl] at hi
    refine sum_log_ge (by simp [g]) (g0 i) (fun j => ?_) (gall i hi) (lt_two i hi)
    simp only [g]
    split_ifs with h
    · exact le_one i hi j h.1 h.2.1 h.2.2
    · exact zero_le_one
  have h1 := lower.trans upper
  rw [← mul_sum, ← mul_sum] at h1
  have h2 : ∑ i ∈ Mᶜ, rowGain (e i) (f i) ≤ log (T / C * 2 ^ #Mᶜ) :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hN) two_pos
  have T0 := (order (Fintype.equivFin R) (Equiv.injective _)).1
  have h3 := (le_log_iff_exp_le (by positivity)).mp h2
  rw [div_mul_eq_mul_div, le_div_iff₀' C0, hC, hCeq] at h3
  push_cast at h3
  rw [← free_univ G, ← hT]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ #Mᶜ)
  refine (le_of_eq ?_).trans h3
  rw [mul_pow]
  ring

/-- **Layers.** -/
theorem layers (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (size : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (layer : R → ℕ) {e f : R → ℝ} (he : ∀ i, ∑ j with layer j < layer i, D j i = e i)
    (hf : ∀ i, ∑ j with j ≠ i ∧ layer j = layer i, D j i = f i)
    (le_one : ∀ i j, j ≠ i → layer j = layer i → D j i ≤ 1) (lt_two : ∀ i, e i + f i < 2) :
    (d : ℝ) ^ Fintype.card R * exp (∑ i, rowGain (e i) (f i)) ≤ #(transversals G) := by
  have h := layers_core G size nonneg links ∅ layer (e := e) (f := f)
    (fun i _ => by simpa using he i) (fun i _ => by simpa using hf i)
    (fun i _ j _ => le_one i j) fun i _ => lt_two i
  have h1 : #(transversals (coreGraph G ∅)) = 1 := by
    have h2 := card_free G size ∅
    have h3 : #(free G ∅) = (2 * d) ^ Fintype.card R := by
      simp [free, size]
    have h4 : Fintype.card (∀ r : (∅ : Finset R), L r) = 1 := by simp
    refine le_antisymm (h4 ▸ card_le_univ _) (card_pos.mpr ⟨fun r => absurd r.2 (notMem_empty _),
      mem_filter.mpr ⟨mem_univ _, fun r => absurd r.2 (notMem_empty _)⟩⟩)
  simpa [h1] using h

/-- The layers that arise if, again and again, all rows are removed whose links from the remaining
rows are at most `k`. The rows removed last come first. -/
theorem exists_layers {D : R → R → ℝ} {k : ℝ}
    (degenerate : ∀ A : Finset R, A.Nonempty → ∃ i ∈ A, ∑ j ∈ A with j ≠ i, D j i ≤ k) :
    ∃ layer : R → ℕ, (∀ i, ∑ j with j ≠ i ∧ layer j ≤ layer i, D j i ≤ k) ∧
      ∀ i l, layer i < layer l → k < ∑ j with j ≠ i ∧ layer j ≤ layer l, D j i := by
  suffices h : ∀ A : Finset R, ∃ layer : R → ℕ,
      (∀ i ∈ A, ∑ j ∈ A with j ≠ i ∧ layer j ≤ layer i, D j i ≤ k) ∧
        ∀ i ∈ A, ∀ l ∈ A, layer i < layer l → k < ∑ j ∈ A with j ≠ i ∧ layer j ≤ layer l, D j i by
    obtain ⟨layer, h1, h2⟩ := h univ
    exact ⟨layer, fun i => h1 i (mem_univ i), fun i l => h2 i (mem_univ i) l (mem_univ l)⟩
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨fun _ => 0, by simp, by simp⟩
    let B : Finset R := {i ∈ A | ∑ j ∈ A with j ≠ i, D j i ≤ k}
    have memB : ∀ i, i ∈ B ↔ i ∈ A ∧ ∑ j ∈ A with j ≠ i, D j i ≤ k := fun i => mem_filter
    have hB : A \ B ⊂ A := by
      obtain ⟨i, hi, h⟩ := degenerate A hA
      exact (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨i, hi, fun h' => (Finset.mem_sdiff.mp h').2 ((memB i).mpr ⟨hi, h⟩)⟩
    obtain ⟨layer, h1, h2⟩ := ih _ hB
    let m := A.sup layer + 1
    have lm : ∀ i ∈ A, layer i < m := fun i hi => Nat.lt_succ_of_le (le_sup (f := layer) hi)
    let new : R → ℕ := fun i => if i ∈ B then m else layer i
    have newB : ∀ i ∈ B, new i = m := fun i hi => ite_eq_left hi
    have newA : ∀ i ∉ B, new i = layer i := fun i hi => ite_eq_right hi
    have newle : ∀ i ∈ A, new i ≤ m := fun i hi => by
      by_cases h : i ∈ B
      · exact (newB i h).le
      · rw [newA i h]; exact (lm i hi).le
    have top : ∀ i, ∀ l ∈ B, ∑ j ∈ A with j ≠ i ∧ new j ≤ new l, D j i =
        ∑ j ∈ A with j ≠ i, D j i := fun i l hl => by
      congr 1
      refine filter_congr fun j hj => ?_
      rw [newB l hl]
      exact and_iff_left (newle j hj)
    have low : ∀ i, ∀ l ∈ A \ B, ∑ j ∈ A with j ≠ i ∧ new j ≤ new l, D j i =
        ∑ j ∈ A \ B with j ≠ i ∧ layer j ≤ layer l, D j i := fun i l hl => by
      obtain ⟨hl, hl'⟩ := Finset.mem_sdiff.mp hl
      congr 1
      ext j
      rw [mem_filter, mem_filter, Finset.mem_sdiff, newA l hl']
      by_cases h : j ∈ B
      · rw [newB j h]
        have := lm l hl
        constructor
        · rintro ⟨_, _, h3⟩; omega
        · rintro ⟨⟨_, h3⟩, _⟩; exact absurd h h3
      · rw [newA j h]
        simp [h]
    refine ⟨new, fun i hi => ?_, fun i hi l hl hil => ?_⟩
    · by_cases h : i ∈ B
      · rw [top i i h]; exact ((memB i).mp h).2
      · have hi' := Finset.mem_sdiff.mpr ⟨hi, h⟩
        rw [low i i hi']; exact h1 i hi'
    · have h : i ∉ B := fun h => by
        rw [newB i h] at hil
        exact absurd (newle l hl) hil.not_ge
      by_cases h' : l ∈ B
      · rw [top i l h']
        exact not_le.mp fun h3 => h ((memB i).mpr ⟨hi, h3⟩)
      · have hl' := Finset.mem_sdiff.mpr ⟨hl, h'⟩
        rw [low i l hl']
        rw [newA i h, newA l h'] at hil
        exact h2 i (Finset.mem_sdiff.mpr ⟨hi, h⟩) l hl' hil

end LayeredRows
