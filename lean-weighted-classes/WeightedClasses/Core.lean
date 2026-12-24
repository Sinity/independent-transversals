module

public import UnusedClasses.Count
public import WeightedClasses.Orders

/-!
# A core of arbitrary rows

The rows in `M` are filled first, then the others in a random order (Theorem 3.2 of special
classes). Every label of row `j` has at most `D j i * d` neighbours in row `i`.
-/

@[expose] public noncomputable section
open Finset Real
open UnusedClasses (transversals)
open scoped Classical
namespace WeightedClasses

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The choices of one label from each row without conflicts between the rows in `A`. -/
def free (G : SimpleGraph (Σ r, L r)) (A : Finset R) :
    Finset (∀ r, L r) :=
  {x | ∀ r ∈ A, ∀ s ∈ A, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}

/-- Drawing the label of row `i` a second time. -/
theorem sum_update (i : R) (f : (∀ r, L r) → ℝ) :
    ∑ x, ∑ a, f (Function.update x i a) = Fintype.card (L i) * ∑ x, f x := by
  let e : ((∀ r, L r) × L i) ≃ ((∀ r, L r) × L i) :=
    Function.Involutive.toPerm (fun p ↦ (Function.update p.1 i p.2, p.1 i)) fun p ↦ by simp
  calc ∑ x, ∑ a, f (Function.update x i a) = ∑ p, f (e p).1 :=
        (Fintype.sum_prod_type fun p ↦ f (e p).1).symm
    _ = ∑ p : (∀ r, L r) × L i, f p.1 := e.sum_comp fun p ↦ f p.1
    _ = _ := by simp [Fintype.sum_prod_type, mul_sum]

theorem free_step (G : SimpleGraph (Σ r, L r)) {A : Finset R} {i : R} (hi : i ∉ A)
    {x : ∀ r, L r} (hx : x ∈ free G A) (a : L i) :
    1 - ∑ j ∈ A, (if G.Adj ⟨j, x j⟩ ⟨i, a⟩ then 1 else 0 : ℝ)
      ≤ if Function.update x i a ∈ free G (insert i A) then 1 else 0 := by
  have h0 : ∀ j ∈ A, (0 : ℝ) ≤ if G.Adj ⟨j, x j⟩ ⟨i, a⟩ then 1 else 0 := fun j _ ↦ by
    split_ifs <;> norm_num
  split_ifs with h
  · linarith [sum_nonneg h0]
  obtain ⟨j, hj, hadj⟩ : ∃ j ∈ A, G.Adj ⟨j, x j⟩ ⟨i, a⟩ := by
    by_contra! hn
    refine h (mem_filter.mpr ⟨mem_univ _, fun r hr s hs hrs ↦ ?_⟩)
    have old : ∀ r ∈ A, Function.update x i a r = x r := fun r hr ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hr hi) _ _
    rcases mem_insert.mp hr with rfl | hr' <;> rcases mem_insert.mp hs with rfl | hs'
    · exact absurd rfl hrs
    · rw [Function.update_self, old s hs']
      exact fun h ↦ hn s hs' h.symm
    · rw [Function.update_self, old r hr']
      exact hn r hr'
    · rw [old r hr', old s hs']
      exact (mem_filter.mp hx).2 r hr' s hs' hrs
  have := single_le_sum h0 hj
  rw [ite_eq_left hadj] at this
  linarith

/-- The rows outside `M` are filled in increasing order of `ρ`. -/
theorem card_free_mul_prod_le {α : Type*} [LinearOrder α] {ρ : R → α} (hρ : Function.Injective ρ)
    (G : SimpleGraph (Σ r, L r)) {d : ℕ} (hd : 0 < d) (size : ∀ r, Fintype.card (L r) = 2 * d)
    {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (M : Finset R) (le_two : ∀ i ∉ M, ∑ j ∈ M, D j i + ∑ j ∈ Mᶜ with ρ j < ρ i, D j i ≤ 2) :
    (#(free G M) : ℝ) * ∏ i ∈ Mᶜ, ((2 - ∑ j ∈ M, D j i - ∑ j ∈ Mᶜ with ρ j < ρ i, D j i) / 2) ≤
      #(free G univ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  suffices h : ∀ A ⊆ Mᶜ, (#(free G M) : ℝ) *
      ∏ i ∈ A, ((2 - ∑ j ∈ M, D j i - ∑ j ∈ Mᶜ with ρ j < ρ i, D j i) / 2) ≤
        #(free G (M ∪ A)) by
    simpa using h Mᶜ (Subset.refl _)
  intro A
  induction A using Finset.induction_on_max_value ρ with
  | empty => simp
  | insert i A hi hmax ih =>
    intro hA
    rw [insert_subset_iff, mem_compl] at hA
    have hiA : i ∉ M ∪ A := by simp [hA.1, hi]
    set B := 2 - ∑ j ∈ M, D j i - ∑ j ∈ Mᶜ with ρ j < ρ i, D j i with hB
    have B0 : 0 ≤ B := by linarith [le_two i hA.1]
    have hsum : ∑ j ∈ M ∪ A, D j i ≤ 2 - B := by
      rw [sum_union (disjoint_left.mpr fun j hj hj' => mem_compl.mp (hA.2 hj') hj)]
      have : ∑ j ∈ A, D j i ≤ ∑ j ∈ Mᶜ with ρ j < ρ i, D j i :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨hA.2 hj,
          lt_of_le_of_ne (hmax j hj) (hρ.ne (ne_of_mem_of_not_mem hj hi))⟩) fun j _ _ => nonneg j i
      linarith
    have key : ∀ x, (if x ∈ free G (M ∪ A) then 1 else 0 : ℝ) * (B * d) ≤
        ∑ a, if Function.update x i a ∈ free G (insert i (M ∪ A)) then 1 else 0 := by
      intro x
      split_ifs with hx
      · refine le_trans ?_ (sum_le_sum fun a _ ↦ free_step G hiA hx a)
        rw [sum_sub_distrib, sum_comm, sum_const, card_univ, size, nsmul_eq_mul, one_mul]
        push_cast
        have h1 : ∑ j ∈ M ∪ A, ∑ a, (if G.Adj ⟨j, x j⟩ ⟨i, a⟩ then 1 else 0 : ℝ) ≤
            (∑ j ∈ M ∪ A, D j i) * d := by
          rw [sum_mul]
          refine sum_le_sum fun j hj ↦ ?_
          rw [sum_boole]
          exact links j i (ne_of_mem_of_not_mem hj hiA) (x j)
        have h2 := mul_le_mul_of_nonneg_right hsum hd'.le
        linarith
      · rw [zero_mul]
        exact sum_nonneg fun a _ ↦ by split_ifs <;> norm_num
    have h := sum_le_sum fun x (_ : x ∈ univ) ↦ key x
    rw [sum_update i fun x ↦ if x ∈ free G (insert i (M ∪ A)) then 1 else 0, ← sum_mul, size] at h
    have h' : (#(free G (M ∪ A)) : ℝ) * (B * d) ≤ 2 * d * #(free G (insert i (M ∪ A))) := by
      simpa using h
    have h2 : (#(free G (M ∪ A)) : ℝ) * (B / 2) ≤ #(free G (insert i (M ∪ A))) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * d)
      linarith
    rw [prod_insert hi, union_insert]
    have h3 := mul_le_mul_of_nonneg_right (ih hA.2) (div_nonneg B0 zero_le_two)
    linarith

/-- The graph on the labels of the rows in `M`. -/
def coreGraph (G : SimpleGraph (Σ r, L r)) (M : Finset R) : SimpleGraph (Σ r : M, L r) :=
  G.comap fun v => ⟨v.1, v.2⟩

theorem card_free (G : SimpleGraph (Σ r, L r)) {d : ℕ} (size : ∀ r, Fintype.card (L r) = 2 * d)
    (M : Finset R) :
    #(free G M) = #(transversals (coreGraph G M)) * (2 * d) ^ (Fintype.card R - #M) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ M) L
  have h1 : #(free G M) = #(transversals (coreGraph G M) ×ˢ
      (univ : Finset (∀ r : {r // r ∉ M}, L r))) := by
    refine card_equiv e fun x => ?_
    simp only [free, transversals, mem_filter, mem_univ, true_and, mem_product, and_true]
    exact ⟨fun h r s hrs => h r r.2 s s.2 fun h' => hrs (Subtype.ext h'),
      fun h r hr s hs hrs => h ⟨r, hr⟩ ⟨s, hs⟩ fun h' => hrs (congrArg Subtype.val h')⟩
  rw [h1, card_product, card_univ, Fintype.card_pi]
  simp only [size, prod_const, card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

theorem free_univ (G : SimpleGraph (Σ r, L r)) : free G univ = transversals G := by
  ext x
  simp [free, transversals]

/-- **A core of arbitrary rows.** -/
theorem two_mul_le_of_core (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (size : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    {M : Finset R} (core : 2 * d ^ #M ≤ #(transversals (coreGraph G M))) {e f : R → ℝ}
    (he : ∀ i ∉ M, ∑ j ∈ M, D j i = e i) (hf : ∀ i ∉ M, ∑ j ∈ Mᶜ with j ≠ i, D j i = f i)
    (le_one : ∀ i ∉ M, ∀ j ∉ M, j ≠ i → D j i ≤ 1) (lt_two : ∀ i ∉ M, e i + f i < 2)
    (small : ∀ i ∉ M, f i ≤ 1 → 1 ≤ (2 - e i) * (2 - e i - f i))
    (large : ∀ i ∉ M, 1 < f i →
      1 ≤ (2 - e i) ^ 2 * (2 - e i - f i) ^ 2 * (1 - e i) * (3 - e i - f i)) :
    2 * d ^ Fintype.card R ≤ #(transversals G) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · rcases isEmpty_or_nonempty R with hR | hR
    · rw [eq_empty_of_isEmpty M] at core
      have h1 := card_free G size (∅ : Finset R)
      have h2 : free G ∅ = transversals G := by rw [← free_univ]; congr 1; simp [univ_eq_empty]
      rw [h2] at h1
      rw [h1]
      simpa using core
    · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let g (i j : R) : ℝ := if j ∈ M ∨ j = i then 0 else D j i
  have g0 (i j : R) : 0 ≤ g i j := by
    simp only [g]; split_ifs
    exacts [le_rfl, nonneg j i]
  have gsum (i : R) (p : R → Prop) [DecidablePred p] (hp : ¬p i) :
      ∑ j ∈ Mᶜ with p j, D j i = ∑ j with p j, g i j := by
    rw [sum_filter, sum_filter, ← univ_inter Mᶜ, ← sum_ite_mem]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : j ∈ M
    · simp [g, h1]
    · by_cases h2 : j = i
      · subst h2; simp [hp]
      · simp [g, h1, h2]
  have gall (i : R) (hi : i ∉ M) : ∑ j, g i j = f i := by
    rw [← hf i hi, gsum i (· ≠ i) (by simp), sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [h, g]
  have part (A : Finset R) (i : R) (hi : i ∉ M) : e i + ∑ j ∈ A, g i j < 2 := by
    have := sum_le_univ_sum_of_nonneg (s := A) (g0 i)
    rw [gall i hi] at this
    linarith [lt_two i hi]
  set C := (#(free G M) : ℝ) with hC
  set T := (#(free G univ) : ℝ) with hT
  have hCeq := card_free G size M
  have hMc : Fintype.card R - #M = #Mᶜ := (card_compl M).symm
  have C0 : 0 < C := by
    rw [hC, hCeq]
    have : 0 < #(transversals (coreGraph G M)) := lt_of_lt_of_le (by positivity) core
    exact_mod_cast Nat.mul_pos this (by positivity)
  have order {α : Type} [LinearOrder α] (ρ : R → α) (hρ : Function.Injective ρ) :
      0 < T ∧ ∑ i ∈ Mᶜ, log (2 - e i - ∑ j with ρ j < ρ i, g i j) ≤
        log (T / C * 2 ^ #Mᶜ) := by
    have pos (i : R) (hi : i ∈ Mᶜ) : 0 < 2 - e i - ∑ j with ρ j < ρ i, g i j := by
      linarith [part {j | ρ j < ρ i} i (mem_compl.mp hi)]
    have h := card_free_mul_prod_le hρ G hd size nonneg links M fun i hi => by
      rw [he i hi, gsum i (fun j => ρ j < ρ i) (lt_irrefl _)]
      exact (part _ i hi).le
    have h2 : ∏ i ∈ Mᶜ, ((2 - ∑ j ∈ M, D j i - ∑ j ∈ Mᶜ with ρ j < ρ i, D j i) / 2) =
        (∏ i ∈ Mᶜ, (2 - e i - ∑ j with ρ j < ρ i, g i j)) / 2 ^ #Mᶜ := by
      rw [← prod_const, ← prod_div_distrib]
      refine prod_congr rfl fun i hi => ?_
      rw [he i (mem_compl.mp hi), gsum i (fun j => ρ j < ρ i) (lt_irrefl _)]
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
  have lower : 0 ≤ ∑ i ∈ Mᶜ, ∑ o : R ≃ Fin (Fintype.card R),
      (log (2 - e i - ∑ j with o j < o i, g i j) +
        log (2 - e i - ∑ j with o i < o j, g i j)) := by
    refine sum_nonneg fun i hi => ?_
    rw [mem_compl] at hi
    refine sum_log_nonneg (by simp [g]) (g0 i) (fun j => ?_) ?_ ?_ ?_
    · simp only [g]
      split_ifs with h
      · exact zero_le_one
      · push Not at h
        exact le_one i hi j h.1 h.2
    · rw [gall i hi]; linarith [lt_two i hi]
    · rw [gall i hi]; exact small i hi
    · rw [gall i hi]
      intro h
      refine (large i hi h).trans (le_of_eq ?_)
      ring
  have h0 : 0 ≤ log (T / C * 2 ^ #Mᶜ) := by
    have := lower.trans upper
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hN (mul_neg_of_pos_of_neg two_pos h)
    linarith
  have T0 := (order (Fintype.equivFin R) (Equiv.injective _)).1
  have h1 : 1 ≤ T / C * 2 ^ #Mᶜ := by
    rwa [← log_nonneg_iff (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ C0, one_mul] at h1
  have h2 : #(free G M) ≤ #(free G univ) * 2 ^ #Mᶜ := by
    rw [hC, hT] at h1
    exact_mod_cast h1
  rw [hCeq, hMc, mul_pow, free_univ] at h2
  have h3 : 2 * d ^ #M * d ^ #Mᶜ * 2 ^ #Mᶜ ≤ #(transversals G) * 2 ^ #Mᶜ := by
    refine le_trans ?_ h2
    calc _ = 2 * d ^ #M * (2 ^ #Mᶜ * d ^ #Mᶜ) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ core
  have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
  rwa [mul_assoc, ← pow_add, card_add_card_compl] at h4

/-- The core can be any set of one to seven rows. -/
theorem core_of_le_seven {R : Type} [Fintype R] {L : R → Type} [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) {d : ℕ} (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) {M : Finset R} (hM : M.Nonempty)
    (few : #M ≤ 7) : 2 * d ^ #M ≤ #(transversals (coreGraph G M)) := by
  have : Nonempty M := hM.to_subtype
  have h := UnusedClasses.simple_graph (G := coreGraph G M) (d := d) (fun r => size r)
    (fun v => ?_) univ (by simpa using few) fun r hr => absurd (mem_univ r) hr
  · simpa using h
  · refine le_trans ?_ (degree ⟨v.1, v.2⟩)
    refine card_le_card_of_injOn (fun u => ⟨u.1, u.2⟩) (fun u hu => ?_) fun u _ w _ h => ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨fun h => hu.1 (Subtype.ext h), hu.2⟩
    · obtain ⟨⟨a, ha⟩, b⟩ := u
      obtain ⟨⟨a', ha'⟩, b'⟩ := w
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simpa using h

end WeightedClasses
