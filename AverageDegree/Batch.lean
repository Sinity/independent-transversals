module

public import AverageDegree.Rows
public import AverageDegree.Selection

/-!
# One batch

Choose labels in the rows of a set `B` that contains about `1/k` of the neighbours of every label.
Most choices have no conflict and spoil few labels in the other rows, below every degree
threshold. Keeping `t'` survivors of least degree in each other row gives a smaller graph `G'`,
whose average degrees are smaller by the factor `1 - 1/k`, up to a small error.
-/

namespace AverageDegree
open Finset Real Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ}

/-- The graph on the rows outside `B`, where the row `i` keeps the labels `e i x`. -/
def keep (G : SimpleGraph (ι × Fin t)) (B : Finset ι) {t' : ℕ} (e : {i // i ∉ B} → Fin t' → Fin t) :
    SimpleGraph ({i // i ∉ B} × Fin t') :=
  G.comap fun v => (v.1.1, e v.1 v.2)

section keep
variable (G : SimpleGraph (ι × Fin t)) (B : Finset ι) {t' : ℕ}
  (e : {i // i ∉ B} → Fin t' → Fin t)

omit [Fintype ι] in
theorem RowFree.keep {G : SimpleGraph (ι × Fin t)} (hG : RowFree G) : RowFree (keep G B e) :=
  fun _ _ h hu => hG _ _ h (congrArg Subtype.val hu)

omit [Fintype ι] in
theorem ldeg_keep_le (he : ∀ i, Function.Injective (e i)) (v) (j) :
    ldeg (keep G B e) v j ≤ ldeg G (v.1.1, e v.1 v.2) j.1 :=
  card_le_card_of_injOn (e j) (fun y hy => by simpa [keep] using hy) (he j).injOn

theorem deg_keep_add_le (he : ∀ i, Function.Injective (e i)) (v) :
    deg (keep G B e) v + degIn G B (v.1.1, e v.1 v.2) ≤ deg G (v.1.1, e v.1 v.2) := by
  have h1 : deg (keep G B e) v ≤ #{u | G.Adj (v.1.1, e v.1 v.2) u ∧ u.1 ∉ B} := by
    refine card_le_card_of_injOn (fun u => (u.1.1, e u.1 u.2)) (fun u hu => ?_) ?_
    · have := (mem_filter.mp hu).2
      simpa using ⟨this, u.1.2⟩
    · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain rfl := Subtype.ext h.1
      rw [he i h.2]
  have h2 := card_filter_add_card_filter_not
    (s := ({u | G.Adj (v.1.1, e v.1 v.2) u} : Finset (ι × Fin t))) (fun u => u.1 ∈ B)
  rw [filter_filter, filter_filter] at h2
  unfold deg degIn at *
  omega

end keep

private theorem avg_two {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {i j : ι} (hij : i ≠ j) (a b : α) {P : (ι → α) → Prop} (hP : ∀ u, P u ↔ u i = a ∧ u j = b) :
    avg (fun u => if P u then (1 : ℝ) else 0) = 1 / (Fintype.card α : ℝ) ^ 2 := by
  let f : ι → α → ℝ := fun l x => if x = (if l = i then a else b) then 1 else 0
  have h := avg_product {i, j} f
  have hf (l) : avg (f l) = 1 / Fintype.card α := by simp [avg, f]
  rw [prod_pair hij, hf, hf] at h
  rw [show 1 / (Fintype.card α : ℝ) ^ 2 = 1 / Fintype.card α * (1 / Fintype.card α) by ring, ← h]
  congr 1
  funext u
  rw [prod_pair hij]
  simp only [f, ite_true, ite_eq_right hij.symm]
  by_cases h1 : u i = a <;> by_cases h2 : u j = b <;> simp [hP, h1, h2]

/-- Conflicts between two labels in the rows of `B`. -/
private abbrev Conflict (G : SimpleGraph (ι × Fin t)) (B : Finset ι) : Type :=
  {e : ({i // i ∈ B} × Fin t) × ({i // i ∈ B} × Fin t) //
    G.Adj (e.1.1.1, e.1.2) (e.2.1.1, e.2.2)}

private theorem card_conflicts_le (G : SimpleGraph (ι × Fin t)) (B : Finset ι) (i : {i // i ∈ B})
    (R : Finset (Conflict G B))
    (hR : ∀ e ∈ R, i ∈ ({e.1.1.1, e.1.2.1} : Finset {i // i ∈ B})) :
    #R ≤ 2 * ∑ x, degIn G B (i.1, x) := by
  let S := (univ : Finset (Fin t)).sigma fun x => {u | G.Adj (i.1, x) u ∧ u.1 ∈ B}
  have hS : #S = ∑ x, degIn G B (i.1, x) := card_sigma _ _
  have h1 : #{e : Conflict G B | e.1.1.1 = i} ≤ #S := by
    refine card_le_card_of_injOn (fun e => ⟨e.1.1.2, (e.1.2.1.1, e.1.2.2)⟩) ?_ ?_
    · rintro ⟨⟨⟨a, x⟩, b, y⟩, h⟩ he
      obtain rfl : a = i := by simpa using he
      simpa [S] using h
    · rintro ⟨⟨⟨a, x⟩, b, y⟩, h⟩ he ⟨⟨⟨a', x'⟩, b', y'⟩, h'⟩ he' heq
      obtain rfl : a = i := by simpa using he
      obtain rfl : a' = a := by simpa using he'
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      obtain ⟨rfl, hb, rfl⟩ := heq
      obtain rfl := Subtype.ext hb
      rfl
  have h2 : #{e : Conflict G B | e.1.2.1 = i} ≤ #S := by
    refine card_le_card_of_injOn (fun e => ⟨e.1.2.2, (e.1.1.1.1, e.1.1.2)⟩) ?_ ?_
    · rintro ⟨⟨⟨a, x⟩, b, y⟩, h⟩ he
      obtain rfl : b = i := by simpa using he
      simpa [S] using h.symm
    · rintro ⟨⟨⟨a, x⟩, b, y⟩, h⟩ he ⟨⟨⟨a', x'⟩, b', y'⟩, h'⟩ he' heq
      obtain rfl : b = i := by simpa using he
      obtain rfl : b' = b := by simpa using he'
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      obtain ⟨rfl, hb, rfl⟩ := heq
      obtain rfl := Subtype.ext hb
      rfl
  have h3 : R ⊆ ({e | e.1.1.1 = i} : Finset (Conflict G B)) ∪
      ({e | e.1.2.1 = i} : Finset (Conflict G B)) := by
    intro e he
    have := hR e he
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mem_union] at this ⊢
    exact this.imp Eq.symm Eq.symm
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  omega

/-- The number of labels of degree less than `h` in the row `j` that a chosen label spoils. -/
private def spoil (G : SimpleGraph (ι × Fin t)) (B : Finset ι) {Δ : ℕ}
    (j : {i // i ∉ B} × Fin (Δ + 2)) (i : {i // i ∈ B}) (x : Fin t) : ℝ :=
  #{y | deg G (j.1.1, y) < j.2 ∧ G.Adj (i.1, x) (j.1.1, y)}

private theorem avg_spoil [Nonempty (Fin t)] (G : SimpleGraph (ι × Fin t)) (B : Finset ι) {Δ : ℕ}
    (j : {i // i ∉ B} × Fin (Δ + 2)) :
    avg (load (spoil G B j)) =
      (∑ y with deg G (j.1.1, y) < j.2, (degIn G B (j.1.1, y) : ℝ)) / t := by
  have h (y) : (degIn G B (j.1.1, y) : ℝ) =
      ∑ i : {i // i ∈ B}, ∑ x, if G.Adj (i.1, x) (j.1.1, y) then (1 : ℝ) else 0 := by
    rw [degIn_eq_sum, ← sum_coe_sort B]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [ldeg, G.adj_comm (j.1.1, y), sum_boole]
  rw [avg_load]
  simp only [avg, Fintype.card_fin, ← sum_div, h]
  congr 1
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole, filter_filter]
  unfold spoil
  congr!

/-- The choices in `B` that have no conflict and spoil few labels in every other row, below every
degree threshold. -/
private def good (G : SimpleGraph (ι × Fin t)) (B : Finset ι) (Δ : ℕ) (θ e : ℝ) :
    Finset ({i // i ∈ B} → Fin t) :=
  {u | (∀ i j, ¬ G.Adj (i.1, u i) (j.1, u j)) ∧ ∀ j : {i // i ∉ B} × Fin (Δ + 2),
    load (spoil G B j) u ≤ θ * #{y | deg G (j.1.1, y) < j.2} + e}

private theorem card_good (ht : 3 ≤ t) {G : SimpleGraph (ι × Fin t)} (hrow : RowFree G) {Δ k : ℕ}
    (hΔ : ∀ v, deg G v ≤ Δ) (hk : 0 < k) (B : Finset ι) {L D C A E H η h z q : ℝ} (hA0 : 0 ≤ A)
    (hL : 0 < L) (hl : ∀ v j, (ldeg G v j : ℝ) ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hup : ∀ v, (degIn G B v : ℝ) ≤ deg G v / k + η * D)
    (hE : ∀ v, (degIn G B v : ℝ) ≤ E)
    (hA : ∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ A * t)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hH : exp h * (A / k + η * D) ≤ H) (hHC : H ≤ C * D)
    (hz : 0 ≤ z) (htune : C * (exp z - 1 - z) ≤ η * z / 2)
    (hq : exp (-(η * z / 2) * D / L) ≤ q) (hq1 : q < 1)
    (hsum : 16 * E / t + q * (t * Δ * (Δ + 2)) ≤ h / 2) :
    (t * exp (-h)) ^ #B ≤ #(good G B Δ (H / t) (η * D)) := by
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have ht0 : (0 : ℝ) < t := by have : 0 < t := by omega
                               exact_mod_cast this
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hηD : 0 ≤ η * D := mul_nonneg hη hD
  -- the thresholds and the means
  let T : {i // i ∉ B} × Fin (Δ + 2) → ℝ :=
    fun j => H / t * #{y | deg G (j.1.1, y) < j.2} + η * D
  have hmean (j : {i // i ∉ B} × Fin (Δ + 2)) :
      exp h * avg (load (spoil G B j)) ≤ H / t * #{y | deg G (j.1.1, y) < j.2} := by
    set P : Finset (Fin t) := {y | deg G (j.1.1, y) < j.2}
    have a1 : ∑ y ∈ P, (degIn G B (j.1.1, y) : ℝ) ≤
        (∑ y ∈ P, (deg G (j.1.1, y) : ℝ)) / k + #P * (η * D) := by
      rw [sum_div, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun y _ => hup _
    have a2 : (t : ℝ) * ∑ y ∈ P, (deg G (j.1.1, y) : ℝ) ≤ #P * (A * t) := by
      have := card_mul_sum_lt_le (fun y => deg G (j.1.1, y)) j.2
      rw [Fintype.card_fin] at this
      refine le_trans (by exact_mod_cast this)
        (mul_le_mul_of_nonneg_left (hA _) (Nat.cast_nonneg _))
    have a3 : ∑ y ∈ P, (deg G (j.1.1, y) : ℝ) ≤ #P * A := by
      refine le_of_mul_le_mul_left (a2.trans (le_of_eq ?_)) ht0; ring
    have a4 : ∑ y ∈ P, (degIn G B (j.1.1, y) : ℝ) ≤ #P * (A / k + η * D) := by
      have := div_le_div_of_nonneg_right a3 (show (0 : ℝ) ≤ k by positivity)
      calc _ ≤ _ := a1
        _ ≤ #P * A / k + #P * (η * D) := by linarith
        _ = _ := by ring
    rw [avg_spoil]
    calc exp h * ((∑ y ∈ P, (degIn G B (j.1.1, y) : ℝ)) / t)
        ≤ exp h * (#P * (A / k + η * D) / t) := by gcongr
      _ = (exp h * (A / k + η * D)) * (#P / t) := by ring
      _ ≤ H * (#P / t) := by gcongr
      _ = _ := by ring
  have hcardP (j : {i // i ∉ B} × Fin (Δ + 2)) :
      (#{y | deg G (j.1.1, y) < j.2} : ℝ) ≤ t := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin t)
  have hH0 : 0 ≤ H := le_trans (mul_nonneg (exp_pos _).le (by positivity)) hH
  have hsel := selection (κ := Conflict G B) (τ := {i // i ∉ B} × Fin (Δ + 2))
    (p := 1 / (t : ℝ) ^ 2) (C := C) (b := η) h0 h1
    (fun e u => u e.1.1.1 = e.1.1.2 ∧ u e.1.2.1 = e.1.2.2) (fun e => {e.1.1.1, e.1.2.1})
    (fun e => ⟨insert_nonempty _ _, card_le_two⟩)
    (fun e u v huv => by
      rw [huv e.1.1.1 (by simp), huv e.1.2.1 (by simp)])
    (fun e => by
      have hne : e.1.1.1 ≠ e.1.2.1 := fun h => hrow _ _ e.2 (congrArg Subtype.val h)
      exact (avg_two hne _ _ fun _ => Iff.rfl).trans_le (by rw [Fintype.card_fin])) (by positivity)
    (by rw [← mul_div_assoc, div_lt_one (by positivity)]; nlinarith)
    (spoil G B) T hL
    (fun j i x => ⟨Nat.cast_nonneg _, le_trans (Nat.cast_le.mpr
      (card_le_card fun y hy => by simp at hy ⊢; exact hy.2)) (hl (i.1, x) j.1.1)⟩)
    hD hη hz htune
    (fun j => (hmean j).trans (by
      calc H / t * _ ≤ H / t * t := mul_le_mul_of_nonneg_left (hcardP j) (by positivity)
        _ = H := div_mul_cancel₀ _ ht0.ne'
        _ ≤ _ := hHC))
    (fun j => by have := hmean j; simp only [T]; linarith) hq hq1 (fun i => by
      refine le_trans (add_le_add ?_ ?_) hsum
      · have a2 : ∑ x, (degIn G B (i.1, x) : ℝ) ≤ t * E := by
          refine (sum_le_card_nsmul univ _ E fun x _ => hE _).trans_eq ?_
          simp
        calc _ ≤ 8 * (1 / (t : ℝ) ^ 2) * (2 * (t * E)) := by
              refine mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.mpr
                (card_conflicts_le G B i _ fun e he => (of_mem_filter he :))) ?_) (by positivity)
              push_cast
              linarith
          _ = _ := by field_simp; ring
      · refine mul_le_mul_of_nonneg_left ?_ ((exp_pos _).le.trans hq)
        refine (Nat.cast_le.mpr (card_le_card_of_injOn
          (t := (({v | ldeg G v i.1 ≠ 0} : Finset (ι × Fin t)).image Prod.fst) ×ˢ
            (univ : Finset (Fin (Δ + 2)))) (fun j => (j.1.1, j.2)) ?_ ?_)).trans ?_
        · intro j hj
          obtain ⟨x, hx⟩ := of_mem_filter hj
          obtain ⟨y, hy⟩ := card_ne_zero.mp (Nat.cast_ne_zero.mp hx)
          have hy' := (mem_filter.mp hy).2.2
          refine mem_product.mpr ⟨mem_image.mpr ⟨(j.1.1, y), mem_filter.mpr ⟨mem_univ _, ?_⟩,
            rfl⟩, mem_univ _⟩
          exact card_ne_zero.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hy'.symm⟩⟩
        · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ h
          simp only [Prod.mk.injEq] at h
          rw [Subtype.ext h.1, h.2]
        · have a3 := Nat.mul_le_mul_right (Δ + 2)
            (card_image_le (f := Prod.fst) |>.trans (card_touching_le hΔ i.1))
          rw [card_product, card_univ, Fintype.card_fin]
          exact_mod_cast a3)
  rw [Fintype.card_fin, Fintype.card_of_subtype B (fun _ => Iff.rfl)] at hsel
  refine hsel.trans (Nat.cast_le.mpr (card_le_card fun u hu => ?_))
  obtain ⟨hconf, hload⟩ := of_mem_filter hu
  exact mem_filter.mpr ⟨mem_univ _,
    fun i j hadj => hconf ⟨((i, u i), (j, u j)), hadj⟩ ⟨rfl, rfl⟩, hload⟩

/-- Every good choice extends in at least `Q` ways. -/
private theorem le_card_extensions (ht0 : (0 : ℝ) < t) {G : SimpleGraph (ι × Fin t)}
    (hrow : RowFree G) {Δ k : ℕ} (hΔ : ∀ v, deg G v ≤ Δ) (hk : 0 < k) (B : Finset ι)
    {L D A H η : ℝ} (hl : ∀ v j, (ldeg G v j : ℝ) ≤ L)
    (hlo : ∀ v, (deg G v : ℝ) / k - η * D ≤ degIn G B v)
    (hA : ∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ A * t) (hHt : H ≤ t)
    {t' : ℕ} (ht' : (t' : ℝ) ≤ t - H - η * D) {Q : ℝ}
    (hQ : ∀ G' : SimpleGraph ({i // i ∉ B} × Fin t'), RowFree G' →
      (∀ v, (deg G' v : ℝ) ≤ (1 - 1 / k) * Δ + η * D) → (∀ v j, (ldeg G' v j : ℝ) ≤ L) →
      (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤ (1 - 1 / k) * ((t - H) * A) + t' * (η * D)) →
      Q ≤ count G')
    {u : {i // i ∈ B} → Fin t} (hu : u ∈ good G B Δ (H / t) (η * D)) :
    Q ≤ #{f ∈ ({f | ∀ i j, ¬ G.Adj (i, f i) (j, f j)} : Finset (ι → Fin t)) |
      (fun i : {i // i ∈ B} => f i.1) = u} := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ 1 - 1 / k := sub_nonneg.mpr (div_le_one_of_le₀ hk1 (by positivity))
  obtain ⟨hconf, hload⟩ := of_mem_filter hu
  let X : {i // i ∉ B} → Finset (Fin t) :=
    fun j => univ.biUnion fun i : {i // i ∈ B} => {y | G.Adj (i.1, u i) (j.1, y)}
  have hX (j : {i // i ∉ B}) (h) (hh : h ≤ Δ + 1) :
      (#{y ∈ X j | deg G (j.1, y) < h} : ℝ) ≤ H / t * #{y | deg G (j.1, y) < h} + η * D := by
    refine le_trans ?_ (hload (j, ⟨h, by omega⟩))
    have a1 : ({y ∈ X j | deg G (j.1, y) < h} : Finset (Fin t)) ⊆
        univ.biUnion fun i : {i // i ∈ B} =>
          {y | deg G (j.1, y) < h ∧ G.Adj (i.1, u i) (j.1, y)} := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy1
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, hy2, (mem_filter.mp hi).2⟩⟩
    have a2 := (card_le_card a1).trans card_biUnion_le
    unfold load spoil
    exact_mod_cast a2
  have hθ : H / t ≤ 1 := div_le_one_of_le₀ hHt ht0.le
  choose S hSX hSc hSs _ using fun j : {i // i ∉ B} =>
    exists_survivors (fun y => deg G (j.1, y)) (fun y => hΔ _) (X j) hθ (hX j) (m := t') (by
      rw [Fintype.card_fin]
      refine ht'.trans (le_of_eq ?_)
      field_simp)
  let e : {i // i ∉ B} → Fin t' → Fin t := fun j x => ((S j).equivFinOfCardEq (hSc j)).symm x
  have he (j) : Function.Injective (e j) :=
    Subtype.val_injective.comp (Equiv.injective _)
  have heS (j x) : e j x ∈ S j := (((S j).equivFinOfCardEq (hSc j)).symm x).2
  have hdeg (v) : (deg (keep G B e) v : ℝ) ≤
      (1 - 1 / k) * deg G (v.1.1, e v.1 v.2) + η * D := by
    have a1 : (deg (keep G B e) v : ℝ) + degIn G B (v.1.1, e v.1 v.2) ≤
      deg G (v.1.1, e v.1 v.2) := by exact_mod_cast deg_keep_add_le G B e he v
    have a2 := hlo (v.1.1, e v.1 v.2)
    have a3 : (1 - 1 / (k : ℝ)) * deg G (v.1.1, e v.1 v.2) =
      deg G (v.1.1, e v.1 v.2) - deg G (v.1.1, e v.1 v.2) / k := by ring
    linarith
  refine (hQ (keep G B e) (hrow.keep B e) (fun v => (hdeg v).trans ?_) (fun v j => ?_)
    (fun j => ?_)).trans ?_
  · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (hΔ (v.1.1, e v.1 v.2))) hk0
    linarith
  · exact le_trans (Nat.cast_le.mpr (ldeg_keep_le G B e he v j)) (hl _ _)
  · have a1 : ∑ x, (deg G (j.1, e j x) : ℝ) = ∑ y ∈ S j, (deg G (j.1, y) : ℝ) := by
      rw [← sum_coe_sort (S j)]
      exact Equiv.sum_comp ((S j).equivFinOfCardEq (hSc j)).symm
        (fun y : S j => (deg G (j.1, y.1) : ℝ))
    have a2 : (1 - H / t) * ∑ y, (deg G (j.1, y) : ℝ) ≤ (t - H) * A := by
      refine (mul_le_mul_of_nonneg_left (hA j.1) (sub_nonneg.mpr hθ)).trans (le_of_eq ?_)
      field_simp
    calc ∑ x, (deg (keep G B e) (j, x) : ℝ)
        ≤ ∑ x, ((1 - 1 / (k : ℝ)) * deg G (j.1, e j x) + η * D) := sum_le_sum fun x _ => hdeg _
      _ = (1 - 1 / k) * ∑ y ∈ S j, (deg G (j.1, y) : ℝ) + t' * (η * D) := by
          rw [sum_add_distrib, ← mul_sum, a1]; simp
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left ((hSs j).trans a2) hk0
          linarith
  · refine Nat.cast_le.mpr (card_le_card_of_injOn
      (fun f i => if h : i ∈ B then u ⟨i, h⟩ else e ⟨i, h⟩ (f ⟨i, h⟩)) ?_ ?_)
    · intro f hf
      have hf := (mem_filter.mp hf).2
      have cross (i j) (hi : i ∈ B) (hj : j ∉ B) :
          ¬ G.Adj (i, u ⟨i, hi⟩) (j, e ⟨j, hj⟩ (f ⟨j, hj⟩)) := fun hadj =>
        disjoint_left.mp (hSX ⟨j, hj⟩) (heS _ _)
          (mem_biUnion.mpr ⟨⟨i, hi⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i j => ?_⟩, ?_⟩
      · by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
        · simp only [hi, hj, dite_true]
          exact fun hadj => hconf ⟨i, hi⟩ ⟨j, hj⟩ hadj
        · simp only [hi, hj, dite_true, dite_false]
          exact cross i j hi hj
        · simp only [hi, hj, dite_true, dite_false]
          exact fun hadj => cross j i hj hi hadj.symm
        · simp only [hi, hj, dite_false]
          exact hf ⟨i, hi⟩ ⟨j, hj⟩
      · funext i; simp [i.2]
    · intro f _ f' _ hff
      funext j
      have := congrFun hff j.1
      simp only [j.2, dite_false] at this
      exact he _ this

/-- One batch: the choices in `B` and the transversals of the remaining graph. -/
theorem batch (ht : 3 ≤ t) {G : SimpleGraph (ι × Fin t)} (hrow : RowFree G) {Δ k : ℕ}
    (hΔ : ∀ v, deg G v ≤ Δ) (hk : 0 < k) (B : Finset ι) {L D C A E H η h z q : ℝ} (hA0 : 0 ≤ A)
    (hL : 0 < L) (hl : ∀ v j, (ldeg G v j : ℝ) ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hup : ∀ v, (degIn G B v : ℝ) ≤ deg G v / k + η * D)
    (hlo : ∀ v, (deg G v : ℝ) / k - η * D ≤ degIn G B v)
    (hE : ∀ v, (degIn G B v : ℝ) ≤ E)
    (hA : ∀ i, ∑ x, (deg G (i, x) : ℝ) ≤ A * t)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hH : exp h * (A / k + η * D) ≤ H) (hHt : H ≤ t) (hHC : H ≤ C * D)
    (hz : 0 ≤ z) (htune : C * (exp z - 1 - z) ≤ η * z / 2)
    (hq : exp (-(η * z / 2) * D / L) ≤ q) (hq1 : q < 1)
    (hsum : 16 * E / t + q * (t * Δ * (Δ + 2)) ≤ h / 2)
    {t' : ℕ} (ht' : (t' : ℝ) ≤ t - H - η * D) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ G' : SimpleGraph ({i // i ∉ B} × Fin t'), RowFree G' →
      (∀ v, (deg G' v : ℝ) ≤ (1 - 1 / k) * Δ + η * D) → (∀ v j, (ldeg G' v j : ℝ) ≤ L) →
      (∀ i, ∑ x, (deg G' (i, x) : ℝ) ≤ (1 - 1 / k) * ((t - H) * A) + t' * (η * D)) →
      Q ≤ count G') :
    (t * exp (-h)) ^ #B * Q ≤ count G := by
  let trans : Finset (ι → Fin t) := {f | ∀ i j, ¬ G.Adj (i, f i) (j, f j)}
  have hcard := card_good ht hrow hΔ hk B hA0 hL hl hD hη hup hE hA h0 h1 hH hHC hz htune hq hq1
    hsum
  have ht0 : (0 : ℝ) < t := by
    have : 0 < t := by omega
    exact_mod_cast this
  calc (t * exp (-h)) ^ #B * Q ≤ #(good G B Δ (H / t) (η * D)) * Q :=
        mul_le_mul_of_nonneg_right hcard hQ0
    _ = ∑ _u ∈ good G B Δ (H / t) (η * D), Q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ good G B Δ (H / t) (η * D),
          (#{f ∈ trans | (fun i : {i // i ∈ B} => f i.1) = u} : ℝ) :=
        sum_le_sum fun _ hu => le_card_extensions ht0 hrow hΔ hk B hl hlo hA hHt ht' hQ hu
    _ ≤ ∑ u, (#{f ∈ trans | (fun i : {i // i ∈ B} => f i.1) = u} : ℝ) :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    _ = (count G : ℝ) := by
        have := card_eq_sum_card_fiberwise (s := trans) (t := univ)
          (f := fun f => fun i : {i // i ∈ B} => f i.1) (fun _ _ => mem_univ _)
        rw [← Nat.cast_sum, ← this]; rfl

end
end AverageDegree
