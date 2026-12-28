import FourRows.Six

/-! The mixed class: exact margin, six tests, and why five cannot suffice. -/

namespace FourRows

open Finset

namespace Mix

variable (X : Mix)

theorem edges_le : (edges X.graph : ℝ) ≤ 4 * X.n := by
  have r0 := row_le X.rows X.deg (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have r1 := row_le X.rows X.deg (i := 1) (j := 0) (k := 3) (l := 2) (by decide)
  have r2 := row_le X.rows X.deg (i := 2) (j := 0) (k := 1) (l := 3) (by decide)
  have r3 := row_le X.rows X.deg (i := 3) (j := 0) (k := 1) (l := 2) (by decide)
  rw [n_symm _ 1 0] at r1
  rw [n_symm _ 2 0, n_symm _ 2 1] at r2
  rw [n_symm _ 3 0, n_symm _ 3 1, n_symm _ 3 2] at r3
  have es := edges_eq X.rows
  rw [Fintype.card_fin] at r0 r1 r2 r3
  have : (edges X.graph : ℤ) ≤ 4 * X.n := by linarith
  exact_mod_cast this

theorem Δ_eq : 4 * X.Δ = 4 * X.n - edges X.graph := by
  have : (3 * X.n + 2 * X.r : ℝ) = 12 := by exact_mod_cast X.total
  rw [Δ, E_eq]; linarith

theorem Δ_nonneg : 0 ≤ X.Δ := by
  have h1 := X.Δ_eq
  have h2 := X.edges_le
  linarith

theorem paths_le : (paths X.graph + 3 * triangles X.graph : ℝ) ≤ mixed X.graph := by
  obtain ⟨a, b, c, g, e0, -, -, -, -, -, -, e1, -⟩ := core X.rows X.deg
  rw [e0] at e1
  exact_mod_cast e1

theorem squares_le : (4 * squares X.graph : ℝ) ≤ paths X.graph := by
  exact_mod_cast four_squares X.graph

/-- **Exact margin.** `P₂ ≥ T + Z - 6 L`, with room `5/24` when both types occur. -/
theorem margin : X.T + X.Z - 6 * X.L + (if X.r = 3 then 5 / 24 else 0) ≤ X.P := by
  rw [T_eq, Z_eq, L_eq, P_eq]
  obtain ⟨n, r, total, G, dec, rows, deg⟩ := X
  simp only
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (n = 4 ∧ r = 0) ∨ (n = 2 ∧ r = 3) ∨ (n = 0 ∧ r = 6) := by
    omega
  · have h1 := bound rows deg (Fintype.card_fin 4)
    rw [choices_eq G rows deg, Fintype.card_fin] at h1
    have h2 : (2 * triangles G + squares G : ℝ) ≤ 4 ^ 4 - 4 ^ 2 * edges G
        + 4 * (mixed G - triangles G) + opposites G - paths G + squares G - 160 + 8 * edges G
        - 2 * (mixed G - triangles G) := by exact_mod_cast h1
    rw [ite_eq_right (by decide), Nat.cast_zero]
    linarith
  · have h1 := remainder rows deg
    have h2 : (20 * edges G + 3 * (4 * triangles G + paths G) : ℝ)
        ≤ 118 + 3 * (opposites G + 2 * mixed G) := by exact_mod_cast h1
    rw [ite_eq_left rfl, Nat.cast_ofNat]
    linarith
  · have hk : mixed G = 0 := card_eq_zero.2 (eq_empty_of_isEmpty _)
    have hl : ∀ i j, links G i j = 0 := fun i j => card_eq_zero.2 (eq_empty_of_isEmpty _)
    have hm : opposites G = 0 := by simp [opposites, hl]
    have hs : edges G = 0 := by
      have := edges_eq rows
      simp only [FourRows.n, sum_of_isEmpty] at this
      omega
    have ht : triangles G = 0 := by
      have := triangles_eq G rows
      simp only [FourRows.T, sum_of_isEmpty] at this
      omega
    have hh : paths G = 0 := by
      have := paths_eq G
      simp only [p, sum_of_isEmpty] at this
      omega
    have hz : squares G = 0 := by have := four_squares G; omega
    rw [hk, hm, hs, ht, hh, hz, ite_eq_right (by decide)]
    push_cast
    norm_num

/-- The queried inequality on one member of the class. -/
def Holds (a b c d e f : ℝ) : Prop :=
  a * (8 * X.W) + b * (8 * X.T) + c * (16 * X.H) + d * (16 * X.Z) + e * (4 * X.Δ) + f * (81 * X.L)
    ≤ 64 * X.P

/-- The six quantities that a query prices. -/
noncomputable def coord : Fin 6 → ℝ
  | 0 => mixed X.graph - 3 * triangles X.graph - paths X.graph
  | 1 => paths X.graph - 4 * squares X.graph
  | 2 => triangles X.graph
  | 3 => squares X.graph
  | 4 => 4 * X.Δ
  | 5 => X.r / 27

theorem coord_nonneg (i : Fin 6) : 0 ≤ X.coord i := by
  have h1 := X.paths_le
  have h2 := X.squares_le
  have h3 := X.Δ_nonneg
  fin_cases i
  · change (0 : ℝ) ≤ mixed X.graph - 3 * triangles X.graph - paths X.graph; linarith
  · change (0 : ℝ) ≤ paths X.graph - 4 * squares X.graph; linarith
  · exact Nat.cast_nonneg (α := ℝ) _
  · exact Nat.cast_nonneg (α := ℝ) _
  · change (0 : ℝ) ≤ 4 * X.Δ; linarith
  · change (0 : ℝ) ≤ X.r / 27; positivity

/-- The slack of a query as a combination of the six quantities. -/
theorem slack (a b c d e f : ℝ) :
    64 * X.P - (a * (8 * X.W) + b * (8 * X.T) + c * (16 * X.H) + d * (16 * X.Z) + e * (4 * X.Δ)
      + f * (81 * X.L)) = 64 * (X.P - X.T - X.Z + 6 * X.L)
      + (-a) * X.coord 0 + (-(a + c)) * X.coord 1 + (8 - 3 * a - b) * X.coord 2
      + (4 - 4 * a - 4 * c - d) * X.coord 3 + (-e) * X.coord 4
      + (192 - (96 * a + 32 * b + 64 * c + 16 * d + 27 * f)) * X.coord 5 := by
  simp only [coord, W_eq, T_eq, H_eq, Z_eq, L_eq]
  ring

theorem base_nonneg : 0 ≤ X.P - X.T - X.Z + 6 * X.L := by
  have := X.margin
  split_ifs at this <;> linarith

end Mix

/-- The five earlier conditions and the sixth. -/
def Region6 (a b c d e f : ℝ) : Prop :=
  Region a b c d e ∧ 96 * a + 32 * b + 64 * c + 16 * d + 27 * f ≤ 192

/-- A graph of the first model as a member of the mixed class. -/
def Model.toMix (G : Model) : Mix := ⟨4, 0, rfl, G.graph, G.dec, G.rows, G.deg⟩

/-- Six four-cliques, no half-unit label. -/
def sixCliques : Mix := ⟨0, 6, rfl, ⊥, inferInstance, fun _ _ h => h.elim, fun v => v.2.elim0⟩

/-- The six test graphs. -/
def test6 : Fin 6 → Mix := Fin.snoc (fun i : Fin 5 => (test i).toMix) sixCliques

theorem test6_lt (i : Fin 5) : test6 i.castSucc = (test i).toMix := by
  simp [test6]

theorem test6_last : test6 5 = sixCliques := rfl

theorem toMix_holds (a b c d e f : ℝ) (G : Model) :
    G.toMix.Holds a b c d e f ↔ Holds a b c d e G := by
  have h1 := choices_eq G.graph G.rows G.deg
  rw [Fintype.card_fin] at h1
  have h2 : (choices G.graph : ℝ) = 4 ^ 4 - 4 ^ 2 * edges G.graph
      + 4 * (mixed G.graph - triangles G.graph) + opposites G.graph - paths G.graph
      + squares G.graph := by exact_mod_cast h1
  have hr : (G.toMix.r : ℝ) = 0 := by simp [Model.toMix]
  have hn : (G.toMix.n : ℝ) = 4 := by simp [Model.toMix]
  rw [Mix.Holds, Holds, Mix.W_eq, Mix.T_eq, Mix.H_eq, Mix.Z_eq, Mix.L_eq, Mix.P_eq, Mix.Δ_eq, hr, hn]
  rw [value, missing]
  push_cast
  rw [h2]
  change a * (8 * (mixed G.graph / 8 + _)) + b * (8 * (triangles G.graph / 8 + _))
    + c * (16 * (paths G.graph / 16 + _)) + d * (16 * (squares G.graph / 16 + _))
    + e * (4 * 4 - edges G.graph) + _ ≤ 64 * (6 - edges G.graph / 2 - _
      + (opposites G.graph / 16 + edges G.graph * _ / 36 + _)
      + (mixed G.graph - triangles G.graph) / 8 + _ - paths G.graph / 16 - _ + squares G.graph / 16
      + _ + _) ↔ _
  constructor <;> intro h <;> linarith

theorem sixCliques_holds (a b c d e f : ℝ) :
    sixCliques.Holds a b c d e f ↔ 96 * a + 32 * b + 64 * c + 16 * d + 27 * f ≤ 192 := by
  have hs := sixCliques.slack a b c d e f
  have h1 : sixCliques.graph = ⊥ := rfl
  have hk : mixed sixCliques.graph = 0 := by decide
  have ht : triangles sixCliques.graph = 0 := by decide
  have hh : paths sixCliques.graph = 0 := by decide
  have hz : squares sixCliques.graph = 0 := by decide
  have hm : opposites sixCliques.graph = 0 := by decide
  have he : edges sixCliques.graph = 0 := by
    have := edges_eq sixCliques.rows
    have h2 : ∀ i j, FourRows.n sixCliques.graph i j = 0 := fun i j => by
      rw [← links_eq]; revert i j; decide
    simp only [h2] at this
    omega
  have hr : (sixCliques.r : ℝ) = 6 := by simp [sixCliques]
  have hn : (sixCliques.n : ℝ) = 0 := by simp [sixCliques]
  rw [Mix.Holds, Mix.W_eq, Mix.T_eq, Mix.H_eq, Mix.Z_eq, Mix.L_eq, Mix.P_eq, Mix.Δ_eq, hk, ht, hh,
    hz, hm, he, hr, hn]
  push_cast
  constructor <;> intro h <;> linarith

theorem mix_holds_of_region {a b c d e f : ℝ} (h : Region6 a b c d e f) (X : Mix) :
    X.Holds a b c d e f := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hs := X.slack a b c d e f
  have hb := X.base_nonneg
  have := mul_nonneg (neg_nonneg.2 h1) (X.coord_nonneg 0)
  have := mul_nonneg (neg_nonneg.2 h2) (X.coord_nonneg 1)
  have := mul_nonneg (show 0 ≤ 8 - 3 * a - b by linarith) (X.coord_nonneg 2)
  have := mul_nonneg (show 0 ≤ 4 - 4 * a - 4 * c - d by linarith) (X.coord_nonneg 3)
  have := mul_nonneg (neg_nonneg.2 h5) (X.coord_nonneg 4)
  have := mul_nonneg (sub_nonneg.2 h6) (X.coord_nonneg 5)
  rw [Mix.Holds]
  linarith

/-- **Six tests decide every query in the mixed class.** -/
theorem six_decide (a b c d e f : ℝ) :
    (∀ X : Mix, X.Holds a b c d e f) ↔ ∀ i, (test6 i).Holds a b c d e f := by
  refine ⟨fun h i => h _, fun h => mix_holds_of_region ⟨region_of_tests fun i => ?_, ?_⟩⟩
  · have := h i.castSucc
    rwa [test6_lt, toMix_holds] at this
  · exact (sixCliques_holds ..).1 (h 5)

/-- **Coefficient theorem for the mixed class.** -/
theorem panel6 (a b c d e f : ℝ) :
    (∀ X : Mix, X.Holds a b c d e f) ↔ Region6 a b c d e f :=
  ⟨fun h => ⟨(panel ..).1 fun G => (toMix_holds ..).1 (h G.toMix), (sixCliques_holds ..).1 (h _)⟩,
    fun h X => mix_holds_of_region h X⟩

/-- `P₂ ≥ α T + β Z + γ L` throughout the class exactly when `α ≤ 1`, `β ≤ 1` and
`12 α + 3 β + γ ≤ 9`. -/
theorem three_parameters (α β γ : ℝ) :
    (∀ X : Mix, α * X.T + β * X.Z + γ * X.L ≤ X.P) ↔ α ≤ 1 ∧ β ≤ 1 ∧ 12 * α + 3 * β + γ ≤ 9 := by
  have h := panel6 0 (8 * α) 0 (4 * β) 0 (64 * γ / 81)
  have e : ∀ X : Mix, X.Holds 0 (8 * α) 0 (4 * β) 0 (64 * γ / 81) ↔
      α * X.T + β * X.Z + γ * X.L ≤ X.P := fun X => by
    rw [Mix.Holds]; constructor <;> intro h <;> linarith
  simp only [e] at h
  rw [h, Region6, Region]
  constructor
  · rintro ⟨⟨-, -, h3, h4, -⟩, h6⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by norm_num, by norm_num, by linarith, by linarith, le_rfl⟩, by linarith⟩

/-! ### Equality in the margin -/

/-- `(012)(03213)`: a triangle and a five-cycle, vertices `(row, label)`. -/
def sharpEdges : List ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  [((0, 0), (3, 0)), ((0, 0), (3, 1)), ((0, 1), (1, 1)), ((0, 1), (2, 1)), ((1, 0), (2, 0)),
    ((1, 0), (3, 1)), ((1, 1), (2, 1)), ((2, 0), (3, 0))]

def sharpGraph : SimpleGraph (Fin 4 × Fin 2) := SimpleGraph.fromRel fun u v => (u, v) ∈ sharpEdges

instance : DecidableRel sharpGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ sharpEdges ∨ (v, u) ∈ sharpEdges)))

def sharp : Mix := ⟨2, 3, rfl, sharpGraph, inferInstance, by unfold Rows; decide +kernel,
  by decide +kernel⟩

/-- The room `5/24` cannot be increased. -/
theorem margin_sharp : sharp.r = 3 ∧ sharp.P = sharp.T + sharp.Z - 6 * sharp.L + 5 / 24 := by
  have hk : mixed sharpGraph = 7 := by decide +kernel
  have ht : triangles sharpGraph = 1 := by
    rw [triangles_sorted sharpGraph (show Rows sharpGraph from sharp.rows)]; decide +kernel
  have hh : paths sharpGraph = 2 := by decide +kernel
  have hz : squares sharpGraph = 0 := by have := four_squares sharpGraph; omega
  have hm : opposites sharpGraph = 6 := by decide +kernel
  have he : edges sharpGraph = 8 := by
    have := edges_eq sharp.rows
    simp only [← links_eq] at this
    have h2 : links sharpGraph 0 1 + links sharpGraph 0 2 + links sharpGraph 0 3
      + links sharpGraph 1 2 + links sharpGraph 1 3 + links sharpGraph 2 3 = 8 := by decide +kernel
    change (edges sharpGraph : ℤ) = links sharpGraph 0 1 + links sharpGraph 0 2
      + links sharpGraph 0 3 + links sharpGraph 1 2 + links sharpGraph 1 3
      + links sharpGraph 2 3 at this
    omega
  refine ⟨rfl, ?_⟩
  rw [Mix.P_eq, Mix.T_eq, Mix.Z_eq, Mix.L_eq]
  change 6 - (edges sharpGraph : ℝ) / 2 - 4 * ((3 : ℕ) : ℝ) / 3
    + ((opposites sharpGraph : ℝ) / 16 + edges sharpGraph * ((3 : ℕ) : ℝ) / 36
      + ((3 : ℕ) : ℝ) ^ 2 / 27)
    + ((mixed sharpGraph : ℝ) - triangles sharpGraph) / 8 + 8 * ((3 : ℕ) : ℝ) / 27
    - (paths sharpGraph : ℝ) / 16 - 4 * ((3 : ℕ) : ℝ) / 27 + (squares sharpGraph : ℝ) / 16
    + ((3 : ℕ) : ℝ) / 27 + ((3 : ℕ) : ℝ) / 27
    = (triangles sharpGraph : ℝ) / 8 + 4 * ((3 : ℕ) : ℝ) / 27
      + ((squares sharpGraph : ℝ) / 16 + ((3 : ℕ) : ℝ) / 27) - 6 * (((3 : ℕ) : ℝ) / 81) + 5 / 24
  rw [hk, ht, hh, hz, hm, he]
  norm_num

/-! ### Minimality -/

/-- The query with six prescribed slacks. -/
def Query6 (s : Fin 6 → ℝ) (X : Mix) : Prop :=
  X.Holds (-s 0) (8 + 3 * s 0 - s 2) (s 0 - s 1) (4 + 4 * s 1 - s 3) (-s 4)
    ((192 - s 5 - (96 * (-s 0) + 32 * (8 + 3 * s 0 - s 2) + 64 * (s 0 - s 1)
      + 16 * (4 + 4 * s 1 - s 3))) / 27)

theorem query6_false {s : Fin 6 → ℝ} {X : Mix} (h : ¬ Query6 s X) :
    ∑ i, s i * X.coord i < 0 := by
  have hb := X.base_nonneg
  rw [Query6, Mix.Holds, not_le, ← sub_neg, Mix.slack] at h
  simp only [Fin.sum_univ_six]
  linarith

def probe6 (i j : Fin 6) : ℝ := if j = i then -1 else 1

theorem probe6_large {i : Fin 6} {X : Mix} (h : ¬ Query6 (probe6 i) X) (j : Fin 6) (hj : j ≠ i) :
    X.coord j < X.coord i := by
  have h1 := query6_false h
  have h2 : ∑ x, probe6 i x * X.coord x = ∑ x ∈ univ.erase i, X.coord x - X.coord i := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun x hx => by
      rw [probe6, ite_eq_right (ne_of_mem_erase hx), one_mul]]
    simp [probe6]; ring
  have h3 : X.coord j ≤ ∑ x ∈ univ.erase i, X.coord x :=
    single_le_sum (fun x _ => X.coord_nonneg x) (mem_erase.2 ⟨hj, mem_univ j⟩)
  linarith

theorem probe6_fails (i : Fin 6) : ¬ ∀ X : Mix, Query6 (probe6 i) X := by
  intro h
  obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩ := (panel6 ..).1 h
  fin_cases i <;> simp [probe6] at h0 h1 h2 h3 h4 h5 <;> linarith

/-- **Five graphs never suffice in the mixed class.** -/
theorem six_needed (S : Set Mix)
    (hS : ∀ a b c d e f : ℝ, (∀ X ∈ S, X.Holds a b c d e f) → ∀ X : Mix, X.Holds a b c d e f) :
    6 ≤ S.encard := by
  have key : ∀ i, ∃ X ∈ S, ¬ Query6 (probe6 i) X := by
    intro i
    by_contra hc
    push Not at hc
    exact probe6_fails i (hS _ _ _ _ _ _ hc)
  choose g hg hq using key
  have inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h1 := probe6_large (hq i) j (Ne.symm hne)
    have h2 := probe6_large (hq j) i hne
    rw [hij] at h1
    exact lt_asymm h1 h2
  have h1 : (Set.range g).encard = 6 := by
    rw [← Set.image_univ, inj.encard_image]; simp
  rw [← h1]
  exact Set.encard_le_encard (Set.range_subset_iff.2 hg)

end FourRows
