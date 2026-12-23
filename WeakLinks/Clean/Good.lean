module

public import WeakLinks.Clean.Tail
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All requirements together

Each requirement after a batch depends on the picks near one block. So all of them hold together
with a probability that is not too small, and under this condition the averages of functions of a
few picks hardly grow.
-/

@[expose] public noncomputable section

open Finset Real ProductLaw
open scoped Classical

namespace WeakLinks.Sample

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} (X : Sample B V m) {k K : ℕ} {U η ζ : ℝ}
  {col : B → ℕ} {j : ℕ} {O : Finset B} {M : V → ℝ}

/-- The block `β` and the blocks joined to it. -/
def ball (β : B) : Finset B :=
  {γ | γ = β ∨ ∃ p q, X.graph.Adj p q ∧ (X.home p).1 = β ∧ (X.home q).1 = γ}

/-- The blocks at distance at most two from `β`. -/
def ball2 (β : B) : Finset B := (X.ball β).biUnion X.ball

theorem self_mem_ball (β : B) : β ∈ X.ball β := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩

theorem mem_ball_symm {β γ : B} (h : γ ∈ X.ball β) : β ∈ X.ball γ := by
  rcases (mem_filter.mp h).2 with rfl | ⟨p, q, hpq, hp, hq⟩
  · exact X.self_mem_ball γ
  · exact mem_filter.mpr ⟨mem_univ _, .inr ⟨q, p, hpq.symm, hq, hp⟩⟩

theorem mem_ball2_symm {β γ : B} (h : γ ∈ X.ball2 β) : β ∈ X.ball2 γ := by
  obtain ⟨α, h1, h2⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨α, X.mem_ball_symm h2, X.mem_ball_symm h1⟩

theorem ball_subset_ball2 (β : B) : X.ball β ⊆ X.ball2 β :=
  subset_biUnion_of_mem X.ball (X.self_mem_ball β)

theorem hitters_subset_ball (p : V) : X.hitters col j p ⊆ X.ball (X.home p).1 := fun β hβ ↦ by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hβ
  exact mem_filter.mpr ⟨mem_univ _, .inr ⟨p, z, (mem_filter.mp hz).2.1, rfl, rfl⟩⟩

/-- A bound for the number of blocks in a ball. -/
def ballBound (k m : ℕ) : ℕ := 1 + k * m * m

/-- The points of a block. -/
def blockPoints (β : B) : Finset V := {p | (X.home p).1 = β}

variable {X}

theorem Clean.card_blockPoints_le (hX : X.Clean k U η) (β : B) : #(X.blockPoints β) ≤ k * m := by
  have h1 : X.blockPoints β = univ.biUnion fun t ↦ X.points (β, t) := by
    ext p
    simp [blockPoints, points, Prod.ext_iff]
  rw [h1]
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ k fun t _ ↦ hX.card_points_le _).trans ?_)
  simp [mul_comm]

theorem Clean.card_adj_le (hX : X.Clean k U η) (hη' : η ≤ 1 / 18) (p : V) :
    #{q | X.graph.Adj p q} ≤ m := by
  have h1 := hX.degree_le p
  have h2 : (X.θ p + η) * m ≤ 2 * m :=
    mul_le_mul_of_nonneg_right (by linarith [hX.θ_le_one p]) (Nat.cast_nonneg m)
  exact_mod_cast (h1.trans (by linarith) : (#{q | X.graph.Adj p q} : ℝ) ≤ m)

theorem Clean.card_ball_le (hX : X.Clean k U η) (hη' : η ≤ 1 / 18) (β : B) :
    #(X.ball β) ≤ ballBound k m := by
  have h1 : X.ball β ⊆ {β} ∪ (X.blockPoints β).biUnion fun p ↦
      ({q | X.graph.Adj p q} : Finset V).image fun q ↦ (X.home q).1 := by
    intro γ hγ
    rcases (mem_filter.mp hγ).2 with rfl | ⟨p, q, hpq, hp, hq⟩
    · exact mem_union_left _ (mem_singleton_self _)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩,
        mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hpq⟩, hq⟩⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_singleton β).le (card_biUnion_le.trans ?_)))
  refine (sum_le_card_nsmul _ _ m fun p _ ↦ card_image_le.trans (hX.card_adj_le hη' p)).trans ?_
  exact Nat.mul_le_mul_right m (hX.card_blockPoints_le β)

theorem Clean.card_ball2_le (hX : X.Clean k U η) (hη' : η ≤ 1 / 18) (β : B) :
    #(X.ball2 β) ≤ ballBound k m ^ 2 := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun γ _ ↦ hX.card_ball_le hη' γ).trans ?_)
  rw [smul_eq_mul, sq]
  exact Nat.mul_le_mul_right _ (hX.card_ball_le hη' β)

/-! ## The bad events -/

/-- One event for each block and test function, for each point and colour, and for each point. -/
abbrev Index (B V : Type) (K : ℕ) : Type := (B × Fin 3) ⊕ (V × Fin K) ⊕ V

variable (X) in
/-- The block near which the event happens. -/
def center : Index B V K → B
  | .inl (β, _) => β
  | .inr (.inl (p, _)) => (X.home p).1
  | .inr (.inr p) => (X.home p).1

variable (X) in
/-- A requirement for the state after batch `j` fails. -/
def Bad (col : B → ℕ) (j : ℕ) (O : Finset B) (M : V → ℝ) (k : ℕ) (η : ℝ) :
    Index B V K → (B → Fin m) → Prop
  | .inl (β, i), x => η / K <
      |mean (fun c ↦ X.mass (X.nextFactor col j M x) c * X.test i c) β -
        mean (fun c ↦ X.mass M c * X.test i c) β|
  | .inr (.inl (p, l)), x =>
      ∑ z ∈ X.nbrs col l p, ∏ q ∈ (X.points (X.home z)).erase z, M q + η * m / K ^ 2 <
        ∑ z ∈ X.nbrs col l p, ∏ q ∈ (X.points (X.home z)).erase z, X.nextFactor col j M x q
  | .inr (.inr p), x => (2 * k + 2) * m / K ^ 2 <
      (#{z ∈ X.nbrs col j p | (X.home z).1 ∈ X.nextOpen col j O x} : ℝ)

variable (X) in
theorem bad_congr (e : Index B V K) {x y : B → Fin m}
    (h : ∀ β ∈ X.ball2 (X.center e), x β = y β) :
    X.Bad col j O M k η e x ↔ X.Bad col j O M k η e y := by
  have factor : ∀ q, (X.home q).1 ∈ X.ball (X.center e) →
      ∀ β ∈ X.hitters col j q, x β = y β := fun q hq β hβ ↦
    h β (mem_biUnion.mpr ⟨_, hq, X.hitters_subset_ball q hβ⟩)
  have near : ∀ p l, ∀ z ∈ X.nbrs col l p, (X.home z).1 ∈ X.ball (X.home p).1 := fun p l z hz ↦
    mem_filter.mpr ⟨mem_univ _, .inr ⟨p, z, (mem_filter.mp hz).2.1, rfl, rfl⟩⟩
  rcases e with ⟨β, i⟩ | ⟨p, l⟩ | p
  · have h1 : ∀ t, X.mass (X.nextFactor col j M x) (β, t) =
        X.mass (X.nextFactor col j M y) (β, t) := fun t ↦ by
      refine prod_congr rfl fun q hq ↦ X.nextFactor_congr (factor q ?_)
      rw [show X.home q = (β, t) from (mem_filter.mp hq).2]
      exact X.self_mem_ball β
    simp only [Bad, mean, h1]
  · have h1 : ∀ z ∈ X.nbrs col l p, ∏ q ∈ (X.points (X.home z)).erase z, X.nextFactor col j M x q =
        ∏ q ∈ (X.points (X.home z)).erase z, X.nextFactor col j M y q := fun z hz ↦
      prod_congr rfl fun q hq ↦ X.nextFactor_congr (factor q (by
        rw [(mem_filter.mp (mem_of_mem_erase hq)).2]
        exact near p l z hz))
    simp only [Bad]
    rw [sum_congr rfl h1]
  · have h1 : ∀ z ∈ X.nbrs col j p,
        ((X.home z).1 ∈ X.nextOpen col j O x ↔ (X.home z).1 ∈ X.nextOpen col j O y) := by
      intro z hz
      have h2 : x (X.home z).1 = y (X.home z).1 :=
        h _ (X.ball_subset_ball2 _ (near p j z hz))
      have h3 : X.Dropped col j x (X.home z).1 ↔ X.Dropped col j y (X.home z).1 := by
        unfold Dropped
        rw [h2]
        refine exists_congr fun q ↦ and_congr_right fun hq ↦ X.hit_congr (factor q ?_)
        rw [show X.home q = ((X.home z).1, y (X.home z).1) from (mem_filter.mp hq).2]
        exact near p j z hz
      unfold nextOpen
      rw [mem_filter, mem_filter]
      exact and_congr_right fun _ ↦ imp_congr_right fun _ ↦ h3
    simp only [Bad]
    rw [filter_congr h1]

/-- `m` is large enough for the union bound over all requirements near a block. -/
structure Large (k K m : ℕ) (U η ζ : ℝ) : Prop where
  pos : 0 < m
  two_mul_le : 2 * K ≤ m
  cost_le : 4 * (1 + ζ) * (3 + k * m * K + k * m) * (ballBound k m : ℝ) ^ 4 *
    exp (-(rate k K U η * m)) ≤ log (1 + ζ)

theorem exists_large (k : ℕ) {K : ℕ} (hK : 0 < K) (hU : 0 ≤ U) (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ m₀, ∀ m, m₀ ≤ m → Large k K m U η ζ := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hb : 0 < termBound k U := by unfold termBound; positivity
  have hr : 0 < rate k K U η := by unfold rate; positivity
  set c := rate k K U η with hc
  set A : ℝ := 4 * (1 + ζ) * (3 + k * K + k) * (1 + k) ^ 4 / c ^ 9 with hA
  have h1 : Filter.Tendsto (fun m : ℕ ↦ A * ((c * m) ^ 9 * exp (-(c * m)))) Filter.atTop
      (nhds (A * 0)) :=
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hr)).const_mul A
  rw [mul_zero] at h1
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (h1.eventually_le_const (log_pos (by linarith : 1 < 1 + ζ)))
  refine ⟨max m₀ (2 * K), fun m hm ↦ ?_⟩
  have hm2 : 2 * K ≤ m := (le_max_right _ _).trans hm
  have hm1 : 0 < m := by lia
  refine ⟨hm1, hm2, le_trans ?_ (hm₀ m ((le_max_left _ _).trans hm))⟩
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have h2 : (3 + k * m * K + k * m : ℝ) ≤ (3 + k * K + k) * m := by nlinarith
  have h3 : (ballBound k m : ℝ) ≤ (1 + k) * m ^ 2 := by
    unfold ballBound
    push_cast
    nlinarith [one_le_pow₀ (n := 2) hm']
  calc _ ≤ 4 * (1 + ζ) * ((3 + k * K + k) * m) * ((1 + k) * m ^ 2) ^ 4 * exp (-(c * m)) := by
        gcongr
    _ = _ := by
        rw [hA]
        field_simp

variable (h : X.Inv col j O M k K η) (hX : X.Clean k U η) (hcol : X.Balanced col K η)
  (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K)
include h hX hcol hη hη' hj

theorem Inv.prob_bad_le (hm : Large k K m U η ζ) (e : Index B V K) :
    prob (X.pick col j M) (X.Bad col j O M k η e) ≤ 2 * exp (-(rate k K U η * m)) := by
  have h2 : exp (-(rate k K U η * m)) ≤ 2 * exp (-(rate k K U η * m)) := by
    linarith [exp_pos (-(rate k K U η * m))]
  rcases e with ⟨β, i⟩ | ⟨p, l⟩ | p
  · exact h.prob_mean_le hX hcol hη hη' hj hm.pos β i
  · exact (h.prob_link_le hX hcol hη hη' hj hm.pos p l).trans h2
  · exact (h.prob_dropped_le hX hcol hη hη' hj hm.pos hm.two_mul_le p).trans h2

omit h hcol hη hj in
/-- The number of requirements near a block. -/
theorem Clean.card_near_le (i : B) : #{e : Index B V K | i ∈ X.ball2 (X.center e)} ≤
    ballBound k m ^ 2 * (3 + k * m * K + k * m) := by
  have one : ∀ β, #{e : Index B V K | X.center e = β} ≤ 3 + k * m * K + k * m := by
    intro β
    have h1 : ({e : Index B V K | X.center e = β} : Finset _) ⊆
        (({β} : Finset B) ×ˢ (univ : Finset (Fin 3))).disjSum
          ((X.blockPoints β ×ˢ (univ : Finset (Fin K))).disjSum (X.blockPoints β)) := by
      intro e he
      have he := (mem_filter.mp he).2
      rcases e with ⟨γ, i⟩ | ⟨p, l⟩ | p
      · exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_singleton.mpr he, mem_univ i⟩)
      · exact inr_mem_disjSum.mpr (inl_mem_disjSum.mpr
          (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, mem_univ l⟩))
      · exact inr_mem_disjSum.mpr (inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, he⟩))
    refine (card_le_card h1).trans ?_
    rw [card_disjSum, card_disjSum, card_product, card_product, card_singleton, card_univ,
      card_univ, Fintype.card_fin, Fintype.card_fin, one_mul, ← add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right K (hX.card_blockPoints_le β)) 3)
      (hX.card_blockPoints_le β)
  have h2 : ({e : Index B V K | i ∈ X.ball2 (X.center e)} : Finset _) ⊆
      (X.ball2 i).biUnion fun β ↦ {e : Index B V K | X.center e = β} := fun e he ↦
    mem_biUnion.mpr ⟨X.center e, X.mem_ball2_symm (mem_filter.mp he).2,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card h2).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ fun β _ ↦ one β).trans ?_))
  exact Nat.mul_le_mul_right _ (hX.card_ball2_le hη' i)

/-- **All requirements after a batch** hold on an event that is not too rare, and there the averages
of functions of the picks near one block hardly grow. -/
theorem Inv.exists_good (hlt : ∀ β, col β < K) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hm : Large k K m U η ζ) : ∃ E : (B → Fin m) → Prop,
      (∀ x, E x → X.Inv col (j + 1) (X.nextOpen col j O x) (X.nextFactor col j M x) k K η) ∧
      exp (-(ζ * Fintype.card B)) ≤ prob (X.pick col j M) E ∧
      ∀ β (f : (B → Fin m) → ℝ), (∀ x, 0 ≤ f x) → DependsOn' f (X.ball β) →
        ProductLaw.expect (X.pick col j M) (fun x ↦ if E x then f x else 0) ≤
          (1 + ζ) * ProductLaw.expect (X.pick col j M) f * prob (X.pick col j M) E := by
  have hpick := h.isLaws_pick hη hη' hj.le hm.pos
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr (j.zero_le.trans_lt hj)
  set D : ℝ := ((ballBound k m : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact_mod_cast Nat.le_add_right 1 (k * m * m)
  have hlog : 0 < log (1 + ζ) := log_pos (by linarith)
  have hlog1 : log (1 + ζ) ≤ ζ := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  set τ := log (1 + ζ) / D ^ 2 with hτdef
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ ζ := (div_le_self hlog.le (one_le_pow₀ hD1)).trans hlog1
  have hexp : ∀ n : ℕ, (n : ℝ) ≤ D ^ 2 → exp (τ * n) ≤ 1 + ζ := fun n hn ↦ by
    rw [← exp_log (show 0 < 1 + ζ by linarith), exp_le_exp]
    refine (mul_le_mul_of_nonneg_left hn hτ.le).trans_eq ?_
    rw [hτdef, div_mul_cancel₀ _ (by positivity)]
  have hball2 : ∀ β, (#(X.ball2 β) : ℝ) ≤ D ^ 2 := fun β ↦ by
    rw [hD]
    exact_mod_cast hX.card_ball2_le hη' β
  obtain ⟨hered, budget⟩ := budget_avoid (τ := τ) hpick (X.Bad col j O M k η (K := K))
    (fun e ↦ X.ball2 (X.center e))
    (fun e ↦ ⟨_, X.ball_subset_ball2 _ (X.self_mem_ball (X.center e))⟩)
    (fun e x y hxy ↦ X.bad_congr e hxy) fun i ↦ by
      have h1 : ∑ e : Index B V K with i ∈ X.ball2 (X.center e),
          exp (τ * #(X.ball2 (X.center e))) * prob (X.pick col j M) (X.Bad col j O M k η e) ≤
          D ^ 2 * (3 + k * m * K + k * m) * ((1 + ζ) * (2 * exp (-(rate k K U η * m)))) := by
        refine (sum_le_card_nsmul _ _ _ fun e _ ↦ mul_le_mul (hexp _ (hball2 _))
          (h.prob_bad_le hX hcol hη hη' hj hm e) (prob_nonneg hpick _) (by linarith)).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hD]
        exact_mod_cast hX.card_near_le hη' i
      have h2 : D ^ 2 * (3 + k * m * K + k * m) * ((1 + ζ) * (2 * exp (-(rate k K U η * m)))) ≤
          τ / 2 := by
        rw [hτdef, div_div, le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) hm.cost_le
        ring
      have h3 : τ / 2 ≤ 1 - exp (-τ) := by
        have h4 : exp (-τ) ≤ 1 / (1 + τ) := by
          rw [exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp τ])
        have h5 : 1 / (1 + τ) ≤ 1 - τ / 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      exact h1.trans (h2.trans h3)
  refine ⟨avoid (X.Bad col j O M k η (K := K)) (fun e ↦ X.ball2 (X.center e)) univ,
    fun x hx ↦ ?_, ?_, fun β f hf dep ↦ ?_⟩
  · have ok : ∀ e : Index B V K, ¬X.Bad col j O M k η e x := fun e ↦ hx e (subset_univ _)
    refine ⟨fun β hβ ↦ ?_, h.nextFactor_nonneg hX hcol hη hη' hj hm.pos x,
      h.nextFactor_le hX hcol hη hη' hj hm.pos x,
      h.nextFactor_zero_or_one_le hX hcol hη hη' hj hm.pos x, fun β i ↦ ?_, fun p l hl ↦ ?_,
      fun p l hl ↦ ?_⟩
    · exact mem_filter.mpr ⟨h.mem_open β (Nat.le_of_succ_le hβ), fun hc ↦ by lia⟩
    · have h1 := not_lt.mp (ok (.inl (β, i)))
      have h2 := (abs_sub_le _ _ _).trans (add_le_add h1 (h.mean β i))
      refine h2.trans_eq ?_
      push_cast
      ring
    · by_cases hlK : l < K
      · have h1 := not_lt.mp (ok (.inr (.inl (p, ⟨l, hlK⟩))))
        refine h1.trans ((add_le_add_left (h.link p l (Nat.le_of_succ_le hl)) _).trans_eq ?_)
        push_cast
        field_simp
        ring
      · have h1 : X.nbrs col l p = ∅ := filter_eq_empty_iff.mpr fun z _ hz ↦
          hlK (hz.2 ▸ hlt _)
        rw [h1, sum_empty, card_empty]
        positivity
    · rcases (Nat.lt_succ_iff.mp hl).lt_or_eq with hl | rfl
      · refine le_trans (Nat.cast_le.mpr (card_le_card fun z hz ↦ ?_)) (h.dropped p l hl)
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp (mem_filter.mp hz).2).1⟩
      · exact not_lt.mp (ok (.inr (.inr p)))
  · refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (exp_neg_le_prob hpick hered hτ.le budget)
    exact mul_le_mul_of_nonneg_right hτ1 (Nat.cast_nonneg _)
  · refine (expect_good_le hpick hered hτ.le budget (X.ball β) f hf dep).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hexp _ ?_)
      (expect_nonneg hpick hf)) (prob_nonneg hpick _)
    exact (Nat.cast_le.mpr (card_le_card (X.ball_subset_ball2 β))).trans (hball2 β)

end WeakLinks.Sample
