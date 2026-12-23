module

public import WeakLinks.Hits
import WeakLinks.Tilt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good draws

We add the draws one at a time. After every step the draws have no conflicts inside, there is no
bad walk, no point has too many neighbours, and the averages over complete blocks are right. Each of
these can fail only with small probability in the sense of Lemma A (`budget_goodDraws`).
-/

@[expose] public noncomputable section

namespace WeakLinks

open Finset hiding expect
open Real ProductLaw
open scoped Classical

variable {R B : Type} [Fintype R] {d m k : ℕ} {G : SimpleGraph (R × Fin (2 * d))}
  {b : R → B} {F δ η τ l V : ℝ} {ν f : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ}

/-- The requirements on the draws in `S`. -/
structure GoodDraws (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
    (ν f : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ) (η : ℝ) (S : Finset (B × Fin m))
    (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) : Prop where
  proper : ∀ c ∈ S, Proper G b c.1 (x c)
  walks : ¬HasBadWalk (sampleGraph G b x) (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ S)
  degree_le : ∀ p : R × Fin m, (b p.1, p.2) ∈ S →
    ∑ c ∈ S, (hits G b (label b x p) c.1 (x c) : ℝ) ≤ (theta G b (label b x p) + η) * m / 2
  mean_ge : ∀ β, (∀ t, (β, t) ∈ S) →
    ∑ y, ν β y * f β y - η ≤ (∑ t, f β (x (β, t))) / m

/-! ## The requirements depend only on the draws in the set -/

omit [Fintype R] in
theorem label_congr {S : Finset (B × Fin m)}
    {x y : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)} (h : ∀ c ∈ S, x c = y c)
    {p : R × Fin m} (hp : (b p.1, p.2) ∈ S) : label b x p = label b y p := by
  unfold label
  rw [h _ hp]

omit [Fintype R] in
theorem HasBadWalk.congr {S : Finset (B × Fin m)}
    {x y : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)} (h : ∀ c ∈ S, x c = y c)
    (hx : HasBadWalk (sampleGraph G b x) (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ S)) :
    HasBadWalk (sampleGraph G b y) (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ S) := by
  have adj : ∀ p q : R × Fin m, (b p.1, p.2) ∈ S → (b q.1, q.2) ∈ S →
      (sampleGraph G b x).Adj p q → (sampleGraph G b y).Adj p q := fun p q hp hq hpq ↦
    ⟨hpq.1, by rw [← label_congr h hp, ← label_congr h hq]; exact hpq.2⟩
  obtain ⟨n, hn, a, c, hT, hw⟩ := hx
  exact ⟨n, hn, a, c, hT, hw.same, hw.injective,
    fun j ↦ adj _ _ (hT _).2 (hT _).1 (hw.next j), adj _ _ (hT _).2 (hT _).1 hw.close, hw.change⟩

omit [Fintype R] in
theorem HasBadWalk.mono {S T : Finset (B × Fin m)} (h : S ⊆ T) {H : SimpleGraph (R × Fin m)}
    (hx : HasBadWalk H (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ S)) :
    HasBadWalk H (fun p ↦ b p.1) (fun p ↦ (b p.1, p.2) ∈ T) := by
  obtain ⟨n, hn, a, c, hT, hw⟩ := hx
  exact ⟨n, hn, a, c, fun j ↦ ⟨h (hT j).1, h (hT j).2⟩, hw⟩

theorem GoodDraws.congr {S : Finset (B × Fin m)}
    {x y : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)} (h : ∀ c ∈ S, x c = y c)
    (hx : GoodDraws G b ν f η S x) : GoodDraws G b ν f η S y where
  proper c hc := h c hc ▸ hx.proper c hc
  walks hy := hx.walks (hy.congr fun c hc ↦ (h c hc).symm)
  degree_le p hp := by
    rw [← label_congr h hp]
    refine le_trans (le_of_eq (sum_congr rfl fun c hc ↦ ?_)) (hx.degree_le p hp)
    rw [h c hc]
  mean_ge β hβ := by
    rw [← sum_congr rfl fun t _ ↦ congrArg (f β) (h (β, t) (hβ t))]
    exact hx.mean_ge β hβ

theorem hereditary_goodDraws (hm : 0 < m) :
    Hereditary (GoodDraws (m := m) G b ν f η) where
  empty x := by
    refine ⟨fun c hc ↦ absurd hc (notMem_empty c), fun h ↦ ?_, fun p hp ↦ absurd hp
      (notMem_empty _), fun β hβ ↦ absurd (hβ ⟨0, hm⟩) (notMem_empty _)⟩
    obtain ⟨n, hn, a, c, hT, hw⟩ := h
    exact notMem_empty _ (hT 0).1
  mono S T hST x h := by
    refine ⟨fun c hc ↦ h.proper c (hST hc), fun hS ↦ h.walks (hS.mono hST), fun p hp ↦ ?_,
      fun β hβ ↦ h.mean_ge β fun t ↦ hST (hβ t)⟩
    exact (sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (h.degree_le p (hST hp))
  dep S x y h := ⟨fun hx ↦ hx.congr h, fun hy ↦ hy.congr fun c hc ↦ (h c hc).symm⟩

/-! ## The four kinds of failures -/

section
variable [Fintype B] {S : Finset (B × Fin m)} {i : B × Fin m}

/-- The new draw has a conflict inside. -/
theorem covers_improper (hd : 0 < d) (hF : 1 ≤ F) (hδ : 0 ≤ δ)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (hν : ∀ β, IsBlockLaw G b F (δ * d) β (ν β))
    (hi : i ∈ S) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i (fun x ↦ ¬Proper G b i.1 (x i))
      (exp τ * (k ^ 2 * (F * δ))) := by
  refine (Covers.of_event {i} (mem_singleton_self i) (singleton_subset_iff.mpr hi)
    fun x y h ↦ by rw [h i (mem_singleton_self i)]).mono (fun _ h ↦ h) ?_
  rw [card_singleton, Nat.cast_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos τ).le
  refine le_of_eq_of_le ?_ (sum_improper_le hd hF hδ (hcard i.1) (hν i.1))
  refine Eq.trans ?_ (expect_apply (isLaws hν) i fun y ↦ if ¬Proper G b i.1 y then 1 else 0)
  exact congrArg (expect _) (funext fun x ↦ ite_congr_iff Iff.rfl)

theorem exponent_le {θ M E : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hl : 0 ≤ l) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hE : E ≤ 1 + η / 2) : E * l * (θ * M / 2) - l * ((θ + η) * M / 2) ≤ -(l * η * M / 4) := by
  have h1 : θ * (E - 1) ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) hθ).trans (mul_le_of_le_one_left (by linarith) hθ1)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ l * M / 2)
  linarith

/-- The exponential moment for the number of neighbours of the label `u`. -/
theorem covers_hits (hd : 0 < d) (hdeg : ∀ v, degree G v ≤ d)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (hν : ∀ β, IsBlockLaw G b F δ β (ν β))
    (hl : 0 ≤ l) (hη : 0 ≤ η) (hlk : exp (τ + l * k) ≤ 1 + η / 2) (u : R × Fin (2 * d))
    {J₀ : Finset (B × Fin m)} (hi : i ∈ J₀) (hJ : J₀ ⊆ S)
    {P : (∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) → Prop}
    {h : (∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) → ℝ} (h0 : ∀ x, 0 ≤ h x)
    (hdep : DependsOn' h J₀)
    (hP : ∀ x, P x → 1 ≤ h x * exp (l * (∑ c ∈ S \ J₀, (hits G b u c.1 (x c) : ℝ) -
      (theta G b u + η) * m / 2))) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i P (exp (τ * #J₀) *
      expect (fun c : B × Fin m ↦ ν c.1) h * exp (-(l * η * m / 4))) := by
  have hw := isLaws (m := m) hν
  refine (Covers.of_tilt hw hi hJ h0 hdep (n := fun c a ↦ (hits G b u c.1 a : ℝ)) (k := k) hl
    (fun _ _ ↦ Nat.cast_nonneg _) (fun c a ↦ hits_le hcard u c.1 a)
    (sum_draws_hits_le hν u _) hP).mono (fun _ h ↦ h) ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (mul_nonneg (exp_pos _).le (expect_nonneg hw h0))
  exact exponent_le (theta_nonneg u) (theta_le_one hd hdeg u) hl (Nat.cast_nonneg m) hη hlk

/-- A point of the new draw has too many neighbours. -/
theorem covers_own_degree (hd : 0 < d) (hdeg : ∀ v, degree G v ≤ d)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (hν : ∀ β, IsBlockLaw G b F δ β (ν β))
    (hl : 0 ≤ l) (hη : 0 ≤ η) (hlk : exp (τ + l * k) ≤ 1 + η / 2) (hi : i ∈ S) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i
      (fun x ↦ ∃ r : {r // b r = i.1}, (theta G b (r.1, x i r) + η) * m / 2 <
        ∑ c ∈ S, (hits G b (r.1, x i r) c.1 (x c) : ℝ))
      (k * (exp τ * exp (-(l * η * m / 4)))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw := isLaws (m := m) hν
  have h1 : ∀ q ∈ (univ : Finset ({r // b r = i.1} × Fin (2 * d))),
      Covers (fun c : B × Fin m ↦ ν c.1) τ S i
        (fun x ↦ x i q.1 = q.2 ∧ (theta G b (q.1.1, q.2) + η) * m / 2 <
          ∑ c ∈ S, (hits G b (q.1.1, q.2) c.1 (x c) : ℝ))
        (exp τ * (1 / (2 * d)) * exp (-(l * η * m / 4))) := by
    intro q _
    refine (covers_hits hd hdeg hcard hν hl hη hlk (q.1.1, q.2) (mem_singleton_self i)
      (singleton_subset_iff.mpr hi) (h := fun x ↦ if x i q.1 = q.2 then 1 else 0)
      (fun x ↦ by split_ifs <;> norm_num)
      (fun x y h ↦ by dsimp only; rw [h i (mem_singleton_self i)])
      (fun x hx ↦ ?_)).mono (fun _ h ↦ h) (le_of_eq ?_)
    · rw [ite_eq_left hx.1, one_mul]
      refine one_le_exp (mul_nonneg hl (sub_nonneg.mpr (hx.2.le.trans (le_of_eq ?_))))
      rw [sdiff_singleton_eq_erase, ← add_sum_erase S _ hi, hits_eq_zero q.1.2, Nat.cast_zero,
        zero_add]
    · rw [card_singleton, Nat.cast_one, mul_one,
        expect_apply hw i fun y ↦ if y q.1 = q.2 then (1 : ℝ) else 0]
      simp only [mul_ite, mul_one, mul_zero]
      rw [(hν i.1).marginal q.1 q.2]
  refine (Covers.exists_mem univ h1).mono (fun x hx ↦ ?_) ?_
  · obtain ⟨r, hr⟩ := hx
    exact ⟨(r, x i r), mem_univ _, rfl, hr⟩
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    calc (Fintype.card {r // b r = i.1} : ℝ) * (2 * d) *
          (exp τ * (1 / (2 * d)) * exp (-(l * η * m / 4))) =
        Fintype.card {r // b r = i.1} * (exp τ * exp (-(l * η * m / 4))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard i.1)) (by positivity)

/-- The new draw contains a neighbour of a point that now has too many neighbours. -/
theorem covers_other_degree (hd : 0 < d) (hdeg : ∀ v, degree G v ≤ d)
    (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k) (hν : ∀ β, IsBlockLaw G b F δ β (ν β))
    (hl : 0 ≤ l) (hη : 0 ≤ η) (hlk : exp (τ + l * k) ≤ 1 + η / 2) (hi : i ∈ S) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i
      (fun x ↦ ∃ p : R × Fin m, (b p.1, p.2) ∈ S.erase i ∧
        ∑ c ∈ S.erase i, (hits G b (label b x p) c.1 (x c) : ℝ) ≤
          (theta G b (label b x p) + η) * m / 2 ∧
        (theta G b (label b x p) + η) * m / 2 < ∑ c ∈ S, (hits G b (label b x p) c.1 (x c) : ℝ))
      (exp (τ * 2) * exp (l * k) * exp (-(l * η * m / 4)) * (m * k)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw := isLaws (m := m) hν
  set a : R × Fin (2 * d) → ℝ := fun u ↦ ∑ y, ν i.1 y * (hits G b u i.1 y : ℝ) with ha
  have ha0 : ∀ u, 0 ≤ a u := fun u ↦
    sum_nonneg fun y _ ↦ mul_nonneg ((hν i.1).nonneg y) (Nat.cast_nonneg _)
  set s : Finset ((R × Fin m) × Fin (2 * d)) := {z | (b z.1.1, z.1.2) ∈ S.erase i} with hs
  set C : ℝ := exp (τ * 2) * exp (l * k) * exp (-(l * η * m / 4)) * (1 / (2 * d)) with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : ∀ z ∈ s, Covers (fun c : B × Fin m ↦ ν c.1) τ S i
      (fun x ↦ x (b z.1.1, z.1.2) ⟨z.1.1, rfl⟩ = z.2 ∧
        ∑ c ∈ S.erase i, (hits G b (z.1.1, z.2) c.1 (x c) : ℝ) ≤
          (theta G b (z.1.1, z.2) + η) * m / 2 ∧
        (theta G b (z.1.1, z.2) + η) * m / 2 < ∑ c ∈ S, (hits G b (z.1.1, z.2) c.1 (x c) : ℝ))
      (C * a (z.1.1, z.2)) := by
    intro z hz
    obtain ⟨hne, hzS⟩ := mem_erase.mp (mem_filter.mp hz).2
    set c₀ : B × Fin m := (b z.1.1, z.1.2) with hc₀
    set u : R × Fin (2 * d) := (z.1.1, z.2) with hu
    let g₁ (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) : ℝ :=
      if x (b z.1.1, z.1.2) ⟨z.1.1, rfl⟩ = z.2 then 1 else 0
    let g₂ (x : ∀ c : B × Fin m, {r // b r = c.1} → Fin (2 * d)) : ℝ := hits G b u i.1 (x i)
    have hg₁ : ∀ x, 0 ≤ g₁ x := fun x ↦ by unfold g₁; split_ifs <;> norm_num
    have dep₁ : DependsOn' g₁ {c₀} := fun x y h ↦ by
      unfold g₁
      rw [h _ (mem_singleton_self c₀)]
    have dep₂ : DependsOn' g₂ {i} := fun x y h ↦ by
      unfold g₂
      rw [h i (mem_singleton_self i)]
    have hsub : ({c₀, i} : Finset (B × Fin m)) ⊆ S :=
      insert_subset hzS (singleton_subset_iff.mpr hi)
    refine (covers_hits hd hdeg hcard hν hl hη hlk u (mem_insert_of_mem (mem_singleton_self i))
      hsub (h := fun x ↦ exp (l * k) * (g₁ x * g₂ x))
      (fun x ↦ mul_nonneg (exp_pos _).le (mul_nonneg (hg₁ x) (Nat.cast_nonneg _)))
      (fun x y h ↦ ?_) (fun x hx ↦ ?_)).mono (fun _ h ↦ h) (le_of_eq ?_)
    · dsimp only
      rw [dep₁ x y fun c hc ↦ h c (by rw [mem_singleton.mp hc]; exact mem_insert_self _ _),
        dep₂ x y fun c hc ↦ h c (mem_insert_of_mem hc)]
    · obtain ⟨hx1, hx2, hx3⟩ := hx
      have h2 : ∑ c ∈ S, (hits G b u c.1 (x c) : ℝ) =
          g₂ x + ∑ c ∈ S \ {c₀, i}, (hits G b u c.1 (x c) : ℝ) := by
        rw [← sum_sdiff hsub, sum_pair hne, hits_eq_zero (u := u) (β := c₀.1) rfl, Nat.cast_zero,
          zero_add, add_comm]
      have h3 : 1 ≤ g₂ x := by
        rw [← add_sum_erase S _ hi] at hx3
        have h4 : (0 : ℝ) < hits G b u i.1 (x i) := by linarith
        exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h4)
      have h4 : g₂ x ≤ k := hits_le hcard u i.1 (x i)
      have h5 : g₁ x = 1 := ite_eq_left hx1
      rw [h5, one_mul, mul_right_comm, ← exp_add]
      refine one_le_mul_of_one_le_of_one_le (one_le_exp ?_) h3
      rw [← mul_add]
      exact mul_nonneg hl (by linarith)
    · have h2 : expect (fun c : B × Fin m ↦ ν c.1) g₁ = 1 / (2 * d) :=
        (congrArg (expect _) (funext fun x ↦ ite_congr_iff Iff.rfl)).trans (prob_shows hν z)
      have h3 : expect (fun c : B × Fin m ↦ ν c.1) g₂ = a u :=
        expect_apply hw i fun y ↦ (hits G b u i.1 y : ℝ)
      rw [expect_const_mul, expect_mul hw dep₁ dep₂ (disjoint_singleton.mpr hne), h2, h3,
        card_pair hne, hC]
      push_cast
      ring
  refine (Covers.exists_mem s h1).mono (fun x hx ↦ ?_) ?_
  · obtain ⟨p, hp, h2, h3⟩ := hx
    exact ⟨(p, (label b x p).2), mem_filter.mpr ⟨mem_univ _, hp⟩, rfl, h2, h3⟩
  · have h2 : ∑ z : (R × Fin m) × Fin (2 * d), a (z.1.1, z.2) = m * ∑ u, a u := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      dsimp only
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ∑ u, a u ≤ k * d := sum_labels_hits_le hd hdeg (hcard i.1) (hν i.1)
    calc ∑ z ∈ s, C * a (z.1.1, z.2) ≤ ∑ z : (R × Fin m) × Fin (2 * d), C * a (z.1.1, z.2) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ s) fun z _ _ ↦ mul_nonneg hC0 (ha0 _)
      _ = C * (m * ∑ u, a u) := by rw [← mul_sum, h2]
      _ ≤ C * (m * (k * d)) := by gcongr
      _ = exp (τ * 2) * exp (l * k) * exp (-(l * η * m / 4)) * (m * k) / 2 := by
          rw [hC]
          field_simp
      _ ≤ _ := half_le_self (by positivity)

/-- The average over the block of the new draw is wrong. -/
theorem covers_mean (hm : 0 < m) (hν : ∀ β, IsBlockLaw G b F δ β (ν β)) (hη : 0 ≤ η) (hV : 0 < V)
    (hf : ∀ β y, |f β y| ≤ V) :
    Covers (fun c : B × Fin m ↦ ν c.1) τ S i (fun x ↦ (∀ t, (i.1, t) ∈ S) ∧
      (∑ t, f i.1 (x (i.1, t))) / m < ∑ y, ν i.1 y * f i.1 y - η)
      (exp (τ * m) * exp (-(η ^ 2 * m / (8 * V ^ 2)))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw := isLaws (m := m) hν
  by_cases hS : ∀ t, (i.1, t) ∈ S
  swap
  · exact ⟨Unit, ∅, fun _ ↦ ∅, fun _ _ ↦ 0, by simp, fun x hx ↦ absurd hx.1 hS, by
      rw [sum_empty]; positivity⟩
  let J : Finset (B × Fin m) := univ.image fun t ↦ (i.1, t)
  have hJ : #J = m := by
    rw [card_image_of_injective _ fun t t' h ↦ congrArg Prod.snd h, card_univ, Fintype.card_fin]
  refine (Covers.of_event J (mem_image.mpr ⟨i.2, mem_univ _, rfl⟩) (fun c hc ↦ ?_)
    fun x y h ↦ ?_).mono (fun _ h ↦ h.2) ?_
  · obtain ⟨t, -, rfl⟩ := mem_image.mp hc
    exact hS t
  · rw [sum_congr rfl fun t _ ↦ congrArg (f i.1)
      (h (i.1, t) (mem_image_of_mem _ (mem_univ t)))]
  rw [hJ]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h1 := prob_sum_ge_le hw (univ : Finset (Fin m)) (fun t ↦ {(i.1, t)})
    (fun t _ t' _ hne ↦ disjoint_singleton.mpr fun h ↦ hne (congrArg Prod.snd h))
    (fun t x ↦ -1 * f i.1 (x (i.1, t)))
    (fun t _ x y h ↦ by dsimp only; rw [h _ (mem_singleton_self _)]) hV
    (by positivity : 0 ≤ η * m)
    (fun t _ x ↦ by rw [neg_one_mul, abs_neg]; exact hf _ _) m
    (by rw [card_univ, Fintype.card_fin]) hm
  refine (prob_mono hw fun x hx ↦ ?_).trans (h1.trans (exp_le_exp.mpr (le_of_eq ?_)))
  · have h2 : ∀ t : Fin m, expect (fun c : B × Fin m ↦ ν c.1)
        (fun x ↦ -1 * f i.1 (x (i.1, t))) = -1 * ∑ y, ν i.1 y * f i.1 y := fun t ↦ by
      rw [expect_const_mul]
      exact congrArg (-1 * ·) (expect_apply hw (i.1, t) (f i.1))
    rw [div_lt_iff₀ hm'] at hx
    simp only [h2]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · field_simp

/-- **Adding one draw.** The hypothesis of Lemma A holds if the five bounds add up to little. -/
theorem budget_goodDraws (hd : 0 < d) (hm : 0 < m) (hF : 1 ≤ F) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hdeg : ∀ v, degree G v ≤ d) (hcard : ∀ β, Fintype.card {r // b r = β} ≤ k)
    (hlight : ∀ r s, b r ≠ b s → Light G (δ * d) r s)
    (hν : ∀ β, IsBlockLaw G b F (δ * d) β (ν β)) (hl : 0 ≤ l) (hη : 0 ≤ η)
    (hlk : exp (τ + l * k) ≤ 1 + η / 2) (hV : 0 < V) (hf : ∀ β y, |f β y| ≤ V)
    (hsum : exp τ * (k ^ 2 * (F * δ)) + (walkConst k F * exp (8 * τ) * m ^ 8 * δ +
      (k * (exp τ * exp (-(l * η * m / 4))) +
      (exp (τ * 2) * exp (l * k) * exp (-(l * η * m / 4)) * (m * k) +
      exp (τ * m) * exp (-(η ^ 2 * m / (8 * V ^ 2)))))) ≤ 1 - exp (-τ)) :
    Budget (fun c : B × Fin m ↦ ν c.1) (GoodDraws G b ν f η) τ := by
  intro S i hi
  refine ((covers_improper hd hF hδ hcard hν hi).or
    ((covers_hasBadWalk hd hm hF hδ hτ hdeg hcard hlight hν S i hi).or
    ((covers_own_degree hd hdeg hcard hν hl hη hlk hi).or
    ((covers_other_degree hd hdeg hcard hν hl hη hlk hi).or
    (covers_mean hm hν hη hV hf))))).mono (fun x hx ↦ ?_) hsum
  obtain ⟨h1, h2⟩ := hx
  by_contra h
  push Not at h
  obtain ⟨n1, n2, n3, n4, n5⟩ := h
  refine h2 ⟨fun c hc ↦ ?_, n2 h1.walks, fun p hp ↦ ?_, fun β hβ ↦ ?_⟩
  · by_cases hci : c = i
    · exact hci ▸ n1
    · exact h1.proper c (mem_erase.mpr ⟨hci, hc⟩)
  · by_cases hpi : (b p.1, p.2) = i
    · subst hpi
      exact n3 ⟨p.1, rfl⟩
    · have h3 := mem_erase.mpr ⟨hpi, hp⟩
      exact n4 p h3 (h1.degree_le p h3)
  · by_cases hβi : β = i.1
    · subst hβi
      exact n5 hβ
    · exact h1.mean_ge β fun t ↦ mem_erase.mpr ⟨fun h ↦ hβi (congrArg Prod.fst h), hβ t⟩

end

end WeakLinks
