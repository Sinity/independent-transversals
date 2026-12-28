import TypesC
import Halve

/-!
# Halving, types and rounds together

The law of the final word, given the numbers. `FinalLaw` is what is claimed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd
namespace Dat
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Dat R V L J)

/-- the functions that are tested in the halving -/
def tests (v : V) : Option (Bool × J) → (R → L) → ℝ
  | .none => fun _ => 1
  | .some (b, j) => fun y => P.f b v y * P.h v j y

/-- the halving belongs to the data -/
structure Fits (H : HS R V L (Option (Bool × J))) (N : ℕ) (d : ℝ) : Prop where
  β : H.β = P.β
  X : ∀ p q, H.X p q ↔ P.X p.1 p.2 q.1 q.2
  S : H.S = P.S
  θ : ∀ r t, H.θ (r, t) = P.θ r t
  μ : H.μ = P.tests
  D : H.D = P.a.D
  k : H.k = P.a.k
  e0 : ∀ j, 0 ≤ H.e j
  g0 : ∀ j, 0 ≤ H.g j
  lam : H.e 0 ≤ P.a.lam
  l : H.δ * P.a.D + H.g 0 ≤ P.a.l
  ζ : H.g 0 ≤ P.a.ζ / 200 * P.a.D
  hd : d = P.a.D * 2 ^ N
  α : ∀ r t, P.S.α r t = 1 / (2 * d)
  tot : ∀ r t, ((univ.filter fun q : R × L => P.X r t q.1 q.2).card : ℝ) ≤ P.θ r t * d
  deg : ∀ r t r', ((univ.filter fun q : R × L => P.X r t q.1 q.2 ∧ q.1 = r').card : ℝ) ≤ H.δ * d

/-- what is claimed for the law of the final word -/
structure FinalLaw (W : ℝ → ℝ) (Γ γ ε' : ℝ) (Λ : (R → L) → ℝ) : Prop where
  nn : ∀ z, 0 ≤ Λ z
  one : ∑ z, Λ z = 1
  ok : ∀ z, Λ z ≠ 0 → ∀ r r', ¬ P.X r (z r) r' (z r')
  den : ∀ z, Λ z ≠ 0 → ∀ v, P.ν v z ≠ 0
  up : ∀ (B : Finset V) (j : V → J) (T : V → Finset R) (z : R → L), (∀ v, T v ⊆ P.Bl v) →
    ∑ x, Λ x * ∏ v ∈ B, (ind (∀ r ∈ T v, x r = z r) * P.h v (j v) x)
      ≤ Γ ^ B.card * ∏ v ∈ B, (P.hh W v (j v) (T v) z * (Real.exp ε' ^ (T v).card
        * ∏ r ∈ T v, P.S.α r (z r)))
  lo : ∀ v y, γ * (1 - ε') * (P.ν v y * ∏ r ∈ P.Bl v, P.S.α r (y r))
    ≤ ∑ x, Λ x * ind (∀ r ∈ P.Bl v, x r = y r)

variable {P}

/-- the weights that belong to a set of alive labels -/
def cs (N : ℕ) (B : Finset (R × L)) (r : R) (t : L) : ℝ := ind ((r, t) ∈ B) * 2 ^ N

namespace Fits
variable {H : HS R V L (Option (Bool × J))} {N : ℕ} {d : ℝ} (F : P.Fits H N d)
include F

lemma d0 : 0 < d := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  rw [F.hd]; positivity

lemma αcs (B : Finset (R × L)) (r : R) (t : L) :
    P.S.α r t * cs N B r t = ind ((r, t) ∈ B) * (1 / (2 * P.a.D)) := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  rw [F.α, F.hd]; unfold cs; field_simp

lemma start : H.Good N univ := by
  have hΔ : H.Δ N = d := by unfold HS.Δ; rw [F.D, F.hd]
  refine ⟨fun v i r hr C hC hrC z hz => ?_, fun p _ => ?_, fun p _ r => ?_⟩
  · have : H.ts N univ r C (H.μ v i) z = H.S.M C (H.μ v i) z := by
      rw [H.S.M_split hrC]
      unfold HS.ts
      refine sum_congr rfl fun t _ => ?_
      rw [ind_true (mem_univ _), one_mul, hΔ, F.S, F.α]
    rw [this, sub_self, abs_zero]; exact F.e0 N
  · have h := F.tot p.1 p.2
    rw [← F.θ, ← hΔ] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_add_of_nonneg_right (F.g0 N)))
    congr 2; ext q; simp only [mem_filter, mem_univ, true_and]; exact F.X p q
  · have h := F.deg p.1 p.2 r
    rw [← hΔ] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_add_of_nonneg_right (F.g0 N)))
    congr 2; ext q; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_left fun _ => F.X p q

lemma tested {B : Finset (R × L)} (G : H.Good 0 B) (v : V) (i : Option (Bool × J)) (w : R → L) :
    P.S.Tested ∅ w (cs N B) (P.Bl v) (P.tests v i) P.a.lam := by
  have hΔ : H.Δ 0 = P.a.D := by unfold HS.Δ; rw [F.D, pow_zero, mul_one]
  intro r hr _ C hC hrC z hz
  have hB : H.Bl v = P.Bl v := by unfold HS.Bl Bl; rw [F.β]
  have h := G.tst v i r (hB ▸ hr) C (hB ▸ hC) hrC z fun r' hr' => by
    by_contra h'
    refine (hz r' hr').2 (notMem_empty _) ?_
    unfold cs; rw [ind_false h', zero_mul]
  refine le_trans (le_of_eq ?_) (h.trans F.lam)
  unfold HS.ts
  rw [hΔ, F.S, F.μ]
  simp only [F.αcs]

lemma lst {B : Finset (R × L)} (G : H.Good 0 B) : P.Lst (cs N B) := by
  have hΔ : H.Δ 0 = P.a.D := by unfold HS.Δ; rw [F.D, pow_zero, mul_one]
  have hc : ∀ {r t}, cs N B r t ≠ 0 → (r, t) ∈ B := fun {r t} h => by
    by_contra h'; refine h ?_; unfold cs; rw [ind_false h', zero_mul]
  refine ⟨fun r t => ?_, fun v w => F.tested G v Option.none w, fun b v j w =>
    F.tested G v (Option.some (b, j)) w, fun r t r' h => ?_, fun r t h => ?_⟩
  · by_cases h : (r, t) ∈ B
    · right; rw [F.αcs, ind_true h, one_mul]
    · left; unfold cs; rw [ind_false h, zero_mul]
  · have h1 := G.deg _ (hc h) r'
    rw [hΔ] at h1
    refine le_trans ?_ (h1.trans F.l)
    have e : ∑ t', ind (cs N B r' t' ≠ 0 ∧ P.X r t r' t')
        = ((univ.filter fun t' => cs N B r' t' ≠ 0 ∧ P.X r t r' t').card : ℝ) := sum_ind _
    rw [e]
    have h2 : ((univ.filter fun t' => cs N B r' t' ≠ 0 ∧ P.X r t r' t').image fun t' => (r', t'))
        ⊆ B.filter fun q => H.X (r, t) q ∧ q.1 = r' := by
      intro q hq
      obtain ⟨t', ht, rfl⟩ := mem_image.1 hq
      have h3 := (mem_filter.1 ht).2
      exact mem_filter.2 ⟨hc h3.1, (F.X _ _).2 h3.2, rfl⟩
    have h4 := card_le_card h2
    rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2] at h4
    exact_mod_cast h4
  · have h1 := G.tot _ (hc h)
    rw [hΔ, F.θ] at h1
    have e : ∑ r', ∑ t', ind (cs N B r' t' ≠ 0 ∧ P.X r t r' t')
        = ((univ.filter fun q : R × L => cs N B q.1 q.2 ≠ 0 ∧ P.X r t q.1 q.2).card : ℝ) := by
      rw [← Fintype.sum_prod_type']
      exact sum_ind fun q : R × L => cs N B q.1 q.2 ≠ 0 ∧ P.X r t q.1 q.2
    rw [e]
    have h2 : (univ.filter fun q : R × L => cs N B q.1 q.2 ≠ 0 ∧ P.X r t q.1 q.2)
        ⊆ B.filter fun q => H.X (r, t) q := fun q hq => by
      have h3 := (mem_filter.1 hq).2
      exact mem_filter.2 ⟨hc h3.1, (F.X _ _).2 h3.2⟩
    have h4 : ((univ.filter fun q : R × L => cs N B q.1 q.2 ≠ 0 ∧ P.X r t q.1 q.2).card : ℝ)
        ≤ (B.filter fun q => H.X (r, t) q).card := by exact_mod_cast card_le_card h2
    have := F.ζ
    linarith

/-- weights of a partial word -/
lemma prod_cs (B : Finset (R × L)) (T : Finset R) (z : R → L) :
    ∏ r ∈ T, P.S.α r (z r) * cs N B r (z r)
      = (1 / (2 * P.a.D)) ^ T.card * ind (T.image (fun r => (r, z r)) ⊆ B) := by
  simp only [F.αcs]
  rw [prod_mul_distrib, prod_const, mul_comm]
  congr 1
  induction T using Finset.induction_on with
  | empty => simp [ind]
  | @insert a T ha ih =>
    rw [prod_insert ha, ih, image_insert, ← ind_and]
    exact ind_congr insert_subset_iff.symm

/-- **The law of the final word.** -/
theorem final (C : P.a.Rare (Fintype.card J)) {W : ℝ → ℝ}
    (hW : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      ∑ i : Fin P.a.T, P.a.ε * (P.a.σ i) ^ (-(θ + P.a.ζ)) ≤ W θ) (hγ : 0 ≤ P.gm) :
    ∃ Λ, P.FinalLaw W (P.Gm C) P.gm H.η Λ := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have hd := F.d0
  obtain ⟨Λ, h0, h1, h2, h3, h4⟩ := H.halve N univ F.start
  have hc : ∀ B, ∃ Λ' : (R → L) → ℝ, (∀ y, 0 ≤ Λ' y) ∧
      (Λ B ≠ 0 → P.Out (cs N B) W (P.Gm C) P.gm Λ') := fun B => by
    by_cases hx : Λ B = 0
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => absurd hx h⟩
    · obtain ⟨Λ', h'⟩ := out_law (F.lst (h2 B hx).1) C hW
      exact ⟨Λ', h'.nn, fun _ => h'⟩
  choose Λ' hn hr using hc
  have hsup : ∀ z, ∑ x, Λ x * Λ' x z ≠ 0 → ∃ x, Λ x ≠ 0 ∧ Λ' x z ≠ 0 := fun z hz => by
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
  have hη := H.η0
  have p2 : (0 : ℝ) < 1 / 2 ^ N := by positivity
  have p2' : (1 : ℝ) / 2 ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  have hα : ∀ (T : Finset R) (z : R → L), ∏ r ∈ T, P.S.α r (z r)
      = (1 / (2 * P.a.D)) ^ T.card * (1 / 2 ^ N) ^ T.card := fun T z => by
    rw [← mul_pow, ← prod_const]
    refine prod_congr rfl fun r _ => ?_
    rw [F.α, F.hd]; field_simp
  have hW0 : ∀ θ, 0 ≤ θ → θ ≤ 1 → 0 ≤ W θ := fun θ a0 a1 =>
    (sum_nonneg fun i _ => mul_nonneg P.a.ε0.le (Real.rpow_nonneg (P.a.σ_pos i.2.le).le _)).trans
      (hW θ a0 a1)
  have hh0 : ∀ v j T z, 0 ≤ P.hh W v j T z := fun v j T z => by
    have A0 : ∀ b, 0 ≤ P.S.M T (fun y => P.f b v y * P.h v j y) z + P.a.ξ (P.Bl v).card := fun b =>
      add_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)) _ _) (P.a.ξ0 _)
    exact add_nonneg (mul_nonneg (mul_nonneg (P.pm0 _ _) (A0 _)) (prod_nonneg fun r _ =>
      hW0 _ (P.θ0 _ _) (P.θ1 _ _))) (mul_nonneg (mul_nonneg (P.pm0 _ _) (A0 _)) (by positivity))
  refine ⟨fun z => ∑ B, Λ B * Λ' B z, ⟨fun z => ?_, ?_, fun z hz => ?_, fun z hz => ?_,
    fun B j T z hT => ?_, fun v y => ?_⟩⟩
  · exact sum_nonneg fun x _ => mul_nonneg (h0 x) (hn x z)
  · have := mixs Λ Λ' fun _ => 1
    simp only [mul_one] at this
    rw [this, ← h1]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Λ x = 0
    · rw [hx, zero_mul]
    · rw [(hr x hx).one, mul_one]
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    exact (hr x hx).ok z hz'
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    exact (hr x hx).den z hz'
  · -- upper bound
    refine le_trans (le_of_eq (mixs Λ Λ' _)) ?_
    let Tt : Finset R := B.biUnion T
    have dis : (B : Set V).PairwiseDisjoint T := fun u _ v _ huv => by
      refine disjoint_left.2 fun r hu hv => huv ?_
      rw [← mem_Bl.1 (hT u hu), ← mem_Bl.1 (hT v hv)]
    have Γ0 : 0 ≤ P.Gm C := mul_nonneg (pow_nonneg (by linarith [C.Q1]) _) (Real.exp_pos _).le
    have s1 : ∑ x, Λ x * ∑ y, Λ' x y * ∏ v ∈ B, (ind (∀ r ∈ T v, y r = z r) * P.h v (j v) y)
        ≤ ∑ x, Λ x * (ind (Tt.image (fun r => (r, z r)) ⊆ x)
          * (P.Gm C ^ B.card * (∏ v ∈ B, P.hh W v (j v) (T v) z)
            * (1 / (2 * P.a.D)) ^ Tt.card)) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      refine ((hr x hx).up B j T z hT).trans (le_of_eq ?_)
      rw [prod_mul_distrib, ← prod_biUnion dis, F.prod_cs]
      ring
    refine s1.trans ?_
    rw [HS.lin_mul]
    have s2 := h3 (Tt.image fun r => (r, z r))
    rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1] at s2
    have s3 : Real.exp (H.η * (1 - 1 / 2 ^ N)) ^ Tt.card ≤ Real.exp H.η ^ Tt.card :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith)) _
    have s4 := s2.trans (mul_le_mul_of_nonneg_right s3 (by positivity))
    have K0 : 0 ≤ P.Gm C ^ B.card * (∏ v ∈ B, P.hh W v (j v) (T v) z)
        * (1 / (2 * P.a.D)) ^ Tt.card :=
      mul_nonneg (mul_nonneg (pow_nonneg Γ0 _) (prod_nonneg fun v _ => hh0 _ _ _ _)) (by positivity)
    refine (mul_le_mul_of_nonneg_right s4 K0).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_mul_distrib, ← prod_biUnion dis, hα]
    have e : ∏ v ∈ B, Real.exp H.η ^ (T v).card = Real.exp H.η ^ Tt.card := by
      rw [prod_pow_eq_pow_sum, card_biUnion dis]
    rw [e]; ring
  · -- lower bound
    beta_reduce
    rw [mixs Λ Λ' fun x => ind (∀ r ∈ P.Bl v, x r = y r)]
    have ν0 : 0 ≤ P.ν v y := add_nonneg (mul_nonneg (P.pm0 _ _) (P.f0 _ _ _))
      (mul_nonneg (P.pm0 _ _) (P.f0 _ _ _))
    have s1 : ∑ x, Λ x * (ind ((P.Bl v).image (fun r => (r, y r)) ⊆ x)
          * (P.gm * P.ν v y * (1 / (2 * P.a.D)) ^ (P.Bl v).card))
        ≤ ∑ x, Λ x * ∑ z, Λ' x z * ind (∀ r ∈ P.Bl v, z r = y r) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ((hr x hx).lo v y)) (h0 x)
      rw [F.prod_cs]; ring
    refine le_trans ?_ s1
    rw [HS.lin_mul]
    have s2 := h4 ((P.Bl v).image fun r => (r, y r)) (subset_univ _) (by
      rw [F.k]; exact card_image_le.trans (P.size v))
    rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1] at s2
    have s3 : (1 - H.η) * (1 / 2 ^ N) ^ (P.Bl v).card
        ≤ (1 - H.η * (1 - 1 / 2 ^ N)) * (1 / 2 ^ N) ^ (P.Bl v).card :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have := mul_le_mul_of_nonneg_right (s3.trans s2)
      (by positivity : 0 ≤ P.gm * P.ν v y * (1 / (2 * P.a.D)) ^ (P.Bl v).card)
    refine le_trans (le_of_eq ?_) this
    rw [hα]; ring

end Fits
end Dat
end
end Thick
