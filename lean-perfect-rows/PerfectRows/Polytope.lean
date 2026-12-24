module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Tactic

/-!
# The independent sets of a perfect graph

If `p ≥ 0` has sum at most `1` on every clique of a perfect graph, there is a random independent set
that contains every vertex `v` with probability `p v` (`exists_law`). This is a theorem of Chvátal.
For integer weights the proof is an induction like the one for Lovász's replication lemma
(`exists_cover`); the general case is a limit.
-/

@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace PerfectRows

variable {V : Type*}

/-- In every induced subgraph the chromatic number is the size of the largest clique. -/
def Perfect (K : SimpleGraph V) : Prop :=
  ∀ U : Set V, (K.induce U).chromaticNumber = (K.induce U).cliqueNum

/-- No two vertices of `T` are adjacent. -/
def Indep (K : SimpleGraph V) (T : Finset V) : Prop := ∀ u ∈ T, ∀ v ∈ T, ¬K.Adj u v

/-- The indicator of a set. -/
def ind (T : Finset V) (v : V) : ℝ := if v ∈ T then 1 else 0

variable {K : SimpleGraph V}

theorem indep_clique {T A : Finset V} (hT : Indep K T) (hA : K.IsClique (A : Set V)) :
    ∑ v ∈ A, (if v ∈ T then 1 else 0) ≤ 1 := by
  rw [← card_filter, card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  by_contra hab
  exact hT a ha.2 b hb.2 (hA ha.1 hb.1 hab)

variable [Fintype V]

theorem exists_cover_one (hK : Perfect K) {w : V → ℕ} {k : ℕ} (h1 : ∀ v, w v ≤ 1)
    (hw : ∀ A : Finset V, K.IsClique (A : Set V) → ∑ v ∈ A, w v ≤ k) :
    ∃ S : Fin k → Finset V, (∀ i, Indep K (S i)) ∧
      ∀ v, ∑ i, (if v ∈ S i then 1 else 0) = w v := by
  let U : Set V := {v | w v = 1}
  have hk : (K.induce U).cliqueNum ≤ k := by
    obtain ⟨s, hs⟩ := (K.induce U).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    refine le_trans (le_of_eq ?_) (hw (s.map (Function.Embedding.subtype _)) ?_)
    · rw [sum_map, card_eq_sum_ones]
      exact sum_congr rfl fun v _ => v.2.symm
    · intro a ha b hb hab
      simp only [coe_map, Set.mem_image, mem_coe] at ha hb
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact hs.isClique ha hb fun h => hab (h ▸ rfl)
  have hc : (K.induce U).Colorable k := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hK U]
    exact_mod_cast hk
  obtain ⟨C⟩ := hc
  refine ⟨fun i => {v | ∃ h : v ∈ U, C ⟨v, h⟩ = i}, fun i u hu v hv huv => ?_, fun v => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hu hv
    obtain ⟨hu, hu'⟩ := hu
    obtain ⟨hv, hv'⟩ := hv
    exact C.valid (show (K.induce U).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) (hu'.trans hv'.symm)
  · by_cases hv : v ∈ U
    · simp [hv, show w v = 1 from hv]
    · have : w v = 0 := by
        have h2 : w v ≠ 1 := hv
        have := h1 v
        omega
      simp [hv, this]

theorem exists_cover (hK : Perfect K) : ∀ (n : ℕ) (w : V → ℕ) (k : ℕ), ∑ v, w v = n →
    (∀ A : Finset V, K.IsClique (A : Set V) → ∑ v ∈ A, w v ≤ k) →
    ∃ S : Fin k → Finset V, (∀ i, Indep K (S i)) ∧
      ∀ v, ∑ i, (if v ∈ S i then 1 else 0) = w v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w k hn hw
  by_cases h1 : ∀ v, w v ≤ 1
  · exact exists_cover_one hK h1 hw
  push Not at h1
  obtain ⟨x, hx⟩ := h1
  let w' : V → ℕ := fun v => if v = x then w x - 1 else w v
  have hle : ∀ v, w' v ≤ w v := fun v => by
    by_cases h : v = x
    · subst h; simp [w']
    · simp [w', h]
  have hlt : ∑ v, w' v < n := hn ▸ sum_lt_sum (fun v _ => hle v) ⟨x, mem_univ x, by
    simp only [w', ite_true]; omega⟩
  obtain ⟨S, hS, hc⟩ := ih _ hlt w' k rfl fun A hA => (sum_le_sum fun v _ => hle v).trans (hw A hA)
  obtain ⟨i, hi⟩ : ∃ i, x ∈ S i := by
    by_contra h
    push Not at h
    have := hc x
    simp only [h, ite_false, sum_const_zero, w', ite_true] at this
    omega
  have hone : ∀ v ∈ S i, 1 ≤ w' v := fun v hv => by
    rw [← hc v]
    exact le_trans (by simp [hv]) (single_le_sum (f := fun j => if v ∈ S j then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  let w'' : V → ℕ := fun v => if v = x then w' v else w' v - if v ∈ S i then 1 else 0
  have hle' : ∀ v, w'' v ≤ w' v := fun v => by
    simp only [w'']; split_ifs <;> omega
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := i.pos; omega⟩
  obtain ⟨S', hS', hc'⟩ := ih _ ((sum_le_sum fun v _ => hle' v).trans_lt hlt) w'' k rfl
    fun A hA => by
      by_cases hxA : x ∈ A
      · have h2 : ∑ v ∈ A, w' v < ∑ v ∈ A, w v := sum_lt_sum (fun v _ => hle v) ⟨x, hxA, by
          simp only [w', ite_true]; omega⟩
        have h3 := sum_le_sum fun v (_ : v ∈ A) => hle' v
        have h4 := hw A hA
        omega
      · by_cases hAS : ∃ v ∈ A, v ∈ S i
        · obtain ⟨v, hv, hvS⟩ := hAS
          have h2 : ∑ v ∈ A, w'' v < ∑ v ∈ A, w' v := sum_lt_sum (fun v _ => hle' v) ⟨v, hv, by
            have h5 := hone v hvS
            have h6 : v ≠ x := fun h => hxA (h ▸ hv)
            simp only [w'', h6, hvS, ite_true, ite_false]
            omega⟩
          have h3 := sum_le_sum fun v (_ : v ∈ A) => hle v
          have h4 := hw A hA
          omega
        · push Not at hAS
          have h3 := sum_le_sum fun v (_ : v ∈ A) => hle' v
          refine h3.trans ?_
          simp only [← hc]
          rw [sum_comm, ← add_sum_erase _ _ (mem_univ i),
            sum_eq_zero (s := A) fun v hv => by simp [hAS v hv], zero_add]
          refine (sum_le_sum fun j _ => indep_clique (hS j) hA).trans ?_
          simp
  refine ⟨Fin.cons (S i) S', fun j => ?_, fun v => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hS i
    · simpa using hS' j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hc' v]
    by_cases hv : v = x
    · subst hv
      simp only [hi, ite_true, w'', w']
      omega
    · by_cases hvS : v ∈ S i
      · have h2 := hone v hvS
        simp only [w', hv, ite_false] at h2
        simp only [hvS, ite_true, w'', w', hv, ite_false]
        omega
      · simp [hvS, w'', w', hv]

/-- `μ` is the law of a random independent set that contains `v` with probability `p v`. -/
structure IsLaw (K : SimpleGraph V) (μ : Finset V → ℝ) (p : V → ℝ) : Prop where
  nonneg : ∀ T, 0 ≤ μ T
  sum : ∑ T, μ T = 1
  indep : ∀ T, ¬Indep K T → μ T = 0
  marg : ∀ v, ∑ T, μ T * ind T v = p v

/-- `p` is not negative, and has sum at most `1` on every clique. -/
def Poly (K : SimpleGraph V) (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∀ A : Finset V, K.IsClique (A : Set V) → ∑ v ∈ A, p v ≤ 1

theorem isCompact_laws : IsCompact {μ : Finset V → ℝ |
    (∀ T, 0 ≤ μ T) ∧ ∑ T, μ T = 1 ∧ ∀ T, ¬Indep K T → μ T = 0} := by
  refine (isCompact_univ_pi fun _ : Finset V =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun μ h T _ =>
      ⟨h.1 T, h.2.1 ▸ single_le_sum (fun T _ => h.1 T) (mem_univ T)⟩
  refine IsClosed.and ?_ (IsClosed.and (isClosed_eq (by fun_prop) continuous_const) ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun T => isClosed_le continuous_const (continuous_apply T)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun T => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply T) continuous_const

theorem exists_law_nat (hK : Perfect K) {w : V → ℕ} {k : ℕ} (hk : 0 < k)
    (hw : ∀ A : Finset V, K.IsClique (A : Set V) → ∑ v ∈ A, w v ≤ k) :
    ∃ μ, IsLaw K μ fun v => (w v : ℝ) / k := by
  obtain ⟨S, hS, hc⟩ := exists_cover hK _ w k rfl hw
  have k0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have key : ∀ g : Finset V → ℝ,
      ∑ T, (∑ i, if S i = T then 1 else 0) / (k : ℝ) * g T = (∑ i, g (S i)) / k := by
    intro g
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    simp
  refine ⟨fun T => (∑ i, if S i = T then 1 else 0) / k, fun T => by positivity, ?_, fun T hT => ?_,
    fun v => ?_⟩
  · have := key fun _ => 1
    simp only [mul_one] at this
    rw [this]
    simp [k0.ne']
  · have h : ∀ i, S i ≠ T := fun i h => hT (h ▸ hS i)
    simp [h]
  · rw [key fun T => ind T v, ← hc v]
    simp [ind]

theorem exists_law (hK : Perfect K) {p : V → ℝ} (hp : Poly K p) : ∃ μ, IsLaw K μ p := by
  let C : Set (Finset V → ℝ) := {μ | (∀ T, 0 ≤ μ T) ∧ ∑ T, μ T = 1 ∧ ∀ T, ¬Indep K T → μ T = 0}
  let f : (Finset V → ℝ) → V → ℝ := fun μ v => ∑ T, μ T * ind T v
  have hf : Continuous f := by fun_prop
  have hcl : IsClosed (f '' C) := (isCompact_laws.image hf).isClosed
  have hlim : Tendsto (fun k : ℕ => fun v => ((⌊p v * (k : ℝ)⌋₊ : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr fun v =>
      (tendsto_nat_floor_mul_div_atTop (hp.1 v)).comp tendsto_natCast_atTop_atTop
  have hmem : p ∈ f '' C := by
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨μ, h⟩ := exists_law_nat hK (w := fun v => ⌊p v * (k : ℝ)⌋₊) hk fun A hA => by
      have h2 : ((∑ v ∈ A, ⌊p v * (k : ℝ)⌋₊ : ℕ) : ℝ) ≤ k := by
        push_cast
        calc _ ≤ ∑ v ∈ A, p v * (k : ℝ) := sum_le_sum fun v _ =>
              Nat.floor_le (mul_nonneg (hp.1 v) k.cast_nonneg)
          _ = (∑ v ∈ A, p v) * k := (sum_mul ..).symm
          _ ≤ 1 * k := mul_le_mul_of_nonneg_right (hp.2 A hA) k.cast_nonneg
          _ = k := one_mul _
      exact_mod_cast h2
    exact ⟨μ, ⟨h.nonneg, h.sum, h.indep⟩, funext h.marg⟩
  obtain ⟨μ, h, hμ⟩ := hmem
  exact ⟨μ, h.1, h.2.1, h.2.2, fun v => congrFun hμ v⟩

omit [Fintype V] in
theorem ind_nonneg (T : Finset V) (v : V) : 0 ≤ ind T v := by
  unfold ind; split_ifs <;> norm_num

omit [Fintype V] in
theorem sum_ind_le {T A : Finset V} (hT : Indep K T) (hA : K.IsClique (A : Set V)) :
    ∑ v ∈ A, ind T v ≤ 1 := by
  have h := indep_clique hT hA
  have : ((∑ v ∈ A, (if v ∈ T then 1 else 0) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
  simpa [ind] using this

theorem IsLaw.sum_marg {μ : Finset V → ℝ} {p : V → ℝ} (h : IsLaw K μ p) (η : V → ℝ)
    (A : Finset V) : ∑ v ∈ A, η v * p v = ∑ T, μ T * ∑ v ∈ A, η v * ind T v := by
  simp only [← h.marg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun v _ => by ring

theorem IsLaw.poly {μ : Finset V → ℝ} {p : V → ℝ} (h : IsLaw K μ p) : Poly K p := by
  refine ⟨fun v => h.marg v ▸ sum_nonneg fun T _ => mul_nonneg (h.nonneg T) (ind_nonneg T v),
    fun A hA => ?_⟩
  have h2 := h.sum_marg (fun _ => 1) A
  simp only [one_mul] at h2
  rw [h2, ← h.sum]
  refine sum_le_sum fun T _ => ?_
  by_cases hT : Indep K T
  · exact mul_le_of_le_one_right (h.nonneg T) (sum_ind_le hT hA)
  · rw [h.indep T hT, zero_mul]

end PerfectRows
