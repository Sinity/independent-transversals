import CacWeight

/-!
# Quadratic forms with product kernels

The cost `2^|S| ∑_z P(x_S = z)² ∏ W_r(z_r)` is the value at `P` of the quadratic form on words with
the kernel `∏_r ker (k r)`, where `k r` is `none` for a row outside `S` and `some W_r` for `r ∈ S`.
Such kernels are completely positive. This gives two tools: `bf_le_of_diag` (Cauchy–Schwarz) and
`qf_tensor_le`: one factor of a product may be replaced by one that is larger on nonnegative
vectors.
-/

namespace Cactus
open Finset
noncomputable section

section general
variable {X Y : Type*} [Fintype X] [Fintype Y]

def bf (K : X → X → ℝ) (f g : X → ℝ) : ℝ := ∑ x, ∑ x', K x x' * (f x * g x')

/-- quadratic form of a kernel -/
def qf (K : X → X → ℝ) (f : X → ℝ) : ℝ := bf K f f

lemma qf_equiv (e : X ≃ Y) (K : Y → Y → ℝ) (f : Y → ℝ) :
    qf (fun x x' => K (e x) (e x')) (fun x => f (e x)) = qf K f := by
  unfold qf bf
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun x _ => Equiv.sum_comp e fun y => K (e x) y * (f (e x) * f y)

lemma bf_nonneg {K : X → X → ℝ} (hK : ∀ x x', 0 ≤ K x x') {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) : 0 ≤ bf K f g :=
  sum_nonneg fun x _ => sum_nonneg fun x' _ => mul_nonneg (hK x x') (mul_nonneg (hf x) (hg x'))

lemma bf_mono {K K' : X → X → ℝ} (hK : ∀ x x', K x x' ≤ K' x x') {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : bf K f g ≤ bf K' f g :=
  sum_le_sum fun x _ => sum_le_sum fun x' _ =>
    mul_le_mul_of_nonneg_right (hK x x') (mul_nonneg (hf x) (hg x'))

/-- completely positive kernels -/
def CP (K : X → X → ℝ) : Prop :=
  ∃ (n : ℕ) (φ : Fin n → X → ℝ), (∀ i x, 0 ≤ φ i x) ∧ ∀ x x', K x x' = ∑ i, φ i x * φ i x'

omit [Fintype X] in
lemma CP.of {ι : Type*} [Fintype ι] {K : X → X → ℝ} (φ : ι → X → ℝ) (h0 : ∀ i x, 0 ≤ φ i x)
    (h : ∀ x x', K x x' = ∑ i, φ i x * φ i x') : CP K :=
  ⟨Fintype.card ι, fun i => φ ((Fintype.equivFin ι).symm i), fun _ x => h0 _ x, fun x x' => by
    rw [h]; exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => φ i x * φ i x').symm⟩

omit [Fintype X] in
lemma CP.nonneg {K : X → X → ℝ} (h : CP K) (x x' : X) : 0 ≤ K x x' := by
  obtain ⟨n, φ, h0, h⟩ := h
  rw [h]; exact sum_nonneg fun i _ => mul_nonneg (h0 i x) (h0 i x')

lemma bf_eq {n : ℕ} {φ : Fin n → X → ℝ} {K : X → X → ℝ}
    (h : ∀ x x', K x x' = ∑ i, φ i x * φ i x') (f g : X → ℝ) :
    bf K f g = ∑ i, (∑ x, φ i x * f x) * ∑ x, φ i x * g x := by
  unfold bf
  calc ∑ x, ∑ x', K x x' * (f x * g x')
      = ∑ x, ∑ x', ∑ i, (φ i x * f x) * (φ i x' * g x') :=
        sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by
          rw [h, sum_mul]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ x, ∑ i, ∑ x', (φ i x * f x) * (φ i x' * g x') := sum_congr rfl fun x _ => sum_comm
    _ = ∑ i, ∑ x, ∑ x', (φ i x * f x) * (φ i x' * g x') := sum_comm
    _ = _ := sum_congr rfl fun i _ => by rw [sum_mul_sum]

lemma bf_amgm {K : X → X → ℝ} (h : CP K) (f g : X → ℝ) :
    2 * bf K f g ≤ qf K f + qf K g := by
  obtain ⟨n, φ, _, h⟩ := h
  unfold qf
  rw [bf_eq h, bf_eq h, bf_eq h, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg ((∑ x, φ i x * f x) - ∑ x, φ i x * g x)]

lemma bf_le_of_diag {K : X → X → ℝ} (h : CP K) {f g : X → ℝ} {c : ℝ} (hf : qf K f ≤ c)
    (hg : qf K g ≤ c) : bf K f g ≤ c := by
  have := bf_amgm h f g
  linarith

lemma bf_sum_left {ι : Type*} (s : Finset ι) (K : X → X → ℝ) (c : ι → ℝ) (f : ι → X → ℝ)
    (g : X → ℝ) : bf K (fun x => ∑ i ∈ s, c i * f i x) g = ∑ i ∈ s, c i * bf K (f i) g := by
  unfold bf
  calc ∑ x, ∑ x', K x x' * ((∑ i ∈ s, c i * f i x) * g x')
      = ∑ x, ∑ x', ∑ i ∈ s, c i * (K x x' * (f i x * g x')) :=
        sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by
          rw [sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ x, ∑ i ∈ s, ∑ x', c i * (K x x' * (f i x * g x')) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ i ∈ s, ∑ x, ∑ x', c i * (K x x' * (f i x * g x')) := sum_comm
    _ = _ := sum_congr rfl fun i _ => by simp only [mul_sum]

lemma bf_symm {K : X → X → ℝ} (h : ∀ x x', K x x' = K x' x) (f g : X → ℝ) :
    bf K f g = bf K g f := by
  unfold bf
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by rw [h]; ring

omit [Fintype X] in
lemma CP.symm {K : X → X → ℝ} (h : CP K) (x x' : X) : K x x' = K x' x := by
  obtain ⟨n, φ, _, h⟩ := h
  rw [h, h]; exact sum_congr rfl fun i _ => mul_comm _ _

lemma bf_sum_right {ι : Type*} (s : Finset ι) {K : X → X → ℝ} (hK : CP K) (c : ι → ℝ)
    (f : X → ℝ) (g : ι → X → ℝ) :
    bf K f (fun x => ∑ i ∈ s, c i * g i x) = ∑ i ∈ s, c i * bf K f (g i) := by
  rw [bf_symm hK.symm, bf_sum_left]
  exact sum_congr rfl fun i _ => by rw [bf_symm hK.symm]

/-- mixtures -/
lemma bf_mix_le {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') {K : X → X → ℝ} (hK : CP K) {c : ι → ℝ}
    {c' : ι' → ℝ} {f : ι → X → ℝ} {g : ι' → X → ℝ} {b : ℝ} (h0 : ∀ i ∈ s, 0 ≤ c i)
    (h0' : ∀ i ∈ s', 0 ≤ c' i) (h1 : ∑ i ∈ s, c i = 1) (h1' : ∑ i ∈ s', c' i = 1)
    (h : ∀ i ∈ s, ∀ j ∈ s', bf K (f i) (g j) ≤ b) :
    bf K (fun x => ∑ i ∈ s, c i * f i x) (fun x => ∑ i ∈ s', c' i * g i x) ≤ b := by
  rw [bf_sum_left]
  calc ∑ i ∈ s, c i * bf K (f i) (fun x => ∑ i ∈ s', c' i * g i x)
      ≤ ∑ i ∈ s, c i * b := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi)
        rw [bf_sum_right s' hK]
        calc ∑ j ∈ s', c' j * bf K (f i) (g j) ≤ ∑ j ∈ s', c' j * b :=
              sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (h0' j hj)
          _ = b := by rw [← sum_mul, h1', one_mul]
    _ = b := by rw [← sum_mul, h1, one_mul]

/-- One factor of a product of kernels may be enlarged on nonnegative vectors. -/
lemma qf_tensor {K : X → X → ℝ} {n : ℕ} {φ : Fin n → X → ℝ}
    (h : ∀ x x', K x x' = ∑ i, φ i x * φ i x') (M : Y → Y → ℝ) (F : X × Y → ℝ) :
    qf (fun u u' : X × Y => K u.1 u'.1 * M u.2 u'.2) F
      = ∑ i, qf M fun y => ∑ x, φ i x * F (x, y) := by
  unfold qf bf
  simp only [Fintype.sum_prod_type]
  calc ∑ x, ∑ y, ∑ x', ∑ y', K x x' * M y y' * (F (x, y) * F (x', y'))
      = ∑ x, ∑ y, ∑ x', ∑ y', ∑ i, M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y'))) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun x' _ =>
          sum_congr rfl fun y' _ => ?_
        rw [h, sum_mul, sum_mul]
        exact sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ y, ∑ y', ∑ x, ∑ x', M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y'))) := by
        have e : ∀ x y, ∑ x', ∑ y', ∑ i, M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y')))
            = ∑ i, ∑ y', ∑ x', M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y'))) := by
          intro x y
          rw [sum_comm]
          rw [show (∑ i, ∑ y', ∑ x', M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y'))))
            = ∑ y', ∑ i, ∑ x', M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y'))) from sum_comm]
          exact sum_congr rfl fun y' _ => sum_comm
        simp only [e]
        rw [show (∑ x, ∑ y, ∑ i, ∑ y', ∑ x', M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y'))))
          = ∑ x, ∑ i, ∑ y, ∑ y', ∑ x', M y y' * ((φ i x * F (x, y)) * (φ i x' * F (x', y')))
          from sum_congr rfl fun x _ => sum_comm, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
        rw [sum_mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by rw [mul_sum]

lemma qf_tensor_le {K : X → X → ℝ} (h : CP K) {M : Y → Y → ℝ} {t : ℝ} {M₁ M₂ : Y → Y → ℝ}
    (hM : ∀ p : Y → ℝ, (∀ y, 0 ≤ p y) → qf M p ≤ t * qf M₁ p + (1 - t) * qf M₂ p)
    {F : X × Y → ℝ} (hF : ∀ u, 0 ≤ F u) :
    qf (fun u u' : X × Y => K u.1 u'.1 * M u.2 u'.2) F
      ≤ t * qf (fun u u' : X × Y => K u.1 u'.1 * M₁ u.2 u'.2) F
        + (1 - t) * qf (fun u u' : X × Y => K u.1 u'.1 * M₂ u.2 u'.2) F := by
  obtain ⟨n, φ, h0, h⟩ := h
  rw [qf_tensor h, qf_tensor h, qf_tensor h, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => hM _ fun y => sum_nonneg fun x _ => mul_nonneg (h0 i x) (hF _)

/-- the form of a mixture as a form in the coefficients -/
lemma qf_push {ι : Type*} [Fintype ι] {K : X → X → ℝ} (hK : CP K) (τ : ι → X → ℝ) (p : ι → ℝ) :
    qf K (fun x => ∑ q, p q * τ q x) = qf (fun q q' => bf K (τ q) (τ q')) p := by
  unfold qf
  rw [bf_sum_left]
  unfold bf
  refine sum_congr rfl fun q _ => ?_
  change p q * bf K (τ q) (fun x => ∑ q', p q' * τ q' x) = _
  rw [bf_sum_right _ hK, mul_sum]
  exact sum_congr rfl fun q' _ => by unfold bf; ring

lemma qf_tensor_push {ι : Type*} [Fintype ι] {K₀ : X → X → ℝ} {K : Y → Y → ℝ} (h₀ : CP K₀)
    (hK : CP K) (τ : ι → Y → ℝ) (G : X × ι → ℝ) :
    qf (fun u u' : X × Y => K₀ u.1 u'.1 * K u.2 u'.2) (fun u => ∑ q, G (u.1, q) * τ q u.2)
      = qf (fun u u' : X × ι => K₀ u.1 u'.1 * bf K (τ u.2) (τ u'.2)) G := by
  obtain ⟨n, φ, _, h⟩ := h₀
  rw [qf_tensor h, qf_tensor h (fun q q' => bf K (τ q) (τ q'))]
  refine sum_congr rfl fun i _ => ?_
  rw [← qf_push hK]
  congr 1
  funext y
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun x _ => by ring

end general

/-! ### Row kernels -/

/-- `none`: the row is outside `S`. `some w`: the row is in `S` and has the weight `w`. -/
def ker : Option (L → ℝ) → L → L → ℝ
  | none, _, _ => 1
  | some w, a, b => if a = b then 2 * w a else 0

lemma cp_ker (o : Option (L → ℝ)) (h : ∀ w, o = some w → ∀ a, 0 ≤ w a) : CP (ker o) := by
  cases o with
  | none =>
    refine CP.of (ι := Unit) (fun _ _ => 1) (fun _ _ => zero_le_one) fun x x' => ?_
    simp [ker]
  | some w =>
    refine CP.of (ι := L) (fun y a => if a = y then Real.sqrt (2 * w a) else 0)
      (fun y a => by split_ifs <;> positivity) fun x x' => ?_
    have h0 : (0:ℝ) ≤ 2 * w x := by have := h w rfl x; positivity
    simp only [ker, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    by_cases e : x = x'
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt h0]
    · simp [e, Ne.symm e]

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- the product kernel on words -/
def Kr (k : J → Option (L → ℝ)) (z z' : J → L) : ℝ := ∏ j, ker (k j) (z j) (z' j)

omit [DecidableEq J] in
lemma cp_Kr {k : J → Option (L → ℝ)} (h : ∀ j w, k j = some w → ∀ a, 0 ≤ w a) : CP (Kr k) := by
  classical
  choose n φ h0 hφ using fun j => cp_ker (k j) (h j)
  refine CP.of (ι := ∀ j, Fin (n j)) (fun i z => ∏ j, φ j (i j) (z j))
    (fun i z => prod_nonneg fun j _ => h0 j _ _) fun z z' => ?_
  unfold Kr
  simp only [hφ, prod_univ_sum, Fintype.piFinset_univ, ← prod_mul_distrib]

omit [DecidableEq J] in
lemma Kr_none (z z' : J → L) : Kr (fun _ : J => none) z z' = 1 := by simp [Kr, ker]

lemma qf_one {X : Type*} [Fintype X] (f : X → ℝ) : qf (fun _ _ => 1) f = (∑ x, f x) ^ 2 := by
  unfold qf bf
  simp only [one_mul]
  rw [sq, sum_mul_sum]

lemma qf_some (w : L → ℝ) (p : L → ℝ) : qf (ker (some w)) p = 2 * ∑ a, w a * p a ^ 2 := by
  unfold qf bf
  simp only [ker, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun a _ => by ring

lemma qf_none (p : L → ℝ) : qf (ker none) p = (∑ a, p a) ^ 2 := qf_one p

lemma qf_sum (k : J ⊕ T → Option (L → ℝ)) (F : (J ⊕ T → L) → ℝ) :
    qf (Kr k) F = qf (fun u u' : (J → L) × (T → L) =>
      Kr (fun j => k (.inl j)) u.1 u'.1 * Kr (fun j => k (.inr j)) u.2 u'.2)
        (fun u => F (Sum.elim u.1 u.2)) := by
  rw [← qf_equiv (Equiv.sumArrowEquivProdArrow J T L).symm]
  congr 1
  funext u u'
  simp only [Kr, Fintype.prod_sum_type]
  rfl

lemma qf_unit (k : Unit → Option (L → ℝ)) (F : (Unit → L) → ℝ) :
    qf (Kr k) F = qf (ker (k ())) fun a => F fun _ => a := by
  rw [← qf_equiv (Equiv.funUnique Unit L).symm]
  congr 1
  funext a b
  simp [Kr]

end
end Cactus
