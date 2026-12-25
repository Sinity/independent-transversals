module

public import ConstantTen.Stage
public import ConstantNine.Search

@[expose] public section

/-!
# The probability that the search ends

The labels are marked independently with probability `p`. The claim is proved by induction on the
number of rows that the search has not reached. In a step the first marked label among the new
uncovered labels is compared with marks of a smaller probability `p'`; for these the weights of all
cases add up to one (`sum_first`).
-/

namespace ConstantNine

open Finset Function ConstantTen Transversals Real

/-- The first success in independent trials, or no success at all. -/
theorem sum_first {α : Type*} [DecidableEq α] {ord : α → ℕ} (ho : Injective ord) (q : ℝ)
    (Z : Finset α) :
    ∑ a ∈ Z, q * (1 - q) ^ #{v ∈ Z | ord v < ord a} + (1 - q) ^ #Z = 1 := by
  induction Z using Finset.induction_on_max_value ord with
  | empty => simp
  | insert a s ha hmax ih =>
    have h1 : ({v ∈ insert a s | ord v < ord a} : Finset α) = s := by
      ext v
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hv, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hv
      · exact fun hv ↦ ⟨.inr hv, lt_of_le_of_ne (hmax v hv) fun e ↦ ha (ho e ▸ hv)⟩
    have h2 (b) (hb : b ∈ s) : ({v ∈ insert a s | ord v < ord b} : Finset α) =
        ({v ∈ s | ord v < ord b} : Finset α) := by
      rw [filter_insert, ite_eq_right (hmax b hb).not_gt]
    rw [sum_insert ha, h1, sum_congr rfl fun b hb ↦ by rw [h2 b hb], card_insert_of_notMem ha,
      pow_succ]
    linarith

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {T M W Q : Finset (ι × κ)} {X : ι → κ} {S : Finset ι} {a : ι × κ} {ord : ι × κ → ℕ}

/-- The rows of `S` have at least `d * (2 * #S - #T)` uncovered labels. -/
theorem uncovered_ge (h : Closed G d F) (S : Finset ι) (T : Finset (ι × κ)) :
    (d : ℝ) * (2 * #S - #T) ≤ #(uncovered G S T) := by
  have h1 : S ×ˢ (univ : Finset κ) ⊆ uncovered G S T ∪ T.biUnion fun x ↦ {w | G.Adj x w} := by
    intro v hv
    by_cases e : ∀ x ∈ T, ¬ G.Adj v x
    · exact mem_union_left _ (mem_uncovered.2 ⟨(mem_product.1 hv).1, e⟩)
    · push Not at e
      obtain ⟨x, hx, hvx⟩ := e
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, by simpa using hvx.symm⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul T _ d fun x _ ↦ h.degree x) _))
  rw [card_product, card_univ, h.size] at h2
  have h3 : ((#S * (2 * d) : ℕ) : ℝ) ≤ ((#(uncovered G S T) + #T * d : ℕ) : ℝ) := Nat.cast_le.2 h2
  push_cast at h3
  linarith

/-- The numbers of a stage. -/
structure Numbers (d : ℕ) (p q κ c : ℝ) : Prop where
  p0 : 0 ≤ p
  p1 : p ≤ 1
  q0 : 0 ≤ q
  q1 : q ≤ 1
  κ0 : 0 ≤ κ
  c0 : 0 ≤ c
  miss : 1 - p = (1 - q) * exp (-(κ / d))
  hit : p * exp κ * (exp (d * (p * exp (-(κ + c)))) - 1) ≤ q

noncomputable section

/-- The bound for the probability of an end after the marked labels `M` and the unmarked `W`. -/
def weight (n r : ℕ) (p q κ c : ℝ) (s m w : ℕ) : ℝ :=
  p ^ m * (1 - q) ^ w * exp (c * (n - s) - κ * (2 * s - r - m))

theorem weight_nonneg {p q κ c : ℝ} (N : Numbers d p q κ c) (n r s m w : ℕ) :
    0 ≤ weight n r p q κ c s m w :=
  mul_nonneg (mul_nonneg (pow_nonneg N.p0 _) (pow_nonneg (sub_nonneg.2 N.q1) _)) (exp_pos _).le

theorem weight_step (p q κ c : ℝ) (n r s m w b t : ℕ) :
    weight n r p q κ c (s + t) (m + (t + 1)) (w + b) = weight n r p q κ c s m w *
      ((1 - q) ^ b * (p * exp κ * (p * exp (-(κ + c))) ^ t)) := by
  have e : exp (c * (n - (s + t : ℕ)) - κ * (2 * (s + t : ℕ) - r - (m + (t + 1) : ℕ))) =
      exp (c * (n - s) - κ * (2 * s - r - m)) * (exp κ * exp (-(κ + c)) ^ t) := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  unfold weight
  rw [e]
  ring

open scoped Classical in
/-- The marks for which the search ends, given the marked labels `M` and the unmarked `W`. -/
def ends (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (ord : ι × κ → ℕ) (T₀ : Finset (ι × κ))
    (S : Finset ι) (M W : Finset (ι × κ)) : Finset (Finset (ι × κ)) :=
  {P | M ⊆ P ∧ Disjoint P W ∧ Run G ord P S (T₀ ∪ M)}

theorem mem_ends {T₀ P : Finset (ι × κ)} :
    P ∈ ends G ord T₀ S M W ↔ M ⊆ P ∧ Disjoint P W ∧ Run G ord P S (T₀ ∪ M) := by simp [ends]

/-- The sets of new marked labels of a step. -/
def choices (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (a : ι × κ) :
    Finset (Finset (ι × κ)) := ({w | G.Adj a w} : Finset (ι × κ)).powerset.erase ∅

theorem sum_choices (h : Closed G d F) (a : ι × κ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ Q ∈ choices G a, t ^ #Q ≤ exp (d * t) - 1 := by
  have h1 : ∑ Q ∈ ({w | G.Adj a w} : Finset (ι × κ)).powerset, t ^ #Q =
      (1 + t) ^ #{w | G.Adj a w} := by
    have := sum_pow_mul_eq_add_pow t 1 ({w | G.Adj a w} : Finset (ι × κ))
    simpa [add_comm] using this
  have h2 := sum_erase_add _ (fun Q : Finset (ι × κ) ↦ t ^ #Q)
    (empty_mem_powerset ({w | G.Adj a w} : Finset (ι × κ)))
  have h3 : (1 + t) ^ #{w | G.Adj a w} ≤ exp (d * t) := by
    calc
      _ ≤ (1 + t) ^ d := pow_le_pow_right₀ (by linarith) (h.degree a)
      _ ≤ exp t ^ d := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp t]) _
      _ = _ := (exp_natCast_mul _ _).symm
  rw [h1] at h2
  simp only [card_empty, pow_zero] at h2
  unfold choices
  linarith

open scoped Classical in
/-- **The induction.** -/
theorem ends_le (h : Closed G d F) (ho : Injective ord) {p q κ' c : ℝ} (N : Numbers d p q κ' c)
    {T₀ : Finset (ι × κ)} {r : ℕ} (hT : #T₀ ≤ r) (S : Finset ι) (M W : Finset (ι × κ))
    (hM : ∀ m ∈ M, m.1 ∈ S ∧ ∃ x ∈ M, G.Adj m x) :
    ∑ P ∈ ends G ord T₀ S M W, bern p P ≤
      weight (Fintype.card ι) r p q κ' c #S #M #W := by
  set B := weight (Fintype.card ι) r p q κ' c #S #M #W with hB
  have hB0 : 0 ≤ B := weight_nonneg N _ _ _ _ _
  have hd := h.d_pos
  have hq := sub_nonneg.2 N.q1
  let U := uncovered G S (T₀ ∪ M)
  let Z := U \ W
  let W' (a : ι × κ) := W ∪ before G ord S (T₀ ∪ M) a
  let step (a : ι × κ) (Q : Finset (ι × κ)) : Finset (Finset (ι × κ)) :=
    if Step G S (T₀ ∪ M) a Q then
      ends G ord T₀ (S ∪ Q.image Prod.fst) (M ∪ insert a Q) (W' a) else ∅
  let stop : Finset (Finset (ι × κ)) := {P | M ⊆ P ∧ Disjoint P (W ∪ U)}
  have cover : ∑ P ∈ ends G ord T₀ S M W, bern p P ≤
      ∑ a ∈ Z, ∑ Q ∈ choices G a, ∑ P ∈ step a Q, bern p P + ∑ P ∈ stop, bern p P := by
    let event (x : Option (Σ _ : ι × κ, Finset (ι × κ))) : Finset (Finset (ι × κ)) :=
      x.elim stop fun y ↦ step y.1 y.2
    have := cover_weight (bern p) (bern_nonneg N.p0 N.p1) (ends G ord T₀ S M W)
      (insertNone (Z.sigma fun a ↦ choices G a)) event fun P hP ↦ by
        obtain ⟨h1, h2, h3⟩ := mem_ends.1 hP
        cases h3 with
        | stop h4 =>
          exact ⟨none, by simp, mem_filter.2 ⟨mem_univ _, h1, disjoint_union_right.2 ⟨h2, h4⟩⟩⟩
        | @step _ _ a Q hs hP' hb hr =>
          refine ⟨some ⟨a, Q⟩, ?_, ?_⟩
          · rw [some_mem_insertNone]
            refine mem_sigma.2 ⟨mem_sdiff.2 ⟨hs.mem, fun haW ↦
              disjoint_left.1 h2 (hP' (mem_insert_self _ _)) haW⟩, ?_⟩
            exact mem_erase.2 ⟨hs.nonempty.ne_empty,
              mem_powerset.2 fun x hx ↦ by simpa using hs.adj x hx⟩
          · show P ∈ step a Q
            simp only [step, ite_eq_left hs]
            exact mem_ends.2 ⟨union_subset h1 hP', disjoint_union_right.2 ⟨h2, hb⟩,
              by rwa [← union_assoc]⟩
    rw [sum_insertNone, sum_sigma] at this
    exact this.trans_eq (add_comm _ _)
  have hstop : ∑ P ∈ stop, bern p P ≤ B * (1 - q) ^ #Z := by
    refine (bern_event N.p0 N.p1 M (W ∪ U)).trans ?_
    have e1 : #(W ∪ U) = #W + #Z :=
      (congrArg card union_sdiff_self_eq_union.symm).trans (card_union_of_disjoint disjoint_sdiff)
    have e2 : (d : ℝ) * (2 * #S - r - #M) ≤ #(W ∪ U) := by
      have h1 := uncovered_ge h S (T₀ ∪ M)
      have h2 : (#(T₀ ∪ M) : ℝ) ≤ r + #M := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right hT _)
      have h3 : (#U : ℝ) ≤ #(W ∪ U) := by exact_mod_cast card_le_card subset_union_right
      exact (mul_le_mul_of_nonneg_left (by linarith) hd.le).trans (h1.trans h3)
    have e3 : exp (-(κ' / d)) ^ #(W ∪ U) ≤
        exp (c * (Fintype.card ι - #S) - κ' * (2 * #S - r - #M)) := by
      rw [← exp_natCast_mul, exp_le_exp]
      have h1 : (#S : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
      have h2 : 0 ≤ c * (Fintype.card ι - #S) := mul_nonneg N.c0 (by linarith)
      have h3 := mul_le_mul_of_nonneg_left e2 (div_nonneg N.κ0 hd.le)
      have h4 : κ' / d * (d * (2 * #S - r - #M)) = κ' * (2 * #S - r - #M) := by field_simp
      linarith
    rw [N.miss, mul_pow]
    calc
      _ ≤ p ^ #M * ((1 - q) ^ #(W ∪ U) *
          exp (c * (Fintype.card ι - #S) - κ' * (2 * #S - r - #M))) := by
        have := pow_nonneg N.p0 #M
        gcongr
      _ = _ := by rw [e1, hB, weight, pow_add]; ring
  have hstep (a) (ha : a ∈ Z) (Q) (hQ : Q ∈ choices G a) : ∑ P ∈ step a Q, bern p P ≤
      B * ((1 - q) ^ #{v ∈ Z | ord v < ord a} *
        (p * exp κ' * (p * exp (-(κ' + c))) ^ #Q)) := by
    by_cases hs : Step G S (T₀ ∪ M) a Q
    swap
    · simp only [step, ite_eq_right hs, sum_empty]
      have := N.p0
      positivity
    simp only [step, ite_eq_left hs]
    obtain ⟨haS, haT⟩ := mem_uncovered.1 hs.mem
    have haQ : a ∉ Q := fun hx ↦ hs.out a hx haS
    have haM : a ∉ M := fun hx ↦ by
      obtain ⟨x, hx, e⟩ := (hM a hx).2
      exact haT x (mem_union_right _ hx) e
    have ih := ends_le h ho N hT (S ∪ Q.image Prod.fst) (M ∪ insert a Q) (W' a) fun m hm ↦ by
      obtain ⟨y, hy⟩ := hs.nonempty
      rcases mem_union.1 hm with hm | hm
      · obtain ⟨h1, x, hx, e⟩ := hM m hm
        exact ⟨mem_union_left _ h1, x, mem_union_left _ hx, e⟩
      rcases mem_insert.1 hm with rfl | hm
      · exact ⟨mem_union_left _ haS, y, mem_union_right _ (mem_insert_of_mem hy), hs.adj y hy⟩
      · exact ⟨mem_union_right _ (mem_image_of_mem _ hm), a,
          mem_union_right _ (mem_insert_self _ _), (hs.adj m hm).symm⟩
    refine ih.trans_eq ?_
    have c1 : #(S ∪ Q.image Prod.fst) = #S + #Q := by
      rw [card_union_of_disjoint, card_image_of_injOn hs.inj]
      refine disjoint_right.2 fun i hi ↦ ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      exact hs.out x hx
    have c2 : #(M ∪ insert a Q) = #M + (#Q + 1) := by
      rw [card_union_of_disjoint, card_insert_of_notMem haQ]
      refine disjoint_right.2 fun x hx hxM ↦ ?_
      rcases mem_insert.1 hx with rfl | hx
      · exact haM hxM
      · exact hs.out x hx (hM x hxM).1
    have c3 : #(W' a) = #W + #{v ∈ Z | ord v < ord a} := by
      simp only [W']
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
      congr 2
      ext v
      simp only [before, Z, U, mem_sdiff, mem_filter]
      tauto
    rw [c1, c2, c3, weight_step]
  refine cover.trans ?_
  have hsum (a) (ha : a ∈ Z) : ∑ Q ∈ choices G a, ∑ P ∈ step a Q, bern p P ≤
      B * (q * (1 - q) ^ #{v ∈ Z | ord v < ord a}) := by
    refine (sum_le_sum fun Q hQ ↦ hstep a ha Q hQ).trans ?_
    rw [← mul_sum, ← mul_sum, ← mul_sum]
    have hp := N.p0
    have h1 := sum_choices h a (by positivity : 0 ≤ p * exp (-(κ' + c)))
    have h2 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p * exp κ')).trans N.hit
    rw [mul_comm q]
    gcongr
  refine (add_le_add (sum_le_sum hsum) hstop).trans_eq ?_
  rw [← mul_sum, ← mul_add, sum_first ho, mul_one]
termination_by #Sᶜ
decreasing_by exact hs.card_lt

end

end ConstantNine
