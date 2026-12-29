module

public import Uncontract.Three

/-! # A bad system has a bad connected part

If a cut of the rows is crossed by no conflict, the weight of all transversals is at least the product
of the weights of the two sides. So one side is below the geometric means if the whole is. -/

@[expose] public section

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Uncontract

variable {ι V : Type} [Fintype ι] [Fintype V] {row : V → ι} {d : ℕ} {G : SimpleGraph V}

/-- The rows that satisfy `p`, with their labels. -/
def subRow (row : V → ι) (p : ι → Prop) (x : {x // p (row x)}) : {i // p i} := ⟨row x, x.2⟩

theorem sub_isSystem (hG : IsSystem row d G) (p : ι → Prop) :
    IsSystem (subRow row p) d (G.comap fun x : {x // p (row x)} => (x : V)) where
  size i := by
    rw [← hG.size i, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨h, h'⟩; exact congrArg Subtype.val h'
    · intro h; exact ⟨h ▸ i.2, Subtype.ext h⟩
  rows x y h e := hG.rows _ _ h (congrArg Subtype.val e)
  degree x := by
    refine le_trans ?_ (hG.degree x)
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨y, hy, rfl⟩
    exact hy

theorem prod_split {α M : Type} [Fintype α] [CommMonoid M] {p q : α → Prop}
    (hq : ∀ a, q a ↔ ¬ p a) (f : α → M) :
    (∏ x : {x // p x}, f x) * ∏ x : {x // q x}, f x = ∏ x, f x := by
  rw [← prod_subtype (univ.filter p) (by simp) f, ← prod_subtype (univ.filter q) (by simp) f,
    ← prod_filter_mul_prod_filter_not univ p f]
  congr 1
  exact prod_congr (by ext; simp [hq]) fun _ _ => rfl

theorem card_split {α : Type} [Fintype α] {p q : α → Prop} (hq : ∀ a, q a ↔ ¬ p a) :
    Fintype.card {x // p x} + Fintype.card {x // q x} = Fintype.card α := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← card_univ,
    ← card_filter_add_card_filter_not (s := univ) p]
  congr 2
  ext; simp [hq]

theorem total_mul_le (row : V → ι) (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {p q : ι → Prop} (hq : ∀ i, q i ↔ ¬ p i) (h : ∀ x y, G.Adj x y → p (row x) → p (row y)) :
    total (subRow row p) (G.comap fun x : {x // p (row x)} => (x : V)) (fun x => w x) *
      total (subRow row q) (G.comap fun x : {x // q (row x)} => (x : V)) (fun x => w x) ≤
        total row G w := by
  unfold total
  rw [sum_mul_sum, ← sum_product']
  let e : ({i // p i} → {x // p (row x)}) × ({i // q i} → {x // q (row x)}) → ι → V :=
    fun T i => if hi : p i then (T.1 ⟨i, hi⟩ : V) else (T.2 ⟨i, (hq i).2 hi⟩ : V)
  have e1 : ∀ T (i : {i // p i}), e T i = T.1 i := fun T i => by simp [e, i.2]
  have e2 : ∀ T (i : {i // q i}), e T i = T.2 i := fun T i => by
    simp only [e]; rw [dite_eq_right ((hq _).1 i.2)]
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
  · intro T _ T' _ hT
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · rw [← e1, ← e1, hT]
    · rw [← e2, ← e2, hT]
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
    obtain ⟨h1, h2⟩ := mem_product.1 hT
    obtain ⟨r1, a1⟩ := mem_transversals.1 h1
    obtain ⟨r2, a2⟩ := mem_transversals.1 h2
    have hr : ∀ i, row (e T i) = i := by
      intro i
      by_cases hi : p i
      · rw [e1 T ⟨i, hi⟩]; exact congrArg Subtype.val (r1 ⟨i, hi⟩)
      · rw [e2 T ⟨i, (hq i).2 hi⟩]; exact congrArg Subtype.val (r2 _)
    refine mem_transversals.2 ⟨hr, fun i j hij => ?_⟩
    have hpi : p i → p j := fun hi => by
      have := h _ _ hij (by rw [hr]; exact hi); rwa [hr] at this
    have hpj : p j → p i := fun hj => by
      have := h _ _ hij.symm (by rw [hr]; exact hj); rwa [hr] at this
    by_cases hi : p i
    · have := hpi hi
      rw [e1 T ⟨i, hi⟩, e1 T ⟨j, this⟩] at hij
      exact a1 _ _ hij
    · have hj : ¬ p j := fun hj => hi (hpj hj)
      rw [e2 T ⟨i, (hq i).2 hi⟩, e2 T ⟨j, (hq j).2 hj⟩] at hij
      exact a2 _ _ hij
  · intro T _
    rw [← prod_split hq fun i => w (e T i)]
    refine le_of_eq ?_
    congr 1
    · exact prod_congr rfl fun i _ => by rw [e1]
    · exact prod_congr rfl fun i _ => by rw [e2]
  · exact fun _ _ _ => prod_nonneg fun _ _ => hw _

theorem geomMeans_mul (row : V → ι) (d : ℕ) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {p q : ι → Prop}
    (hq : ∀ i, q i ↔ ¬ p i) :
    geomMeans (subRow row p) d (fun x => w x) * geomMeans (subRow row q) d (fun x => w x) =
      geomMeans row d w := by
  rw [geomMeans_eq (subRow row p) d fun x => hw x, geomMeans_eq (subRow row q) d fun x => hw x,
    geomMeans_eq row d hw,
    ← Real.mul_rpow (prod_nonneg (f := fun x : {x // p (row x)} => w x) fun x _ => hw x)
      (prod_nonneg (f := fun x : {x // q (row x)} => w x) fun x _ => hw x),
    prod_split (p := fun x => p (row x)) (fun x => hq (row x)) w]

/-- A single row has the sum of the weights, at least `2 d` times the geometric mean. -/
theorem le_total_of_card_le_one (hG : IsSystem row d G) (hd : 0 < d) {w : V → ℝ} (hw : ∀ x, 0 < w x)
    (h : Fintype.card ι ≤ 1) : (d : ℝ) ^ Fintype.card ι * geomMeans row d w ≤ total row G w := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    have h1 : transversals row G = univ := by
      ext T; simp only [mem_transversals, mem_univ, iff_true]
      exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    rw [h0, pow_zero, one_mul, total, h1, geomMeans]
    simp
  · have h1 : Fintype.card ι = 1 := by omega
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h1
    have : Unique ι := ⟨⟨i⟩, hi⟩
    have hc : Fintype.card V = 2 * d := by
      rw [← hG.size i, ← card_univ, ← Set.ncard_coe_finset]
      congr 1; ext x; simp [hi (row x)]
    have ht : total row G w = ∑ x, w x := by
      rw [total]
      refine sum_nbij' (fun T => T i) (fun x _ => x) (by simp) ?_ ?_ (by simp) ?_
      · intro x _
        exact mem_transversals.2 ⟨fun j => (hi _).trans (hi j).symm, fun _ _ h => G.irrefl h⟩
      · intro T _; exact funext fun j => by rw [hi j]
      · intro T _; rw [Fintype.prod_unique]; exact congrArg (fun j => w (T j)) (hi _)
    have hp := pow_card_mul_prod_le (univ : Finset V) w fun x _ => (hw x).le
    rw [card_univ, hc] at hp
    have hS : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => (hw x).le
    have hP : 0 ≤ ∏ x, w x := prod_nonneg fun x _ => (hw x).le
    rw [ht, h1, pow_one, geomMeans_eq _ _ fun x => (hw x).le]
    refine le_of_pow_le_pow_left₀ (n := 2 * d) (by omega) hS ?_
    have e : ((∏ x, w x) ^ (1 / (2 * d) : ℝ)) ^ (2 * d) = ∏ x, w x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]
      push_cast
      rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    rw [mul_pow, e]
    refine le_trans ?_ hp
    have : (d : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by push_cast; linarith
    gcongr

/-- From a system below the geometric means to a connected one with at least two rows. The new weight
is a restriction of the old one. -/
theorem exists_connected (hd : 0 < d) : ∀ (n : ℕ) (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι)
    (G : SimpleGraph V) (w : V → ℝ), Fintype.card ι = n → IsSystem row d G → (∀ x, 0 < w x) →
    total row G w < (d : ℝ) ^ Fintype.card ι * geomMeans row d w →
    ∃ (ι' V' : Type) (_ : Fintype ι') (_ : Fintype V') (row' : V' → ι') (G' : SimpleGraph V')
      (f : V' → V), IsSystem row' d G' ∧ 2 ≤ Fintype.card ι' ∧
      (∀ S, IsCut S → ∃ x y, G'.Adj x y ∧ row' x ∈ S ∧ row' y ∉ S) ∧
      total row' G' (fun x => w (f x)) <
        (d : ℝ) ^ Fintype.card ι' * geomMeans row' d (fun x => w (f x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι V _ _ row G w hn hG hw hlt
    by_cases hcon : ∀ S, IsCut S → ∃ x y, G.Adj x y ∧ row x ∈ S ∧ row y ∉ S
    · refine ⟨ι, V, inferInstance, inferInstance, row, G, id, hG, ?_, hcon, hlt⟩
      by_contra h
      exact absurd (le_total_of_card_le_one hG hd hw (by omega)) (not_le.2 hlt)
    · push Not at hcon
      obtain ⟨S, hS, hno⟩ := hcon
      obtain ⟨p, hp⟩ : ∃ p : ι → Prop, ∀ i, p i ↔ i ∈ S := ⟨_, fun _ => Iff.rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : ι → Prop, ∀ i, q i ↔ ¬ p i := ⟨_, fun _ => Iff.rfl⟩
      have hmul := total_mul_le row G (fun x => (hw x).le) hq fun x y hxy hx => by
        by_contra hy; exact hy ((hp _).2 (hno x y hxy ((hp _).1 hx)))
      have hgm := geomMeans_mul row d (fun x => (hw x).le) hq
      have hcard := card_split hq
      have c1 : 0 < Fintype.card {i // p i} :=
        Fintype.card_pos_iff.2 ⟨⟨hS.1.choose, (hp _).2 hS.1.choose_spec⟩⟩
      have c2 : 0 < Fintype.card {i // q i} :=
        Fintype.card_pos_iff.2 ⟨⟨hS.2.choose, (hq _).2 fun h => hS.2.choose_spec ((hp _).1 h)⟩⟩
      have step : ∀ q : ι → Prop, Fintype.card {i // q i} < n →
          total (subRow row q) (G.comap fun x : {x // q (row x)} => (x : V)) (fun x => w x) <
            (d : ℝ) ^ Fintype.card {i // q i} * geomMeans (subRow row q) d (fun x => w x) →
          ∃ (ι' V' : Type) (_ : Fintype ι') (_ : Fintype V') (row' : V' → ι') (G' : SimpleGraph V')
            (f : V' → V), IsSystem row' d G' ∧ 2 ≤ Fintype.card ι' ∧
            (∀ S, IsCut S → ∃ x y, G'.Adj x y ∧ row' x ∈ S ∧ row' y ∉ S) ∧
            total row' G' (fun x => w (f x)) <
              (d : ℝ) ^ Fintype.card ι' * geomMeans row' d (fun x => w (f x)) := by
        intro q hq hlt'
        obtain ⟨ι', V', i1, i2, row', G', f, h1, h2, h3, h4⟩ :=
          ih _ hq _ _ (subRow row q) _ (fun x => w x) rfl (sub_isSystem hG q) (fun x => hw x) hlt'
        exact ⟨ι', V', i1, i2, row', G', fun x => (f x : V), h1, h2, h3, h4⟩
      by_cases h1 : total (subRow row p) (G.comap fun x : {x // p (row x)} => (x : V)) (fun x => w x) <
            (d : ℝ) ^ Fintype.card {i // p i} * geomMeans (subRow row p) d (fun x => w x)
      · exact step p (by omega) h1
      · refine step q (by omega) ?_
        by_contra h2
        rw [not_lt] at h1 h2
        refine absurd hlt (not_lt.2 (le_trans (le_of_eq ?_) ((mul_le_mul h1 h2 ?_ ?_).trans hmul)))
        · rw [← hgm, ← hcard, pow_add]; ring
        · have := geomMeans_pos (subRow row q) d (w := fun x => w x) fun x => hw x
          positivity
        · exact total_nonneg _ _ fun x => (hw x).le

end Uncontract
