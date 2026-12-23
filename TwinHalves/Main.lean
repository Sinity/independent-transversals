module

public import DenseLinks.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import DenseLinks.Graph
import TwinHalves.Twins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphs in which most rows have a twin half

Let every row have `2d` labels and every label at most `d` neighbours in the other rows. Let some
rows have a designated set of `d` labels with the same neighbours, no two of these sets completely
joined. If the other rows form at most two components under dense links, then there are at least
`2dⁿ` independent transversals.
-/

public section

namespace DenseLinks

open Finset

variable {R : Type*} [Fintype R] {L : R → Type*}

private theorem isTwinHalf_toMeasured {d : ℕ} (hd : 0 < d) (e : ∀ r, Fin (2 * d) ≃ L r)
    (G : SimpleGraph (Σ r, L r)) (hdeg : ∀ v, crossDegree G v ≤ d) {r : R} {A : Set (L r)}
    (hA : A.ncard = d)
    (htwin : ∀ v ∈ A, ∀ w ∈ A, ∀ u : Σ r, L r, u.1 ≠ r → G.Adj ⟨r, v⟩ u → G.Adj ⟨r, w⟩ u) :
    (toMeasured hd e G hdeg).IsTwinHalf r (e r ⁻¹' A) where
  half := by
    classical
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hcard : ∑ m, (if m ∈ e r ⁻¹' A then (1 : ℝ) else 0) = d := by
      have h := Set.ncard_image_of_injective (e r ⁻¹' A) (e r).injective
      rw [Equiv.image_preimage, hA] at h
      rw [sum_ite_eq_ncard]
      exact congrArg Nat.cast h.symm
    calc _ = ∑ m, 1 / (d : ℝ) * (if m ∈ e r ⁻¹' A then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun m _ ↦ ?_
          change 1 / (2 * (d : ℝ)) * _ = _
          split_ifs
          · field_simp
          · rw [mul_zero, mul_zero]
      _ = 1 := by rw [← mul_sum, hcard]; field_simp
  twin v hv w hw s x h := ⟨h.1, htwin _ hv _ hw _ (Ne.symm h.1) h.2⟩

theorem two_mul_pow_le_count_of_twins [Nonempty R] (d : ℕ) (hL : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (hdeg : ∀ v, crossDegree G v ≤ d) (J : Set R)
    (A : ∀ r, Set (L r)) (hA : ∀ r ∈ J, (A r).ncard = d)
    (htwin : ∀ r ∈ J, ∀ v ∈ A r, ∀ w ∈ A r, ∀ u : Σ r, L r, u.1 ≠ r →
      G.Adj ⟨r, v⟩ u → G.Adj ⟨r, w⟩ u)
    (hapart : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → ∃ v ∈ A r, ∃ w ∈ A s, ¬ G.Adj ⟨r, v⟩ ⟨s, w⟩)
    (D : SimpleGraph ↥Jᶜ) (hD : ∀ r s, D.Adj r s → ∃ a b, d ≤ a + b ∧
      (∀ v, a ≤ linkDegree G ⟨r, v⟩ s) ∧ ∀ u, b ≤ linkDegree G ⟨s, u⟩ r)
    (hcomp : Nat.card D.ConnectedComponent ≤ 2) :
    2 * d ^ Fintype.card R ≤ count G := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero, mul_zero]
    exact Nat.zero_le _
  have hfin : ∀ r, Finite (L r) := fun r ↦ Nat.finite_of_card_ne_zero (by rw [hL]; lia)
  let e : ∀ r, Fin (2 * d) ≃ L r := fun r ↦ (Finite.equivFinOfCardEq (hL r)).symm
  refine two_mul_pow_le_count_of_goodUpTo hd e G hdeg ?_
  set G' := toMeasured hd e G hdeg with hG'
  have twin : ∀ r ∈ J, G'.IsTwinHalf r (e r ⁻¹' A r) := fun r hr ↦
    isTwinHalf_toMeasured hd e G hdeg (hA r hr) (htwin r hr)
  have apart : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → G'.Apart r (e r ⁻¹' A r) s (e s ⁻¹' A s) := by
    intro r hr s hs hrs
    obtain ⟨v, hv, w, hw, h⟩ := hapart r hr s hs hrs
    refine ⟨(e r).symm v, by simpa using hv, (e s).symm w, by simpa using hw, fun h' ↦ h ?_⟩
    simpa using h'.2
  by_cases hJ : ∃ r, r ∉ J
  · -- colour the rows outside `J` by their components
    have hK0 : 0 < #{r | r ∉ J} := card_pos.mpr (hJ.imp fun r hr ↦ by simpa using hr)
    have := Fintype.ofFinite D.ConnectedComponent
    rw [Nat.card_eq_fintype_card, ← Fintype.card_bool] at hcomp
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcomp
    let κ : R → Bool := fun r ↦ if h : r ∈ J then true else f (D.connectedComponentMk ⟨r, h⟩)
    have hκ : ∀ r (h : r ∉ J), κ r = f (D.connectedComponentMk ⟨r, h⟩) := fun r h ↦ dite_eq_right h
    have hcard : #{r | r ∉ J} - 1 + #{r | r ∈ J} = Fintype.card R - 1 := by
      have := card_filter_add_card_filter_not (s := (univ : Finset R)) (· ∈ J)
      rw [card_univ] at this
      lia
    rw [← hcard]
    refine G'.goodUpTo_of_twins κ {r | r ∉ J} {r | r ∈ J} _ (fun r ↦ e r ⁻¹' A r)
      (disjoint_filter.mpr fun _ _ h h' ↦ h' h) (fun r hr ↦ twin r (by simpa using hr))
      (fun r hr s hs ↦ apart r (by simpa using hr) s (by simpa using hs))
      (fun r _ _ ↦ by simpa using em (r ∈ J)) fun r hr s hs hrs ↦ ?_
    replace hr : r ∉ J := by simpa using hr
    replace hs : s ∉ J := by simpa using hs
    rw [hκ r hr, hκ s hs] at hrs
    have hreach := SimpleGraph.ConnectedComponent.exact (f.injective hrs)
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    refine hreach.lift (fun x : ↥Jᶜ ↦ (x : R)) fun a b hab ↦ ?_
    obtain ⟨x, y, hxy, hx, hy⟩ := hD a b hab
    have hne : (a : R) ≠ b := fun h ↦ hab.ne (Subtype.ext h)
    have hxy' : (d : ℝ) ≤ x + y := by exact_mod_cast hxy
    refine ⟨mem_filter.mpr ⟨mem_univ _, a.2⟩, mem_filter.mpr ⟨mem_univ _, b.2⟩, hne, ?_,
      x / (2 * d), y / (2 * d), ?_, fun v _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [hκ a a.2, hκ b b.2]
      exact congrArg f (SimpleGraph.ConnectedComponent.sound hab.reachable)
    · rw [← add_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [hG', nbrMass_toMeasured hd e G hdeg hne]
      gcongr
      exact hx _
    · rw [hG', nbrMass_toMeasured hd e G hdeg hne.symm]
      gcongr
      exact hy _
  · -- every row has a twin half: keep one of them
    push Not at hJ
    obtain ⟨r₀⟩ := ‹Nonempty R›
    have hcard : #{r₀} - 1 + #(univ.erase r₀) = Fintype.card R - 1 := by
      rw [card_singleton, card_erase_of_mem (mem_univ r₀), card_univ, Nat.sub_self, zero_add]
    rw [← hcard]
    refine G'.goodUpTo_of_twins (fun _ ↦ true) {r₀} (univ.erase r₀) _ (fun r ↦ e r ⁻¹' A r)
      (by simp) (fun r _ ↦ twin r (hJ r)) (fun r _ s _ ↦ apart r (hJ r) s (hJ s))
      (fun r _ _ ↦ ?_) fun r hr s hs _ ↦ ?_
    · rcases eq_or_ne r r₀ with rfl | h
      exacts [.inr (mem_singleton_self r), .inl (mem_erase.mpr ⟨h, mem_univ r⟩)]
    · rw [mem_singleton.mp hr, mem_singleton.mp hs]

end DenseLinks
