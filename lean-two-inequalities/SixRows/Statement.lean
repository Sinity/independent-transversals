import Check
import SixEquality

open Finset
open scoped Classical

variable {R : Type} {L : R → Type} [Fintype R] [∀ r, Fintype (L r)]

/-- The deletion statement in terms of actual counts, without any auxiliary hypotheses. -/
theorem six_rows_reciprocal (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    (∀ r, 0 < count G m 0 (univ.erase r)) ∧ ∑ r, 1 / count G m 0 (univ.erase r) ≤ 1 :=
  ChargeJoin.six sys hc

/-- The case of equality. No label of positive mass has partners of positive mass in two rows.
Either all rows have link masses with sum `2`, and one link mass is `1`. Or one row has no links, the
others have link masses with sum `2`, and no link mass is above `1`. -/
theorem six_rows_equality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∀ u v w, 0 < m u → 0 < m v → 0 < m w → G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 →
        v.1 = w.1) ∧
      (((∀ r, ∑ c, linkMass G m r c = 2) ∧ ∃ b c, linkMass G m b c = 1) ∨
        ∃ r, ∑ c, linkMass G m r c = 0 ∧ (∀ b, b ≠ r → ∑ c, linkMass G m b c = 2) ∧
          ∀ b c, linkMass G m b c ≤ 1) := by
  rw [linkMass_eq]
  refine (SixEq.equality sys hc).trans (and_congr_left' ⟨fun h u v w hu hv hw huv huw ↦
    h u v w ⟨huv,hu.ne',hv.ne'⟩ ⟨huw,hu.ne',hw.ne'⟩,fun h u v w huv huw ↦ ?_⟩)
  exact h u v w ((sys.nonneg u).lt_of_ne' huv.2.1) ((sys.nonneg v).lt_of_ne' huv.2.2)
    ((sys.nonneg w).lt_of_ne' huw.2.2) huv.1 huw.1

/-- The deletion counts with equality: six times `6`, or `4, 4, 8, 8, 8, 8`, or `2` and five times
`10`. -/
theorem six_rows_counts (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (sys : IsSystem G m) (hc : Fintype.card R = 6) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∀ r, count G m 0 (univ.erase r) = 6) ∨
      (∃ b c, b ≠ c ∧ count G m 0 (univ.erase b) = 4 ∧ count G m 0 (univ.erase c) = 4 ∧
        ∀ r, r ≠ b → r ≠ c → count G m 0 (univ.erase r) = 8) ∨
      ∃ b, count G m 0 (univ.erase b) = 2 ∧ ∀ r, r ≠ b → count G m 0 (univ.erase r) = 10 :=
  SixEq.equality_vectors sys hc

/-- The links with equality: every link mass is `0`, `1` or `2`, and if it is `1`, the labels of the
two rows with partners in the other row are completely in conflict. -/
theorem six_rows_links (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (sys : IsSystem G m) (hc : Fintype.card R = 6)
    (equality : ∑ r, 1 / count G m 0 (univ.erase r) = 1) (b c : R) :
    (linkMass G m b c = 0 ∨ linkMass G m b c = 1 ∨ linkMass G m b c = 2) ∧
      (linkMass G m b c = 1 → ∀ a a', 0 < m ⟨b, a⟩ → 0 < m ⟨c, a'⟩ →
        (∃ y, 0 < m ⟨c, y⟩ ∧ G.Adj ⟨b, a⟩ ⟨c, y⟩) → (∃ x, 0 < m ⟨b, x⟩ ∧ G.Adj ⟨b, x⟩ ⟨c, a'⟩) →
          G.Adj ⟨b, a⟩ ⟨c, a'⟩) := by
  obtain ⟨one,sums⟩ := (SixEq.equality sys hc).mp equality
  have h1 := TwoInequalities.links_of_equality one sys.nonneg sys.rows sys.load (fun d ↦ by
    rcases sums with ⟨h,-⟩|⟨r,h,h',-⟩
    · exact Or.inr (h d)
    · by_cases hd : d = r
      · exact Or.inl (hd ▸ h)
      · exact Or.inr (h' d hd)) b c
  rw [linkMass_eq]
  refine ⟨h1.1,fun h2 a a' ha ha' ⟨y,hy,hay⟩ ⟨x,hx,hxa⟩ ↦ ?_⟩
  exact h1.2 h2 a a' x y ⟨hay,ha.ne',hy.ne'⟩ ⟨hxa,hx.ne',ha'.ne'⟩

#print axioms six_rows_reciprocal
#print axioms six_rows_equality
#print axioms six_rows_counts
#print axioms six_rows_links
