import CacE0a
import CacE1a
import CacE1b
import CacE2a
import CacE2b
import CacE2c
import CacE3a
import CacE3b
import CacE4a
import CacE5a
import CacE6a
import CacZ1
import CacZ2
import CacZ3
import CacZ4
import CacZ5
import CacZ6

/-!
# The finite statement

The levels of the enumeration are put together. `finBig` and `fin1` are the two finite statements
that the induction over cycles needs, so all cycles and links have rooted laws.
-/

set_option maxRecDepth 100000

namespace Cactus

lemma run_of {n : ℕ} {H : ℕ → Lk} (hV : V n H) (hK : NoK n H) (hS : Sat n H) (hn : 1 ≤ n) :
    Run n H := by
  refine ⟨hV.ne, fun i hi a => ?_, fun i hi a => ?_, hV.deg, hK, hS.1⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · have := hV.root a; omega
    · have := hV.deg (i - 1) (by omega) a
      rw [Nat.sub_add_cancel h] at this; omega
  · rcases hi.eq_or_lt with rfl | h
    · have := hV.root a; omega
    · have := hV.deg i h a; omega

/-- splitting the list of hints into files -/
lemma all_app {α : Type*} {f : α → Bool} {l l' : List α} (h : l.all f = true) (h' : l'.all f = true) :
    ∀ x ∈ l ++ l', f x = true := fun x hx =>
  (List.mem_append.1 hx).elim (List.all_eq_true.1 h x) (List.all_eq_true.1 h' x)

theorem cov1' : Cov' 1 lR1.flatten :=
  cov_step (S := lS0a) F1_ok WT_ok (by decide +kernel) (List.all_eq_true.1 lS0a_ok) cov0

theorem cov1 : Cov 1 lT1.flatten := cov_split (U := lU1) WT_ok (by decide +kernel) (by decide +kernel) cov1'

theorem cov2' : Cov' 2 lR2.flatten :=
  cov_step (S := lS1a ++ lS1b) F1_ok WT_ok (by decide +kernel) (all_app lS1a_ok lS1b_ok) cov1

theorem cov2 : Cov 2 lT2.flatten := cov_split (U := lU2) WT_ok (by decide +kernel) (by decide +kernel) cov2'

theorem cov3' : Cov' 3 lR3.flatten :=
  cov_step (S := lS2a ++ (lS2b ++ lS2c)) F1_ok WT_ok (by decide +kernel)
    (all_app lS2a_ok (List.all_eq_true.2 (all_app lS2b_ok lS2c_ok))) cov2

theorem cov3 : Cov 3 lT3.flatten := cov_split (U := lU3) WT_ok (by decide +kernel) (by decide +kernel) cov3'

theorem cov4' : Cov' 4 lR4.flatten :=
  cov_step (S := lS3a ++ lS3b) F1_ok WT_ok (by decide +kernel) (all_app lS3a_ok lS3b_ok) cov3

theorem cov4 : Cov 4 lT4.flatten := cov_split (U := lU4) WT_ok (by decide +kernel) (by decide +kernel) cov4'

theorem cov5' : Cov' 5 lR5.flatten :=
  cov_step (S := lS4a) F1_ok WT_ok (by decide +kernel) (List.all_eq_true.1 lS4a_ok) cov4

theorem cov5 : Cov 5 lT5.flatten := cov_split (U := lU5) WT_ok (by decide +kernel) (by decide +kernel) cov5'

theorem cov6' : Cov' 6 lR6.flatten :=
  cov_step (S := lS5a) F1_ok WT_ok (by decide +kernel) (List.all_eq_true.1 lS5a_ok) cov5

theorem cov6 : Cov 6 lT6.flatten := cov_split (U := lU6) WT_ok (by decide +kernel) (by decide +kernel) cov6'

theorem cov7' : Cov' 7 lR7.flatten :=
  cov_step (S := lS6a) F1_ok WT_ok (by decide +kernel) (List.all_eq_true.1 lS6a_ok) cov6

/-- **Every run of seven rows with exactly two neighbours has a removable window**, if no conflict
can be added between neighbouring rows and no link contains a `K₂₂`. -/
theorem run7 {H : ℕ → Lk} (h : Run 7 H) : Win 7 6 H := by
  rcases cov7' H h with h | ⟨l, hl, -⟩
  · exact h
  · have : lR7.flatten = [] := by decide +kernel
    rw [this] at hl; cases hl

lemma close_level {n : ℕ} {R : Tb} {Z : Lv} (hn : 2 ≤ n) (h1 : Cov' n R.flatten)
    (h2 : Z.map Prod.fst = R.flatten) (h3 : Z.all (closeAll CT 0) = true) {H : ℕ → Lk}
    (hV : V n H) (hK : NoK n H) (hS : Sat n H) : RC n H ∨ Win n (n - 1) H := by
  rcases h1 H (run_of hV hK hS (by omega)) with h | ⟨l, hl, h⟩
  · exact Or.inr h
  · rw [← h2] at hl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
    exact Or.inl (close_spec CT_ok (List.all_eq_true.1 h3 z hz) hn hV hS h)

theorem finBig : FinBig := by
  intro n hn H hV hK hS
  have key : RC n H ∨ Win n (n - 1) H := by
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with
      rfl | rfl | rfl | rfl | rfl | h7
    · exact close_level (Z := lZ2) hn cov2' (by decide +kernel) lZ2_ok hV hK hS
    · exact close_level (Z := lZ3) hn cov3' (by decide +kernel) lZ3_ok hV hK hS
    · exact close_level (Z := lZ4) hn cov4' (by decide +kernel) lZ4_ok hV hK hS
    · exact close_level (Z := lZ5) hn cov5' (by decide +kernel) lZ5_ok hV hK hS
    · exact close_level (Z := lZ6) hn cov6' (by decide +kernel) lZ6_ok hV hK hS
    · exact Or.inr ((run7 ((run_of hV hK hS (by omega)).le h7)).mono h7 (by omega))
  rcases key with h | ⟨i, k, M, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, k, M, h1, by omega, h3, h4⟩

/-- every link has a rooted law -/
theorem links (K : Lk) (h1 : ∀ a, dout K a ≤ 2) (h2 : ∀ b, din K b ≤ 2) (h3 : ∃ a b, K a b = true) :
    RC 1 (lnk K) := link_rooted F2_ok CT_ok links_ok h1 h2 h3

/-- **every cycle of rows has a law that is rooted at any of its rows** -/
theorem all_cycles : ∀ n, 1 ≤ n → ∀ H, V n H → RC n H := cycles (fin1_of_links links) finBig

end Cactus
