module

public import FewRows.PatternEquality
public import FewRows.Data.Rows7.Piece69
public import FewRows.Data.Rows7.Pairs
public import FewRows.Data.Rows7.Groups17
public import FewRows.Data.Rows7.Groups18
public import FewRows.Data.Rows7.Groups19
public import FewRows.Data.Rows7.Groups20
public import FewRows.Data.Rows7.Groups21
public import FewRows.Data.Rows7.Groups22
public import FewRows.Data.Rows7.Groups23
public import FewRows.Data.Rows7.Groups24
public import FewRows.Data.Rows7.Groups25
public import FewRows.Data.Rows7.Groups26
public import FewRows.Data.Rows7.Groups27
public import FewRows.Data.Rows7.Groups28
public import FewRows.Data.Rows7.Groups29
public import FewRows.Data.Rows7.Groups30
public import FewRows.Data.Rows7.Groups31
public import FewRows.Data.Rows7.Groups32
public import FewRows.Data.Rows7.Groups33
public import FewRows.Data.Rows7.Groups34
public import FewRows.Data.Rows7.Groups35
public import FewRows.Data.Rows7.Groups36
public import FewRows.Data.Rows7.Groups37
public import FewRows.Data.Rows7.Groups38
public import FewRows.Data.Rows7.Groups39
public import FewRows.Data.Rows7.Groups40
public import FewRows.Data.Rows7.Groups41
public import FewRows.Data.Rows7.Groups42
public import FewRows.Data.Rows7.Groups43
public import FewRows.Data.Rows7.Groups44
public import FewRows.Data.Rows7.Groups45
public import FewRows.Data.Rows7.Groups46
public import FewRows.Data.Rows7.Groups47
public import FewRows.Data.Rows7.Groups48
public import FewRows.Data.Rows7.Groups49
public import FewRows.Data.Rows7.Groups50
public import FewRows.Data.Rows7.Groups51
public import FewRows.Data.Rows7.Groups52
public import FewRows.Data.Rows7.Groups53
public import FewRows.Data.Rows7.Groups54
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FewRows

def rows7Other : List Group :=
  rows7Groups17 ++ rows7Groups18 ++ rows7Groups19 ++ rows7Groups20 ++ rows7Groups21 ++ rows7Groups22
  ++ rows7Groups23 ++ rows7Groups24 ++ rows7Groups25 ++ rows7Groups26 ++ rows7Groups27 ++
  rows7Groups28 ++ rows7Groups29 ++ rows7Groups30 ++ rows7Groups31 ++ rows7Groups32 ++ rows7Groups33
  ++ rows7Groups34 ++ rows7Groups35 ++ rows7Groups36 ++ rows7Groups37 ++ rows7Groups38 ++
  rows7Groups39 ++ rows7Groups40 ++ rows7Groups41 ++ rows7Groups42 ++ rows7Groups43 ++ rows7Groups44
  ++ rows7Groups45 ++ rows7Groups46 ++ rows7Groups47 ++ rows7Groups48 ++ rows7Groups49 ++
  rows7Groups50 ++ rows7Groups51 ++ rows7Groups52 ++ rows7Groups53 ++ rows7Groups54

theorem rows7Special_valid : rows7Special.all (Group.valid 7 6 15) = true := by
  simp only [rows7Special, List.all_append, Bool.and_self,
    rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
    rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
    rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
    rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
    rows7Groups16_valid]

theorem rows7Special_unmarked : rows7Special.all (fun g ↦ Nat.beq g.mark 0) = true := by
  simp only [rows7Special, List.all_append, Bool.and_self,
    rows7Groups0_unmarked, rows7Groups1_unmarked, rows7Groups2_unmarked, rows7Groups3_unmarked,
    rows7Groups4_unmarked, rows7Groups5_unmarked, rows7Groups6_unmarked, rows7Groups7_unmarked,
    rows7Groups8_unmarked, rows7Groups9_unmarked, rows7Groups10_unmarked, rows7Groups11_unmarked,
    rows7Groups12_unmarked, rows7Groups13_unmarked, rows7Groups14_unmarked, rows7Groups15_unmarked,
    rows7Groups16_unmarked]

theorem rows7Other_valid : rows7Other.all (Group.valid 7 6 15) = true := by
  simp only [rows7Other, List.all_append, Bool.and_self,
    rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid, rows7Groups20_valid,
    rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid, rows7Groups24_valid,
    rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid, rows7Groups28_valid,
    rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid, rows7Groups32_valid,
    rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid, rows7Groups36_valid,
    rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid, rows7Groups40_valid,
    rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid, rows7Groups44_valid,
    rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid, rows7Groups48_valid,
    rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid, rows7Groups52_valid,
    rows7Groups53_valid, rows7Groups54_valid]

theorem rows7Other_nonneg : rows7Other.all Group.nonneg = true := by
  simp only [rows7Other, List.all_append, Bool.and_self,
    rows7Groups17_nonneg, rows7Groups18_nonneg, rows7Groups19_nonneg, rows7Groups20_nonneg,
    rows7Groups21_nonneg, rows7Groups22_nonneg, rows7Groups23_nonneg, rows7Groups24_nonneg,
    rows7Groups25_nonneg, rows7Groups26_nonneg, rows7Groups27_nonneg, rows7Groups28_nonneg,
    rows7Groups29_nonneg, rows7Groups30_nonneg, rows7Groups31_nonneg, rows7Groups32_nonneg,
    rows7Groups33_nonneg, rows7Groups34_nonneg, rows7Groups35_nonneg, rows7Groups36_nonneg,
    rows7Groups37_nonneg, rows7Groups38_nonneg, rows7Groups39_nonneg, rows7Groups40_nonneg,
    rows7Groups41_nonneg, rows7Groups42_nonneg, rows7Groups43_nonneg, rows7Groups44_nonneg,
    rows7Groups45_nonneg, rows7Groups46_nonneg, rows7Groups47_nonneg, rows7Groups48_nonneg,
    rows7Groups49_nonneg, rows7Groups50_nonneg, rows7Groups51_nonneg, rows7Groups52_nonneg,
    rows7Groups53_nonneg, rows7Groups54_nonneg]

/-- The group of the patterns with all labels in one row. -/
def rows7Row : Group := rows7Groups17.getD 0 ⟨[], [], 0, 0, []⟩

theorem rows7Row_isRow : rows7Row.isRow = true := by
  decide +kernel

theorem rows7Row_mem : rows7Row ∈ rows7Other := by
  have : rows7Row ∈ rows7Groups17 := by
    unfold rows7Row
    rw [List.getD_eq_getElem _ _ (by decide +kernel)]
    exact List.getElem_mem _
  simp only [rows7Other, List.mem_append, this, true_or]

section

variable {V : Type*} [Fintype V] (G : ConflictGraph V (Fin 7))
  (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)

include loop

theorem rows7_table0 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys0 rows7Sum0_1 b (extraPart G 7 0 rows7Start +
        groupPart G 6 0 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start0
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step0_1
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table1 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys1 rows7Sum1_1 b (extraPart G 7 1 rows7Start +
        groupPart G 6 1 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step1_1
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table2 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys2 rows7Sum2_2 b (extraPart G 7 2 rows7Start +
        groupPart G 6 2 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start2
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid])
    rows7_step2_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups22_valid, rows7Groups23_valid, rows7Groups24_valid, rows7Groups25_valid,
      rows7Groups26_valid, rows7Groups27_valid, rows7Groups28_valid, rows7Groups29_valid,
      rows7Groups30_valid, rows7Groups31_valid, rows7Groups32_valid, rows7Groups33_valid,
      rows7Groups34_valid, rows7Groups35_valid, rows7Groups36_valid, rows7Groups37_valid,
      rows7Groups38_valid, rows7Groups39_valid, rows7Groups40_valid, rows7Groups41_valid,
      rows7Groups42_valid, rows7Groups43_valid, rows7Groups44_valid, rows7Groups45_valid,
      rows7Groups46_valid, rows7Groups47_valid, rows7Groups48_valid, rows7Groups49_valid,
      rows7Groups50_valid, rows7Groups51_valid, rows7Groups52_valid, rows7Groups53_valid,
      rows7Groups54_valid])
    rows7_step2_2
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table3 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys3 rows7Sum3_1 b (extraPart G 7 3 rows7Start +
        groupPart G 6 3 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start3
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step3_1
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table4 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys4 rows7Sum4_2 b (extraPart G 7 4 rows7Start +
        groupPart G 6 4 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start4
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid])
    rows7_step4_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step4_2
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table5 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys5 rows7Sum5_2 b (extraPart G 7 5 rows7Start +
        groupPart G 6 5 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start5
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid])
    rows7_step5_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups27_valid, rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid,
      rows7Groups31_valid, rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid,
      rows7Groups35_valid, rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid,
      rows7Groups39_valid, rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid,
      rows7Groups43_valid, rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid,
      rows7Groups47_valid, rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid,
      rows7Groups51_valid, rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step5_2
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table6 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys6 rows7Sum6_3 b (extraPart G 7 6 rows7Start +
        groupPart G 6 6 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start6
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid])
    rows7_step6_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups19_valid, rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid,
      rows7Groups23_valid, rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid,
      rows7Groups27_valid])
    rows7_step6_2
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step6_3
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table7 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys7 rows7Sum7_10 b (extraPart G 7 7 rows7Start +
        groupPart G 6 7 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start7
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid])
    rows7_step7_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups2_valid, rows7Groups3_valid, rows7Groups4_valid])
    rows7_step7_2
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid, rows7Groups8_valid,
      rows7Groups9_valid])
    rows7_step7_3
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups10_valid, rows7Groups11_valid, rows7Groups12_valid, rows7Groups13_valid,
      rows7Groups14_valid, rows7Groups15_valid, rows7Groups16_valid, rows7Groups17_valid,
      rows7Groups18_valid, rows7Groups19_valid, rows7Groups20_valid])
    rows7_step7_4
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid])
    rows7_step7_5
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups24_valid, rows7Groups25_valid])
    rows7_step7_6
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups26_valid, rows7Groups27_valid, rows7Groups28_valid, rows7Groups29_valid,
      rows7Groups30_valid])
    rows7_step7_7
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups31_valid, rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid,
      rows7Groups35_valid])
    rows7_step7_8
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid])
    rows7_step7_9
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid, rows7Groups44_valid,
      rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid, rows7Groups48_valid,
      rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid, rows7Groups52_valid,
      rows7Groups53_valid, rows7Groups54_valid])
    rows7_step7_10
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table8 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys8 rows7Sum8_4 b (extraPart G 7 8 rows7Start +
        groupPart G 6 8 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start8
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid])
    rows7_step8_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups14_valid, rows7Groups15_valid, rows7Groups16_valid, rows7Groups17_valid,
      rows7Groups18_valid, rows7Groups19_valid, rows7Groups20_valid, rows7Groups21_valid,
      rows7Groups22_valid, rows7Groups23_valid, rows7Groups24_valid, rows7Groups25_valid])
    rows7_step8_2
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups26_valid, rows7Groups27_valid, rows7Groups28_valid, rows7Groups29_valid,
      rows7Groups30_valid, rows7Groups31_valid, rows7Groups32_valid, rows7Groups33_valid,
      rows7Groups34_valid, rows7Groups35_valid, rows7Groups36_valid, rows7Groups37_valid,
      rows7Groups38_valid, rows7Groups39_valid, rows7Groups40_valid, rows7Groups41_valid,
      rows7Groups42_valid, rows7Groups43_valid, rows7Groups44_valid, rows7Groups45_valid])
    rows7_step8_3
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups46_valid, rows7Groups47_valid, rows7Groups48_valid, rows7Groups49_valid,
      rows7Groups50_valid, rows7Groups51_valid, rows7Groups52_valid, rows7Groups53_valid,
      rows7Groups54_valid])
    rows7_step8_4
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table9 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys9 rows7Sum9_9 b (extraPart G 7 9 rows7Start +
        groupPart G 6 9 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start9
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid])
    rows7_step9_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups6_valid, rows7Groups7_valid])
    rows7_step9_2
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups8_valid, rows7Groups9_valid])
    rows7_step9_3
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups10_valid, rows7Groups11_valid, rows7Groups12_valid, rows7Groups13_valid,
      rows7Groups14_valid, rows7Groups15_valid, rows7Groups16_valid, rows7Groups17_valid,
      rows7Groups18_valid, rows7Groups19_valid, rows7Groups20_valid, rows7Groups21_valid,
      rows7Groups22_valid, rows7Groups23_valid, rows7Groups24_valid, rows7Groups25_valid,
      rows7Groups26_valid, rows7Groups27_valid, rows7Groups28_valid])
    rows7_step9_4
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid])
    rows7_step9_5
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid])
    rows7_step9_6
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups35_valid, rows7Groups36_valid, rows7Groups37_valid])
    rows7_step9_7
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups38_valid, rows7Groups39_valid, rows7Groups40_valid])
    rows7_step9_8
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid, rows7Groups44_valid,
      rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid, rows7Groups48_valid,
      rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid, rows7Groups52_valid,
      rows7Groups53_valid, rows7Groups54_valid])
    rows7_step9_9
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table10 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys10 rows7Sum10_22 b (extraPart G 7 10 rows7Start +
        groupPart G 6 10 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start10
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid])
    rows7_step10_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups7_valid, rows7Groups8_valid])
    rows7_step10_2
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups9_valid, rows7Groups10_valid])
    rows7_step10_3
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups11_valid
    rows7_step10_4
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups12_valid
    rows7_step10_5
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups13_valid
    rows7_step10_6
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups14_valid
    rows7_step10_7
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups15_valid, rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid,
      rows7Groups19_valid, rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid,
      rows7Groups23_valid, rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid,
      rows7Groups27_valid, rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid])
    rows7_step10_8
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups31_valid, rows7Groups32_valid])
    rows7_step10_9
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups33_valid, rows7Groups34_valid])
    rows7_step10_10
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups35_valid, rows7Groups36_valid])
    rows7_step10_11
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups37_valid, rows7Groups38_valid])
    rows7_step10_12
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups39_valid, rows7Groups40_valid])
    rows7_step10_13
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups41_valid, rows7Groups42_valid])
    rows7_step10_14
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups43_valid
    rows7_step10_15
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups44_valid
    rows7_step10_16
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups45_valid
    rows7_step10_17
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups46_valid
    rows7_step10_18
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups47_valid
    rows7_step10_19
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups48_valid
    rows7_step10_20
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups49_valid
    rows7_step10_21
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups50_valid, rows7Groups51_valid, rows7Groups52_valid, rows7Groups53_valid,
      rows7Groups54_valid])
    rows7_step10_22
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table11 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys11 rows7Sum11_11 b (extraPart G 7 11 rows7Start +
        groupPart G 6 11 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start11
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid])
    rows7_step11_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups13_valid, rows7Groups14_valid])
    rows7_step11_2
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups15_valid
    rows7_step11_3
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid])
    rows7_step11_4
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups42_valid, rows7Groups43_valid])
    rows7_step11_5
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups44_valid, rows7Groups45_valid])
    rows7_step11_6
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups46_valid, rows7Groups47_valid])
    rows7_step11_7
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups48_valid, rows7Groups49_valid])
    rows7_step11_8
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups50_valid, rows7Groups51_valid])
    rows7_step11_9
  replace h := h.step G rows7Format_good loop (S := 15)
    rows7Groups52_valid
    rows7_step11_10
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups53_valid, rows7Groups54_valid])
    rows7_step11_11
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table12 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys12 rows7Sum12_2 b (extraPart G 7 12 rows7Start +
        groupPart G 6 12 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start12
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid])
    rows7_step12_1
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step12_2
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table13 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys13 rows7Sum13_1 b (extraPart G 7 13 rows7Start +
        groupPart G 6 13 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start13
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step13_1
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_table14 : ∃ b < 2 ^ rows7Format.bits,
    Represents rows7Format.bits rows7Format.window (G.keyMean 7)
      rows7Keys14 rows7Sum14_1 b (extraPart G 7 14 rows7Start +
        groupPart G 6 14 (rows7Special ++ rows7Other)) := by
  unfold rows7Special rows7Other
  have h := Represents.start G (F := rows7Format) (K := 7) rows7_start14
  replace h := h.step G rows7Format_good loop (S := 15)
    (by simp only [List.all_append, Bool.and_self,
      rows7Groups0_valid, rows7Groups1_valid, rows7Groups2_valid, rows7Groups3_valid,
      rows7Groups4_valid, rows7Groups5_valid, rows7Groups6_valid, rows7Groups7_valid,
      rows7Groups8_valid, rows7Groups9_valid, rows7Groups10_valid, rows7Groups11_valid,
      rows7Groups12_valid, rows7Groups13_valid, rows7Groups14_valid, rows7Groups15_valid,
      rows7Groups16_valid, rows7Groups17_valid, rows7Groups18_valid, rows7Groups19_valid,
      rows7Groups20_valid, rows7Groups21_valid, rows7Groups22_valid, rows7Groups23_valid,
      rows7Groups24_valid, rows7Groups25_valid, rows7Groups26_valid, rows7Groups27_valid,
      rows7Groups28_valid, rows7Groups29_valid, rows7Groups30_valid, rows7Groups31_valid,
      rows7Groups32_valid, rows7Groups33_valid, rows7Groups34_valid, rows7Groups35_valid,
      rows7Groups36_valid, rows7Groups37_valid, rows7Groups38_valid, rows7Groups39_valid,
      rows7Groups40_valid, rows7Groups41_valid, rows7Groups42_valid, rows7Groups43_valid,
      rows7Groups44_valid, rows7Groups45_valid, rows7Groups46_valid, rows7Groups47_valid,
      rows7Groups48_valid, rows7Groups49_valid, rows7Groups50_valid, rows7Groups51_valid,
      rows7Groups52_valid, rows7Groups53_valid, rows7Groups54_valid])
    rows7_step14_1
  exact h.exists_lt (by decide +kernel) (by simp only [groupPart_append, add_assoc])

theorem rows7_special :
    0 ≤ (rows7Special.map fun g ↦ g.value G 6).sum := by
  have h := Represents.start G (F := rows7PairFormat) (K := 6) rows7_pairStart
  replace h := h.step G rows7PairFormat_good loop rows7Pairs_valid rows7_pairStep
  exact sum_value_nonneg G rows7Special_valid rows7Special_unmarked (by decide) (by decide)
    loop rows7Pairs_valid rows7Pairs_nonneg
    (h.nonneg (by decide +kernel) rows7_pairNonneg (G.keyMean_nonneg _))

/-- The certificate for 7 rows. -/
theorem rows7_tables :
    PatternTables G 6 1048576 16384 493921030132790722560
      12 341 13 0 15 rows7Special rows7Other := by
  refine ⟨by decide, loop, by decide, by decide, rows7Special_valid, rows7Other_valid,
    rows7Other_nonneg, rows7_special G loop, fun s hs ↦ ?_⟩
  interval_cases s
  · obtain ⟨b, hb, h⟩ := rows7_table0 G loop
    exact h.nonneg hb rows7_nonneg0 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table1 G loop
    exact h.nonneg hb rows7_nonneg1 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table2 G loop
    exact h.nonneg hb rows7_nonneg2 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table3 G loop
    exact h.nonneg hb rows7_nonneg3 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table4 G loop
    exact h.nonneg hb rows7_nonneg4 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table5 G loop
    exact h.nonneg hb rows7_nonneg5 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table6 G loop
    exact h.nonneg hb rows7_nonneg6 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table7 G loop
    exact h.nonneg hb rows7_nonneg7 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table8 G loop
    exact h.nonneg hb rows7_nonneg8 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table9 G loop
    exact h.nonneg hb rows7_nonneg9 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table10 G loop
    exact h.nonneg hb rows7_nonneg10 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table11 G loop
    exact h.nonneg hb rows7_nonneg11 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table12 G loop
    exact h.nonneg hb rows7_nonneg12 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table13 G loop
    exact h.nonneg hb rows7_nonneg13 (G.keyMean_nonneg _)
  · obtain ⟨b, hb, h⟩ := rows7_table14 G loop
    exact h.nonneg hb rows7_nonneg14 (G.keyMean_nonneg _)

theorem rows7_ringKey1 : G.keyMean 7 156797325040464978016 ≤
    extraPart G 7 3 rows7Start + groupPart G 6 3 (rows7Special ++ rows7Other) := by
  obtain ⟨b, hb, h⟩ := rows7_table3 G loop
  exact h.le_of_positiveAt hb rows7_nonneg3 (G.keyMean_nonneg _) (i := 66) (by
    decide +kernel)

theorem rows7_ringKey2 : G.keyMean 7 156797395409209155680 ≤
    extraPart G 7 3 rows7Start + groupPart G 6 3 (rows7Special ++ rows7Other) := by
  obtain ⟨b, hb, h⟩ := rows7_table3 G loop
  exact h.le_of_positiveAt hb rows7_nonneg3 (G.keyMean_nonneg _) (i := 67) (by
    decide +kernel)

theorem rows7_ringKey3 : G.keyMean 7 84163269837916758032 ≤
    extraPart G 7 1 rows7Start + groupPart G 6 1 (rows7Special ++ rows7Other) := by
  obtain ⟨b, hb, h⟩ := rows7_table1 G loop
  exact h.le_of_positiveAt hb rows7_nonneg1 (G.keyMean_nonneg _) (i := 55) (by
    decide +kernel)

theorem rows7_ringKey4 : G.keyMean 7 84163269838186246240 ≤
    extraPart G 7 1 rows7Start + groupPart G 6 1 (rows7Special ++ rows7Other) := by
  obtain ⟨b, hb, h⟩ := rows7_table1 G loop
  exact h.le_of_positiveAt hb rows7_nonneg1 (G.keyMean_nonneg _) (i := 85) (by
    decide +kernel)

theorem rows7_ringKey5 : G.keyMean 7 167317733493511831560 ≤
    extraPart G 7 6 rows7Start + groupPart G 6 6 (rows7Special ++ rows7Other) := by
  obtain ⟨b, hb, h⟩ := rows7_table6 G loop
  exact h.le_of_positiveAt hb rows7_nonneg6 (G.keyMean_nonneg _) (i := 520) (by
    decide +kernel)

/-- If the bound is attained, the conflicts form a ring. -/
theorem rows7_hasRing (pos : ∀ v, 0 < G.weight v)
    (eq : ((16384 : ℕ) : ℝ) * (Nat.factorial 7 : ℝ) =
      ((1048576 : ℕ) : ℝ) * G.keyMean 7 493921030132790722560) : G.HasRing := by
  have h := rows7_tables G loop
  exact hasRing_of_keyMean pos loop
    (Group.mass_eq_half rows7Row_isRow (h.value_eq_zero eq rows7Row_mem) pos loop)
    (h.keyMean_eq_zero eq (by decide) (rows7_ringKey1 G loop))
    (h.keyMean_eq_zero eq (by decide) (rows7_ringKey2 G loop))
    (h.keyMean_eq_zero eq (by decide) (rows7_ringKey3 G loop))
    (h.keyMean_eq_zero eq (by decide) (rows7_ringKey4 G loop))
    (h.keyMean_eq_zero eq (by decide) (rows7_ringKey5 G loop))

end

open Finset in
open scoped Classical in
/-- The bound for 7 weighted rows. -/
theorem rows7_two_div_le {L : Fin 7 → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 7 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  two_div_le_of_tables (by decide) ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
    nonneg total G conflicts (rows7_tables _ (loop_ofSimpleGraph _ _ _ _))

end FewRows
