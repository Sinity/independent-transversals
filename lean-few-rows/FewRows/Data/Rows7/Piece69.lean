module

public import FewRows.Data.Rows7.Groups0
public import FewRows.Data.Rows7.Groups1
public import FewRows.Data.Rows7.Groups10
public import FewRows.Data.Rows7.Groups11
public import FewRows.Data.Rows7.Groups12
public import FewRows.Data.Rows7.Groups13
public import FewRows.Data.Rows7.Groups14
public import FewRows.Data.Rows7.Groups15
public import FewRows.Data.Rows7.Groups16
public import FewRows.Data.Rows7.Groups17
public import FewRows.Data.Rows7.Groups18
public import FewRows.Data.Rows7.Groups19
public import FewRows.Data.Rows7.Groups2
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
public import FewRows.Data.Rows7.Groups3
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
public import FewRows.Data.Rows7.Groups4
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
public import FewRows.Data.Rows7.Groups5
public import FewRows.Data.Rows7.Groups50
public import FewRows.Data.Rows7.Groups51
public import FewRows.Data.Rows7.Groups52
public import FewRows.Data.Rows7.Groups53
public import FewRows.Data.Rows7.Groups54
public import FewRows.Data.Rows7.Groups6
public import FewRows.Data.Rows7.Groups7
public import FewRows.Data.Rows7.Groups8
public import FewRows.Data.Rows7.Groups9
public import FewRows.Data.Rows7.Piece68
public import FewRows.Data.Rows7.Tables

@[expose] public section

namespace FewRows

def rows7Sum13_1 : Table Nat :=
  (.leaf 0x2000000000004000)

theorem rows7_step13_1 :
    rows7Sum13_1.isResult (rows7Format.run rows7Relabel rows7Keys13 13
        (rows7Groups0 ++ rows7Groups1 ++ rows7Groups2 ++ rows7Groups3 ++ rows7Groups4 ++ rows7Groups5
        ++ rows7Groups6 ++ rows7Groups7 ++ rows7Groups8 ++ rows7Groups9 ++ rows7Groups10 ++
        rows7Groups11 ++ rows7Groups12 ++ rows7Groups13 ++ rows7Groups14 ++ rows7Groups15 ++
        rows7Groups16 ++ rows7Groups17 ++ rows7Groups18 ++ rows7Groups19 ++ rows7Groups20 ++
        rows7Groups21 ++ rows7Groups22 ++ rows7Groups23 ++ rows7Groups24 ++ rows7Groups25 ++
        rows7Groups26 ++ rows7Groups27 ++ rows7Groups28 ++ rows7Groups29 ++ rows7Groups30 ++
        rows7Groups31 ++ rows7Groups32 ++ rows7Groups33 ++ rows7Groups34 ++ rows7Groups35 ++
        rows7Groups36 ++ rows7Groups37 ++ rows7Groups38 ++ rows7Groups39 ++ rows7Groups40 ++
        rows7Groups41 ++ rows7Groups42 ++ rows7Groups43 ++ rows7Groups44 ++ rows7Groups45 ++
        rows7Groups46 ++ rows7Groups47 ++ rows7Groups48 ++ rows7Groups49 ++ rows7Groups50 ++
        rows7Groups51 ++ rows7Groups52 ++ rows7Groups53 ++ rows7Groups54)
        rows7Sum13_0) = true := by
  decide +kernel

theorem rows7_nonneg13 :
    rows7Format.nonneg rows7Sum13_1 = true := by
  decide +kernel

def rows7Sum14_0 : Table Nat :=
  (.leaf 0)

theorem rows7_start14 :
    rows7Sum14_0.isResult (rows7Format.addKeys rows7Keys14 14 rows7Start rows7Keys14.zero) = true := by
  decide +kernel

def rows7Sum14_1 : Table Nat :=
  (.leaf 0x430c000000008618000000024b7a8000000496f500000006649e0000000cc93c0000000b3ba000000016774000000021b2e00000004365c000000035eb000000006bd60000000023f20000000047e4)

theorem rows7_step14_1 :
    rows7Sum14_1.isResult (rows7Format.run rows7Relabel rows7Keys14 14
        (rows7Groups0 ++ rows7Groups1 ++ rows7Groups2 ++ rows7Groups3 ++ rows7Groups4 ++ rows7Groups5
        ++ rows7Groups6 ++ rows7Groups7 ++ rows7Groups8 ++ rows7Groups9 ++ rows7Groups10 ++
        rows7Groups11 ++ rows7Groups12 ++ rows7Groups13 ++ rows7Groups14 ++ rows7Groups15 ++
        rows7Groups16 ++ rows7Groups17 ++ rows7Groups18 ++ rows7Groups19 ++ rows7Groups20 ++
        rows7Groups21 ++ rows7Groups22 ++ rows7Groups23 ++ rows7Groups24 ++ rows7Groups25 ++
        rows7Groups26 ++ rows7Groups27 ++ rows7Groups28 ++ rows7Groups29 ++ rows7Groups30 ++
        rows7Groups31 ++ rows7Groups32 ++ rows7Groups33 ++ rows7Groups34 ++ rows7Groups35 ++
        rows7Groups36 ++ rows7Groups37 ++ rows7Groups38 ++ rows7Groups39 ++ rows7Groups40 ++
        rows7Groups41 ++ rows7Groups42 ++ rows7Groups43 ++ rows7Groups44 ++ rows7Groups45 ++
        rows7Groups46 ++ rows7Groups47 ++ rows7Groups48 ++ rows7Groups49 ++ rows7Groups50 ++
        rows7Groups51 ++ rows7Groups52 ++ rows7Groups53 ++ rows7Groups54)
        rows7Sum14_0) = true := by
  decide +kernel

theorem rows7_nonneg14 :
    rows7Format.nonneg rows7Sum14_1 = true := by
  decide +kernel

end FewRows
