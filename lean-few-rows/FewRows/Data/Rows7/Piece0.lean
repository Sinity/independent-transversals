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
public import FewRows.Data.Rows7.Tables

@[expose] public section

namespace FewRows

def rows7Sum0_0 : Table Nat :=
  (.leaf 0)

theorem rows7_start0 :
    rows7Sum0_0.isResult (rows7Format.addKeys rows7Keys0 0 rows7Start rows7Keys0.zero) = true := by
  decide +kernel

def rows7Sum0_1 : Table Nat :=
  (.leaf 0x17bd040000002f7a080000024342d5000004ee9f8000000628089000000c58c8d0000005ef410000000bde82000000fa8e85c00001f91bb3000004d7be80000009d4d69e00000e79618000001e59fb5000003eeeaf5000007df5f3c00001d0560bc00003a105ad000003d019a9000007a08560000010336a7c0000215ac4f800002a1a058000005671db8000015da7fa800002beec7200000fc9c21000001f974d000000111a22a00000223fec00000021654870000042cbc540000038ca9600000072d3a90000032bb6f7000006577ecc000011887420000023114bb800000e32a58000001c654b000000b6edc80000016ddb90000000843648000001086c90000004d32080000009a6410000007e4e10800000fca00c4000005b360e000000b66c1c000000843648000001086c900000166d829000002cdb44c0000052a5d2c00000a54ba5800002234454000004469fde8000064390ec00000c8730ea00001267bb10000024cfb1d000001c03e54000003808b6a000014a87b4000002950f68000002c8aae40000059155c8)

theorem rows7_step0_1 :
    rows7Sum0_1.isResult (rows7Format.run rows7Relabel rows7Keys0 0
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
        rows7Sum0_0) = true := by
  decide +kernel

theorem rows7_nonneg0 :
    rows7Format.nonneg rows7Sum0_1 = true := by
  decide +kernel

def rows7Sum1_0 : Table Nat :=
  (.leaf 0)

theorem rows7_start1 :
    rows7Sum1_0.isResult (rows7Format.addKeys rows7Keys1 1 rows7Start rows7Keys1.zero) = true := by
  decide +kernel

end FewRows
