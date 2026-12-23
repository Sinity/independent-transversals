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
public import FewRows.Data.Rows7.Piece0
public import FewRows.Data.Rows7.Tables

@[expose] public section

namespace FewRows

def rows7Sum1_1 : Table Nat :=
  (.leaf 0x1ef2cc0000003de598000002c482e8000005fa554000000a9471c00000157d31c0000026a1b00000004d436000000154e6a2000002bee510000007b5b798000012062e7000002e804ec0000067a08f000001378b96800002852c3e00000350497a000006e8181c0000112b82000000225de16000004cd0778000009b5787c000006cadd8800000d972c00000055172a800000bf9c4bc000016bfcac80000327447000000cb1f5c400001b6a086c0000123d5c600000269771b00000553f93600000aaccc3c0000175cc0c000002f3454a000003bbca8e000007784c7800001512571800002b1ded800000678c59e00000e29a654000042dcd3100000889da18000004eaa46c000009d6df3400002a618200000055ed1db000004eaa46c000009ef92cc00000384f94800000709f29000003a1d850000007b36ebc000029d38b1800005a099ec000009d548d8000014714824000014d4bee000002a722c300000ac85406000015ecc9c000000c377218000018b47a00000045a3890000008b82a84000010eb8e78000021deb150000015cd246000002b9a48c00001e9ae59000003da215e000005eb784000000ca53c8800002627c3a800004d60ec8000005fededc00000c52b110000021e9a4d0000044d865b00000154c1f8000002a983f000000a94aa48000015295490000007383a6000000e7074c0000049409d8000009298a30000045e0e0000000911f2680000113ff778000023d9e98000003b3073e00000766dcf400002e366d0000005cb54e20000031750ac0000062ec96c000001ee4fd0000003dc9fa000006aab1ce00000d63df3c000028e2b0280000533eb82000007650e4100000ed062080000234580ec000048733ca00000f36712c00001e6ddef40000460c347000008c8116300000b842e4000001708b57200001145b0b0000022bc5f70000020a1f8c0000041463cc00000e1042d000001c258910000037d5bd0000006fadad8000010275238000020529280000037542f8000006ea95b8000002040c00000004081800000061b9f9e00000c3a5fc0000017b7501400002f98e2f000001fefda30000040124640000219c67180000433add000000a7d599400001502be8e0000074b079000000e960f2000002b515e40000056a2bc80000137b3de0000026f7aa30000092a00c300001286fde400000edea8ec00001e098e10000086f95f2000010e0a044000047eadbb000008fd609200000526795400000a4d023e00001780065000002f93ac600000526795400000a5015dc000014346308000028690cf000003b757ef0000076eca1400001d8c0bd000003b18584000007e9244b00000fd25a4800001dc2a9c000003b85925000003edc79c000007db9e66000007383a6000000e7074c000001ce0e980000039c1d30)

theorem rows7_step1_1 :
    rows7Sum1_1.isResult (rows7Format.run rows7Relabel rows7Keys1 1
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
        rows7Sum1_0) = true := by
  decide +kernel

theorem rows7_nonneg1 :
    rows7Format.nonneg rows7Sum1_1 = true := by
  decide +kernel

def rows7Sum2_0 : Table Nat :=
  (.node (.leaf 0) (.leaf 0))

theorem rows7_start2 :
    rows7Sum2_0.isResult (rows7Format.addKeys rows7Keys2 2 rows7Start rows7Keys2.zero) = true := by
  decide +kernel

end FewRows
