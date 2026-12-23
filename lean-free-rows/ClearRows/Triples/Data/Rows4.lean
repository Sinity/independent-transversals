module

public import ClearRows.Triples.Checker

/-!
# The certificate for four rows

Written by `scripts/generate_triples.py 4` from `certificates/triples_4.json`.
-/

@[expose] public section

namespace ClearRows.Triples.Rows4

/-- The terms. -/
def terms : List Term := [
    ⟨2, [(0, 1), (1, 6)], [], [0], [60, 0, 0]⟩, ⟨2, [(0, 1)], [(1, 6)], [0], [60, 0, 0]⟩,
    ⟨2, [(1, 6)], [(0, 1)], [0], [920, 0, 0]⟩, ⟨3, [(0, 1), (1, 2)], [], [0], [432, 0, 0, 0]⟩,
    ⟨3, [], [(0, 1), (1, 2)], [0], [320, 0, 0, 0]⟩,
    ⟨2, [(0, 7), (1, 6)], [(0, 1)], [], [1440, 0, 0]⟩,
    ⟨3, [(0, 1), (1, 2)], [(0, 7)], [], [576, 0, 0, 0]⟩,
    ⟨3, [(0, 1), (0, 2), (1, 8)], [], [], [2304, 0, 0, 0]⟩, ⟨2, [], [(0, 1)], [0, 1], [100, 0, 0]⟩]

/-- Permutations of the places, with their inverses. -/
def perms : List (Nat × Nat) := [
    (0x3bcdeb19bdab494e307b98d5a92831ca418801, 0x3bcdeb19bdab494e307b98d5a92831ca418801),
    (0x3bcdeb38bdab43ca307ba6c5a928698a418820, 0x3bcdeb38bdab46ca307b8ec5a928998a418820),
    (0x3bcdeb38bdaa29ca307d1ac5a92e398a41a020, 0x3bcdeb38bdaae9ca307a1ac5a922398a41d020),
    (0x3bcdeb38bdab49ca307b9ac5a928398a418820, 0x3bcdeb38bdab49ca307b9ac5a928398a418820),
    (0x3bcdeb38bdab49ca307b9ac5a928380a418826, 0x3bcdeb38bdab49ca307b9ac5a928380a418826),
    (0x3bcdeb38bdab40ca307ba6c5a928698a4188e0, 0x3bcdeb38bdab46ca307b8ec5a928098a418a60),
    (0x3bcdeb38bdaa29ca307d1ac5a92e380a41a026, 0x3bcdeb38bdaae9ca307a1ac5a922380a41d026),
    (0x3bcdeb19bdab434e307ba4d5a92861ca418801, 0x3bcdeb19bdab4936307b9875a92834ca418801),
    (0x3bcd6f38bd8559ca30a3dac5a9c9398a440c20, 0x3bcd6f38bda8f9ca30725ac5a903398a415420),
    (0x3bcde71abdab3952307b58e5a927320a418402, 0x3bcde359bdab2a4e307b1cd5a92641ca418041),
    (0x3bcdeb19bdab404e307ba4d5a92861ca4188c1, 0x3bcdeb19bdab4936307b9875a928304a418813),
    (0x3bcde758bdaa1a4a307cdcc5a92d418a419c40, 0x3bcde758bdab374a307b50c5a927118a418680),
    (0x3bcde359bdaa0a4e307c9cd5a92c41ca419841, 0x3bcde71abdab393a307b5885a927308a418414),
    (0x3bccef58bd835a4a309bdcc5a9a9418a438c40, 0x3bcd6778bda937ca307352c5a907198a4106a0),
    (0x3bcdeb38bdab49ca307b9ac5a928098a4188e0, 0x3bcdeb38bdab49ca307b9ac5a928098a4188e0),
    (0x3bcdeb20bdab49e2307b9b25a9283b0a418826, 0x3bcdeb32bdab49b2307b9a65a928380a418838),
    (0x3bcdeb07bdab4966307b9935a928334a418801, 0x3bcdea59bdab464e307b8cd5a928c1ca418801),
    (0x3bcdeb26bdab40e2307ba725a9286b0a4188e0, 0x3bcdeb32bdab46b2307b8e65a9280e0a418a60),
    (0x3bcdeb26bdab43e2307ba725a9286b0a418820, 0x3bcdeb32bdab46b2307b8e65a9289e0a418820),
    (0x3bcdeb20bdaa29e2307d1b25a92e3b0a41a026, 0x3bcdeb32bdaae9b2307a1a65a922380a41d038),
    (0x3bcdeb26bdaa29e2307d1b25a92e3b0a41a020, 0x3bcdeb32bdaae9b2307a1a65a9223e0a41d020),
    (0x3bcd871abdab9952307cd8e5a92d320a419c02, 0x3bcde299bdab274e307b10d5a92611ca418341),
    (0x3bcd8b19bdaba94e307d18d5a92e31ca41a001, 0x3bcdd319bdaae94e307a18d5a92231ca41e801),
    (0x3bcd8b19bdaba04e307d24d5a92e61ca41a0c1, 0x3bcdd319bdaae936307a1875a922304a41e813),
    (0x3bcd8b19bdaba34e307d24d5a92e61ca41a001, 0x3bcdd319bdaae936307a1875a92234ca41e801),
    (0x3bcd9b59bdaa0a4e307e1cd5a93241ca41b041, 0x3bcde70ebdab3922307b5825a927368a418414),
    (0x3bcda338bdaa29ca307e9ac5a934398a41b820, 0x3bcdbb38bdaa89ca30789ac5a93a398a41d020),
    (0x3bc0ef1abdb35952309bd8e5a9a9320a438c02, 0x3bcd62b9bda927ce307312d5a90619ca410361),
    (0x3bc16f19bdb5594e30a3d8d5a9c931ca440c01, 0x3bcd5719bda8f94e307258d5a90331ca416c01),
    (0x3bc16f19bdb5504e30a3e4d5a9c961ca440cc1, 0x3bcd5719bda8f93630725875a903304a416c13),
    (0x3bc16f19bdb5534e30a3e4d5a9c961ca440c01, 0x3bcd5719bda8f93630725875a90334ca416c01),
    (0x3bc1e758bdb61a4a30acdcc5a9ed418a449c40, 0x3bcae758bd9f374a304b50c5a867118a4d8680),
    (0x3bc1eb38bdb629ca30ad1ac5a9ee398a44a020, 0x3bcaeb38bd9ee9ca304a1ac5a862398a4dd020),
    (0x3bcce37abda72ad2306b1ee5a8e64a0a408062, 0x3bcce37abda72ad2306b1ee5a8e64a0a408062),
    (0x3bccef1abda75952306bd8e5a8e9320a408c02, 0x3bcd6379bda92ace30731ed5a90649ca410061),
    (0x3bcc6b3bbda549d630639af5a8c83a4a400823, 0x3bcc6b3bbda549d630639af5a8c83a4a400823),
    (0x3bccef58bda75a4a306bdcc5a8e9418a408c40, 0x3bcd6778bda93aca30735ec5a907498a410460),
    (0x3bcc6b79bda54ace30639ed5a8c849ca400861, 0x3bcceb1bbda74956306b98f5a8e8324a408803),
    (0x3bcc6f59bda55a4e3063dcd5a8c941ca400c41, 0x3bcd671bbda93956307358f5a907324a410403),
    (0x3bcd633bbda929d630731af5a9063a4a410023, 0x3bcc6f3abda559d23063dae5a8c93a0a400c22),
    (0x3bcd671bbda93956307358f5a907324a410403, 0x3bcc6f59bda55a4e3063dcd5a8c941ca400c41),
    (0x3bcc677abda53ad230635ee5a8c74a0a400462, 0x3bcce35bbda72a56306b1cf5a8e6424a408043),
    (0x3bcc6f3abda559d23063dae5a8c93a0a400c22, 0x3bcd633bbda929d630731af5a9063a4a410023),
    (0x3bcde758bdab3a4a307b5cc5a927418a418440, 0x3bcde758bdab3a4a307b5cc5a927418a418440),
    (0x3bcd6379bda92ace30731ed5a90649ca410061, 0x3bccef1abda75952306bd8e5a8e9320a408c02),
    (0x3bcd6778bda93aca30735ec5a907498a410460, 0x3bccef58bda75a4a306bdcc5a8e9418a408c40),
    (0x3bcceb78bda74aca306b9ec5a8e8498a408860, 0x3bcceb78bda74aca306b9ec5a8e8498a408860),
    (0x3bcde359bdab2a4e307b1cd5a92641ca418041, 0x3bcde71abdab3952307b58e5a927320a418402),
    (0x3bcde33abdab29d2307b1ae5a9263a0a418022, 0x3bcde33abdab29d2307b1ae5a9263a0a418022),
    (0x3bcd6f19bda9594e3073d8d5a90931ca410c01, 0x3bcd6f19bda9594e3073d8d5a90931ca410c01),
    (0x3bcd6f38bda959ca3073dac5a909398a410c20, 0x3bcd6f38bda959ca3073dac5a909398a410c20)]

/-- The numbers of the permutations for all products. -/
def word : List Nat := [
    0, 1, 2, 3, 0, 1, 1, 2, 2, 4, 0, 5, 1, 6, 2, 0, 7, 2, 8, 3, 9, 3, 0, 5, 10, 1, 7, 11, 12, 2, 2,
    13, 13, 8, 8, 14, 3, 0, 0, 3, 3, 3, 5, 1, 11, 2, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 3, 33, 34, 35, 36, 37, 38, 9, 39, 40, 36, 41, 42, 43, 44, 43, 33,
    45, 46, 47, 48, 45, 3, 3, 49, 34, 50, 36, 0, 9, 50, 3, 43, 3, 3]

/-- The bound for all conflict graphs. -/
def bound : Tree :=
  let O := Tree.zero
  let L := Tree.leaf
  let N := Tree.node
  N (N (N (N (N (N (L (480)) (L (-480))) (N (L (-480)) (L (264)))) (N (N (L (-480)) (L (264))) (L
  (264)))) (N (N (N (L (-480)) (L (264))) (L (264))) (N (N (L (480)) (L (-192))) (L (-192))))) (N
  (N (N (N (L (-480)) (L (264))) (N (L (480)) (L (-192)))) (N (L (264)) (L (-192)))) (N (N (L
  (264)) (L (-192))) (L (-192))))) (N (N (N (N (N (L (-480)) (L (480))) (N (L (264)) (L (-192))))
  (N (N (L (264)) (L (-192))) O)) (N (N (N (L (264)) (L (-192))) O) (L (-192)))) (N (N (N (N (L
  (264)) (L (-192))) (L (-192))) O) O))

set_option maxRecDepth 100000 in
theorem check :
    smallCertifies 4 20 60 terms bound perms word = true := by
  decide +kernel

end ClearRows.Triples.Rows4
