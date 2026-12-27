import SqPack.T13.Opus.K614.B0
import SqPack.T13.Opus.K614.B1
import SqPack.T13.Opus.K614.B2
import SqPack.T13.Opus.K614.B3
import SqPack.T13.Opus.K614.B4
import SqPack.T13.Opus.K614.B5
import SqPack.T13.Opus.K614.B6
import SqPack.T13.Opus.K614.B7
import SqPack.T13.Opus.K614.B8
import SqPack.T13.Opus.K614.B9
import SqPack.T13.Opus.K614.B10
import SqPack.T13.Opus.K614.B11
import SqPack.T13.Opus.K614.B12
import SqPack.T13.Opus.K614.B13
import SqPack.T13.Opus.K614.B14
import SqPack.T13.Opus.K614.B15

/-! `R(6,14) ≥ 360` from a circulant graph on 359 vertices, with no trust in compiled code: every finite
check is done by the kernel (`TagKernel`).  The labels are those of `K614Data`. -/

namespace SqPack.T13.Opus.K614

theorem even' : ∀ d : Fin 359, CircSearch.conn 359 red (-d) = CircSearch.conn 359 red d := by decide +kernel
theorem red_start : CircSearch.Start 359 red true red := by decide +kernel
theorem blue_start : CircSearch.Start 359 red false blue := by decide +kernel
theorem red_search : ∀ g < 359, TagKernel.gap 359 red 3 g = true := by decide +kernel
theorem blue_wide : ∀ g < 333, TagKernel.gap 359 blue 11 (g + 26) = true := by decide +kernel

theorem blue_search : ∀ g < 359, TagKernel.gap 359 blue 11 g = true := fun
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => TagKernel.gap_parts 359 blue 10 5 36 (by decide) fun
    | 0, _ => g5_0
    | 1, _ => g5_1
    | 2, _ => g5_2
    | 3, _ => g5_3
    | 4, _ => g5_4
    | 5, _ => g5_5
    | 6, _ => g5_6
    | 7, _ => g5_7
    | 8, _ => g5_8
    | 9, _ => g5_9
    | 10, _ => g5_10
    | 11, _ => g5_11
    | 12, _ => g5_12
    | 13, _ => g5_13
    | 14, _ => g5_14
    | 15, _ => g5_15
    | 16, _ => g5_16
    | 17, _ => g5_17
    | 18, _ => g5_18
    | 19, _ => g5_19
    | 20, _ => g5_20
    | 21, _ => g5_21
    | 22, _ => g5_22
    | 23, _ => g5_23
    | 24, _ => g5_24
    | 25, _ => g5_25
    | 26, _ => g5_26
    | 27, _ => g5_27
    | 28, _ => g5_28
    | 29, _ => g5_29
    | 30, _ => g5_30
    | 31, _ => g5_31
    | 32, _ => g5_32
    | 33, _ => g5_33
    | 34, _ => g5_34
    | 35, _ => g5_35
    | i + 36, h => absurd h (by omega)
  | 6, _ => TagKernel.gap_parts 359 blue 10 6 35 (by decide) fun
    | 0, _ => g6_0
    | 1, _ => g6_1
    | 2, _ => g6_2
    | 3, _ => g6_3
    | 4, _ => g6_4
    | 5, _ => g6_5
    | 6, _ => g6_6
    | 7, _ => g6_7
    | 8, _ => g6_8
    | 9, _ => g6_9
    | 10, _ => g6_10
    | 11, _ => g6_11
    | 12, _ => g6_12
    | 13, _ => g6_13
    | 14, _ => g6_14
    | 15, _ => g6_15
    | 16, _ => g6_16
    | 17, _ => g6_17
    | 18, _ => g6_18
    | 19, _ => g6_19
    | 20, _ => g6_20
    | 21, _ => g6_21
    | 22, _ => g6_22
    | 23, _ => g6_23
    | 24, _ => g6_24
    | 25, _ => g6_25
    | 26, _ => g6_26
    | 27, _ => g6_27
    | 28, _ => g6_28
    | 29, _ => g6_29
    | 30, _ => g6_30
    | 31, _ => g6_31
    | 32, _ => g6_32
    | 33, _ => g6_33
    | 34, _ => g6_34
    | i + 35, h => absurd h (by omega)
  | 7, _ => by decide +kernel
  | 8, _ => TagKernel.gap_parts 359 blue 10 8 26 (by decide) fun
    | 0, _ => g8_0
    | 1, _ => g8_1
    | 2, _ => g8_2
    | 3, _ => g8_3
    | 4, _ => g8_4
    | 5, _ => g8_5
    | 6, _ => g8_6
    | 7, _ => g8_7
    | 8, _ => g8_8
    | 9, _ => g8_9
    | 10, _ => g8_10
    | 11, _ => g8_11
    | 12, _ => g8_12
    | 13, _ => g8_13
    | 14, _ => g8_14
    | 15, _ => g8_15
    | 16, _ => g8_16
    | 17, _ => g8_17
    | 18, _ => g8_18
    | 19, _ => g8_19
    | 20, _ => g8_20
    | 21, _ => g8_21
    | 22, _ => g8_22
    | 23, _ => g8_23
    | 24, _ => g8_24
    | 25, _ => g8_25
    | i + 26, h => absurd h (by omega)
  | 9, _ => TagKernel.gap_parts 359 blue 10 9 20 (by decide) fun
    | 0, _ => g9_0
    | 1, _ => g9_1
    | 2, _ => g9_2
    | 3, _ => g9_3
    | 4, _ => g9_4
    | 5, _ => g9_5
    | 6, _ => g9_6
    | 7, _ => g9_7
    | 8, _ => g9_8
    | 9, _ => g9_9
    | 10, _ => g9_10
    | 11, _ => g9_11
    | 12, _ => g9_12
    | 13, _ => g9_13
    | 14, _ => g9_14
    | 15, _ => g9_15
    | 16, _ => g9_16
    | 17, _ => g9_17
    | 18, _ => g9_18
    | 19, _ => g9_19
    | i + 20, h => absurd h (by omega)
  | 10, _ => TagKernel.gap_parts 359 blue 10 10 10 (by decide) fun
    | 0, _ => g10_0
    | 1, _ => g10_1
    | 2, _ => g10_2
    | 3, _ => g10_3
    | 4, _ => g10_4
    | 5, _ => g10_5
    | 6, _ => g10_6
    | 7, _ => g10_7
    | 8, _ => g10_8
    | 9, _ => g10_9
    | i + 10, h => absurd h (by omega)
  | 11, _ => by decide +kernel
  | 12, _ => TagKernel.gap_parts 359 blue 10 12 9 (by decide) fun
    | 0, _ => g12_0
    | 1, _ => g12_1
    | 2, _ => g12_2
    | 3, _ => g12_3
    | 4, _ => g12_4
    | 5, _ => g12_5
    | 6, _ => g12_6
    | 7, _ => g12_7
    | 8, _ => g12_8
    | i + 9, h => absurd h (by omega)
  | 13, _ => TagKernel.gap_parts 359 blue 10 13 6 (by decide) fun
    | 0, _ => g13_0
    | 1, _ => g13_1
    | 2, _ => g13_2
    | 3, _ => g13_3
    | 4, _ => g13_4
    | 5, _ => g13_5
    | i + 6, h => absurd h (by omega)
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => TagKernel.gap_parts 359 blue 10 18 11 (by decide) fun
    | 0, _ => g18_0
    | 1, _ => g18_1
    | 2, _ => g18_2
    | 3, _ => g18_3
    | 4, _ => g18_4
    | 5, _ => g18_5
    | 6, _ => g18_6
    | 7, _ => g18_7
    | 8, _ => g18_8
    | 9, _ => g18_9
    | 10, _ => g18_10
    | i + 11, h => absurd h (by omega)
  | 19, _ => by decide +kernel
  | 20, _ => TagKernel.gap_parts 359 blue 10 20 2 (by decide) fun
    | 0, _ => g20_0
    | 1, _ => g20_1
    | i + 2, h => absurd h (by omega)
  | 21, _ => by decide +kernel
  | 22, _ => TagKernel.gap_parts 359 blue 10 22 2 (by decide) fun
    | 0, _ => g22_0
    | 1, _ => g22_1
    | i + 2, h => absurd h (by omega)
  | 23, _ => TagKernel.gap_parts 359 blue 10 23 2 (by decide) fun
    | 0, _ => g23_0
    | 1, _ => g23_1
    | i + 2, h => absurd h (by omega)
  | 24, _ => TagKernel.gap_parts 359 blue 10 24 2 (by decide) fun
    | 0, _ => g24_0
    | 1, _ => g24_1
    | i + 2, h => absurd h (by omega)
  | 25, _ => TagKernel.gap_parts 359 blue 10 25 1 (by decide) fun
    | 0, _ => g25_0
    | i + 1, h => absurd h (by omega)
  | g + 26, h => blue_wide g (by omega)

theorem ramsey_6_14_ge_360 : 360 ≤ classicalRamseyNumber 6 14 :=
  TagKernel.bound 359 red even' red_start blue_start red_search blue_search

#print axioms ramsey_6_14_ge_360

end SqPack.T13.Opus.K614
