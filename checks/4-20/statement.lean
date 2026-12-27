import SqPack.T13.Opus.W19.Red
import SqPack.T13.Opus.W19.P0
import SqPack.T13.Opus.W19.P1
import SqPack.T13.Opus.W19.P2
import SqPack.T13.Opus.W19.P3
import SqPack.T13.Opus.W19.P4
import SqPack.T13.Opus.W19.P5
import SqPack.T13.Opus.W19.P6
import SqPack.T13.Opus.W19.P7
import SqPack.T13.Opus.W19.P8
import SqPack.T13.Opus.W19.P9
import SqPack.T13.Opus.W19.P10
import SqPack.T13.Opus.W19.P11
import SqPack.T13.Opus.W19.P12
import SqPack.T13.Opus.W19.P13
import SqPack.T13.Opus.W19.P14
import SqPack.T13.Opus.W19.P15
import SqPack.T13.Opus.W19.P16
import SqPack.T13.Opus.W19.P17
import SqPack.T13.Opus.W19.P18
import SqPack.T13.Opus.W19.P19
import SqPack.T13.Opus.W19.P20
import SqPack.T13.Opus.W19.P21
import SqPack.T13.Opus.W19.P22
import SqPack.T13.Opus.W19.P23
import SqPack.T13.Opus.W19.P24
import SqPack.T13.Opus.W19.P25
import SqPack.T13.Opus.W19.P26
import SqPack.T13.Opus.W19.P27
import SqPack.T13.Opus.W19.P28
import SqPack.T13.Opus.W19.P29
import SqPack.T13.Opus.W19.P30
import SqPack.T13.Opus.W19.P31
import SqPack.T13.Opus.W19.P32
import SqPack.T13.Opus.W19.P33
import SqPack.T13.Opus.W19.P34
import SqPack.T13.Opus.W19.P35

/-! `R(4, t) ≥ 21 t - 119` for every `t ≥ 19`, by the kernel alone. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W19

open R4Walk

def Bs : List ℕ := [288230376151711744, 5986310706507378352962293074805895248510699696029696, 22997643485984705114708709468668622803042304, 10633824045507489497494794075786706944, 664613997892457936451903530140172289, 1427247692705959881058285969453998736010117120, 45671926166590716194020195758758427755158708224, 25209551647243871719994808596622586070528258559925624504320, 162259276829213507506766087208960, 187072254179845970591317941659120771812751096938496, 83076750974497281342008953655001088, 2993155353253859317664607006634679347587862751084544, 21778071493081266463481811213506698018816, 178405961609014172566425056695308879512207370, 6277101829288160962346303256433450759207574414171123482624, 1748348641193638727498098223934289938810375761564005736399241216, 766247770438693840050669739371433340591747712891748352, 25711009091267729625146330325980728411520329372829469863053312, 451951324947841016389973413379135735345989775750168133500928, 191561942608237489691908995035124290846864217351389248, 3138551241837759538629044367895579651128610938976775176192, 4017345110653321695404228842525721245636372688593199856353296, 81129720640451881496818256707584, 205688069665150755269371147819668813124050909023812249532268544, 880615401020108636792168803634692535638072166856802621708441252, 1606938044258990275541962424648161548751171219735657417080832, 102002903200033562412416648718854813886973852590137793314816, 12855504401962407856394723567619942279577465206107694929281024, 411376139330301510538742295639340161546884425173040985637126144, 24519928653854221733733552434404948136938190746059014144, 392318858462024360008512607824821849453749424735987433472, 1267650600818525777004385533952, 196160925808510400714456660682333577091125717537753399296, 43556142965880123323312526212027224424704, 200873385514537337201159489053246492694882939773333618556928, 348449144051559540244922324802082829238272]

theorem cover : ∀ i < 211, ∃ B ∈ Bs, B.testBit i = true := by decide +kernel

theorem parts : ∀ B ∈ Bs, choose (part fam.left fam.right 85070591730234615865843651857942052864 211 B) items (2 ^ fam.size - 1) every fam.top = true := by
  intro B hB
  simp only [Bs, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31
  · exact p32
  · exact p33
  · exact p34
  · exact p35

/-- `r` free blocks. -/
theorem family (r : ℕ) : 21 * (12 + r) + 27 + 1 ≤ classicalRamseyNumber 4 (19 + r) := by
  have b := bound fine_ok calm_ok table (by decide) cover parts r
  have e : fam.top + r + 1 = 19 + r := by show 18 + r + 1 = 19 + r; omega
  rw [e] at b
  exact b

theorem ramsey_4_ge (t : ℕ) (h : 19 ≤ t) : 21 * t - 119 ≤ classicalRamseyNumber 4 t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have := family r
  omega

theorem ramsey_4_19_ge_280 : 280 ≤ classicalRamseyNumber 4 19 := family 0
theorem ramsey_4_20_ge_301 : 301 ≤ classicalRamseyNumber 4 20 := family 1
theorem ramsey_4_21_ge_322 : 322 ≤ classicalRamseyNumber 4 21 := family 2
theorem ramsey_4_22_ge_343 : 343 ≤ classicalRamseyNumber 4 22 := family 3

#print axioms ramsey_4_ge

end SqPack.T13.Opus.W19
