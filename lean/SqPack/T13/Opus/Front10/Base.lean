import SqPack.T13.Opus.ColourLift
import Std.Data.HashSet

/-! (base file of the front-point proof) R(10, t) >= 273 t - 2687 for every t >= 11.

Base: points 0, 1, 2, ..; `u < v` are joined when `S (v - u)`.  From distance 18 on the rule has period 13, so a distance
counts only through `fold`.  Each point carries the 21-vertex block of `R4.lean` (`BlockLift.lean`).
No clique of 10: `Free k P` = no `k` vertices with all places in the mask `P` (31 folded distances, 21 labels) are pairwise joined.
`run` walks through all reachable masks level by level; each mask of a level must lead into the next list (the lists are found by
a program that is not trusted, the lookup is compared).  Unjoined base points: `T` lists all 253 states with a potential, so
`k` further points need at least `13 k - 50` places. -/

namespace SqPack.T13.Opus.Front10

open R4 (Point unit step)
open BlockLift (edge joined far)

def S (d : ℕ) : Bool := decide (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 10 ∨ (18 ≤ d ∧ (d % 13 = 5 ∨ d % 13 = 7 ∨ d % 13 = 10)))
def rule (_ d : ℕ) : Bool := S d
def fold (e : ℕ) : ℕ := if e < 31 then e else 18 + (e - 18) % 13

theorem fold_lt (e : ℕ) : fold e < 31 := by unfold fold; split <;> omega
theorem fold_le (e : ℕ) : fold e ≤ e := by unfold fold; split <;> omega
theorem fold_zero (e : ℕ) : fold e = 0 ↔ e = 0 := by unfold fold; split <;> omega
theorem fold_add (g e : ℕ) : fold (fold g + fold e) = fold (g + e) := by unfold fold; split_ifs <;> omega
theorem S_fold (d : ℕ) : S (fold d) = S d := by
  unfold S fold
  split
  · rfl
  · exact decide_eq_decide.mpr (by omega)

/-- The later neighbours of `(0, x)`: `f` blocks further, label `y`. -/
def rowf (x : Fin 21) (f : ℕ) (y : Fin 21) : Bool :=
  if f = 0 then decide (x < y) && unit (y - x) else S f || step (y - x)
def rows : Array ℕ := #[92139957971328955380337815538531267599865748417159515454503294180179151618729965491125363073837894110372191855011507844517332724817593484298812844187763185945919889231362595710686178750177684790, 184279915942657910760675631077062535199731444460094278559139190408749380898240048964705928687682531955503869831047464742840665158731424400852434900213740382272074859089257530557443465826643892844, 368559831885315821521351262154125070399462836545963804768410982865889839457260215911867059915371807645767225783119378539487330026559086233959679012265694774924384798805047400250958039979576308952, 737119663770631643042702524308250140798925620717702857186954567780170756575300549806189322370750359026293937687263206132780659762214409900174167236369603560229004678236627139637987188285443238320, 1474239327541263286085405048616500281597851189061180962024041737608732590811381217594833847281507461787347361495550861319367319233525057232603143684577421130838244437099786618412045484897174999904, 2948478655082526572170810097233000563195702325748137171698216077265856259283542553172122897103021667309454209112126171692540638176146351897461096580993056272056723954826105575960162078120638523072, 5896957310165053144341620194466001126391404599122049591046564756580103596227865224326700996746050078353667904345276792438887276061388941227177002373824326554493682990278743491056395264567567666560, 2450036235439850480906120940457805619401477215399048444266943236502491650012359161089292555914123529960676358683832238705484084853400985433932554364857558451447280887467664364343064183414092897024, 4900072470879700961812241880915611238802954378423872136184019075053374377685498440161040314368253803656112203488688926464774169415898208300119917941553330913274796855561861067822199475154474317312, 456266556869146115847364313357025844224576774002693534541851873449033212927625592757971191158530980565564956970656506757257871562419519579818385500315567169009508618033899517874672604587906198528, 912533113738292231694728626714051688449153495631162316733836348946457503516031303498397584857068704865889400062337462568321742833935276591891580212469348348399252316694331374885416317502100920320, 1825066227476584463389457253428103376898306938888099881117805299941306084692842724979250372254144153466538286245699374190449485376966790616037969636776910707178739714015195088906903743330490363904, 3650132454953168926778914506856206753796613825401975009885743201931003247046465567940955947048295050667836058612423197434704970463029818664330748485392035424737714508656922516949878594987271348224, 7300264909906337853557829013712413507593227598429725267421619005910397571753711253864367096636596845070431603345870843923215940635155874760916306182622284859855664097940377373035828298300831219712, 5256651434922419899338538578950630381805123214014399797017051735163079601064051220164624755695217063394203756685020341674141414000934852501411161982453475062171243102790932128301930250880620003328, 1169424484954583990899957709427064130228914445183748856207917193668443659684731152765140073812457500041748063363319337175992360732492807982400873582115855466802401112492041638834134156040197570560, 2338848969909167981799915418854128260457828837993272960065966989385278397030242423512735350164921743818255612847663123405790721174081853397056556376069924943985037305610615616804339420406683664384, 4677697939818335963599830837708256520915657623612321167782066580818947871721264965007925902869850231371270711816350695865387442057259944226367921963978063898350309691847763572744749949139655852032, 11517494746416119422542226942316408449983264379591597737946884980180200999158642451742368161723835995881973625980045558484416845142991432314393545165033139160534290605704527719773552558269267968, 23034989492832238845084453884632816899966476384958443126026372008751479659097402885939938863454415726523433372984540170774833399382220296883596302168280288701303661837941394575618213442827059200, 46069978985664477690168907769265633799932900395692133902185346065894036978974923754335080266915575187806352866993529395355666507860678026022001816174774587782842404302415128287307535211942641664]
theorem rows_ok : ∀ x y : Fin 21, ∀ f : Fin 31, rowf x f.val y = true → (rows[x.val]!).testBit (21 * f.val + y.val) = true := by
  decide +kernel

def ext (P : ℕ) : ℕ := P ||| ((P >>> 378) <<< 651) ||| ((P >>> 378) <<< 924) ||| ((P >>> 378) <<< 1197)
def next (P i : ℕ) : ℕ := (ext P >>> (21 * (i / 21))) &&& rows[i % 21]!

theorem ext_bit (P m y : ℕ) (hm : m < 61) (hy : y < 21) (h : P.testBit (21 * fold m + y) = true) :
    (ext P).testBit (21 * m + y) = true := by
  unfold ext
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  unfold fold at h
  split at h
  · rw [h]; rfl
  · by_cases l : m < 44
    · have e : 378 + (21 * m + y - 651) = 21 * (18 + (m - 18) % 13) + y := by omega
      have g : 21 * m + y ≥ 651 := by omega
      rw [e, h]; simp [g]
    · by_cases l2 : m < 57
      · have e : 378 + (21 * m + y - 924) = 21 * (18 + (m - 18) % 13) + y := by omega
        have g : 21 * m + y ≥ 924 := by omega
        rw [e, h]; simp [g]
      · have e : 378 + (21 * m + y - 1197) = 21 * (18 + (m - 18) % 13) + y := by omega
        have g : 21 * m + y ≥ 1197 := by omega
        rw [e, h]; simp [g]

def Free (k P : ℕ) : Prop := ∀ (c : ℕ) (s : Finset Point),
  (∀ r ∈ s, c ≤ r.1 ∧ P.testBit (21 * fold (r.1 - c) + r.2.val) = true) →
  (∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge 1 rule p r = true) → s.card < k

theorem free_zero (k : ℕ) : Free (k + 1) 0 := by
  intro c s cov _
  rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  · have := (cov r hr).2
    rw [Nat.zero_testBit] at this
    exact Bool.noConfusion this

theorem row_of_edge (v r : Point) (least : 21 * v.1 + v.2.val ≤ 21 * r.1 + r.2.val) (ne : v ≠ r)
    (e : edge 1 rule v r = true) : rowf v.2 (fold (r.1 - v.1)) r.2 = true := by
  have lv := v.2.isLt
  have lr := r.2.isLt
  unfold rowf
  unfold edge at e
  by_cases same : v.1 = r.1
  · rw [if_pos same] at e
    have z : fold (r.1 - v.1) = 0 := (fold_zero _).mpr (by omega)
    have d : v.2.val ≠ r.2.val := fun h => ne (Prod.ext same (Fin.ext h))
    have l : v.2 < r.2 := by show v.2.val < r.2.val; omega
    rw [if_pos z, e]; simp [l]
  · have l : v.1 < r.1 := by omega
    rw [if_neg same, if_pos l] at e
    have z : ¬ fold (r.1 - v.1) = 0 := fun h => by have := (fold_zero _).mp h; omega
    rw [if_neg z, S_fold]
    exact e

theorem free_step (k P : ℕ) (h : ∀ i, P.testBit i = true → Free k (next P i)) : Free (k + 1) P := by
  classical
  intro c s cov adj
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨v, hv, least⟩ := Finset.exists_min_image s (fun p => 21 * p.1 + p.2.val) ne
  have lv := v.2.isLt
  have few := h _ (cov v hv).2 v.1 (s.erase v)
    (by
      intro r hr
      obtain ⟨nr, kr⟩ := Finset.mem_erase.mp hr
      have le : 21 * v.1 + v.2.val ≤ 21 * r.1 + r.2.val := least r kr
      have lr := r.2.isLt
      have up : v.1 ≤ r.1 := by omega
      have cv := (cov v hv).1
      refine ⟨up, ?_⟩
      have f1 := fold_lt (v.1 - c)
      have f2 := fold_lt (r.1 - v.1)
      have i1 : (21 * fold (v.1 - c) + v.2.val) / 21 = fold (v.1 - c) := by omega
      have i2 : (21 * fold (v.1 - c) + v.2.val) % 21 = v.2.val := by omega
      unfold next
      rw [i1, i2, Nat.testBit_and, Nat.testBit_shiftRight]
      have whole : v.1 - c + (r.1 - v.1) = r.1 - c := by omega
      have a1 := ext_bit P (fold (v.1 - c) + fold (r.1 - v.1)) r.2.val (by omega) lr
        (by rw [fold_add, whole]; exact (cov r kr).2)
      have place : 21 * fold (v.1 - c) + (21 * fold (r.1 - v.1) + r.2.val) =
          21 * (fold (v.1 - c) + fold (r.1 - v.1)) + r.2.val := by omega
      have a2 := rows_ok v.2 r.2 ⟨fold (r.1 - v.1), f2⟩ (row_of_edge v r le (Ne.symm nr) (adj v hv r kr (Ne.symm nr)))
      rw [place, a1]
      exact a2)
    (fun p hp r hr => adj p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr))
  rw [Finset.card_erase_of_mem hv] at few
  have := Finset.card_pos.mpr ne
  omega

def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, X => X == 0
  | n + 1, X => if X = 0 then true else f X.log2 && scan f n (X ^^^ (1 <<< X.log2))

theorem scan_sound (f : ℕ → Bool) (n : ℕ) : ∀ X, scan f n X = true → ∀ i, X.testBit i = true → f i = true := by
  induction n with
  | zero =>
    intro X ok i hi
    rw [scan] at ok
    rw [eq_of_beq ok, Nat.zero_testBit] at hi
    exact Bool.noConfusion hi
  | succ n ih =>
    intro X ok i hi
    rw [scan] at ok
    split at ok
    · rename_i z
      rw [z, Nat.zero_testBit] at hi
      exact Bool.noConfusion hi
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      by_cases e : i = X.log2
      · rw [e]; exact a
      · exact ih _ b i (by rw [ColourLift.flip_ne X e]; exact hi)

/-- Place of `q` in a sorted list (not trusted: the result is compared). -/
def place (B : Array ℕ) (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi => if hi ≤ lo + 1 then lo else
      if B[(lo + hi) / 2]! ≤ q then place B q k ((lo + hi) / 2) hi else place B q k lo ((lo + hi) / 2)

def into (B : Array ℕ) (P i : ℕ) : Bool :=
  let q := next P i
  q == 0 || B[place B q 40 0 B.size]! == q

def levelOk (A B : Array ℕ) : Bool := A.toList.all fun P => scan (into B P) 651 P

structure Key where
  v : ℕ
  deriving BEq
instance : Hashable Key := ⟨fun k => UInt64.ofNat (k.v % 18446744073709551557)⟩

def collect (P : ℕ) : ℕ → ℕ → Std.HashSet Key → Std.HashSet Key
  | 0, _, H => H
  | n + 1, X, H => if X = 0 then H else
      collect P n (X ^^^ (1 <<< X.log2)) (if next P X.log2 = 0 then H else H.insert ⟨next P X.log2⟩)
def gen (A : Array ℕ) : Array ℕ := ((A.foldl (fun H P => collect P 651 P H) {}).toArray.map Key.v).qsort (· < ·)

def run : ℕ → Array ℕ → Bool
  | 0, A => A.toList.all (· == 0)
  | k + 1, A => let B := gen A; levelOk A B && run k B

theorem run_sound (k : ℕ) : ∀ A, run k A = true → ∀ P ∈ A.toList, Free (k + 1) P := by
  induction k with
  | zero =>
    intro A ok P hP
    rw [run] at ok
    rw [eq_of_beq (List.all_eq_true.mp ok P hP)]
    exact free_zero 0
  | succ k ih =>
    intro A ok P hP
    rw [run] at ok
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
    apply free_step
    intro i hi
    have go := scan_sound _ _ P (List.all_eq_true.mp a P hP) i hi
    unfold into at go
    rcases Bool.or_eq_true_iff.mp go with z | z
    · rw [eq_of_beq z]; exact free_zero k
    · have z := eq_of_beq z
      rw [← z]
      by_cases l : place (gen A) (next P i) 40 0 (gen A).size < (gen A).size
      · rw [getElem!_pos (gen A) _ l]
        exact ih _ b _ (Array.mem_toList_iff.mpr (Array.getElem_mem l))
      · rw [getElem!_neg (gen A) _ l]
        exact free_zero k

def N (e : ℕ) : Bool := decide (e = 2 ∨ e = 3 ∨ e = 9 ∨ e = 10 ∨ e = 12 ∨ e = 13 ∨ (19 ≤ e ∧ (e % 13 = 6 ∨ e % 13 = 7 ∨ e % 13 = 0)))
def cell (f : ℕ) (x q : Fin 21) : Bool := f != 0 && (N f || R4.step (x - q))
def bits (p : ℕ → Fin 21 → Bool) : ℕ := (List.range 31).foldl (fun A f => (List.finRange 21).foldl
  (fun B x => if p f x then B ||| (1 <<< (21 * f + x.val)) else B) A) 0
def holdsM (m : ℕ) (p : ℕ → Fin 21 → Bool) : Bool :=
  (List.range 31).all fun f => (List.finRange 21).all fun x => !(p f x) || m.testBit (21 * f + x.val)
def p0 : ℕ → Fin 21 → Bool := fun f x => cell f x 0
def p1 (y : Fin 21) : ℕ → Fin 21 → Bool := fun f x => cell f x 0 && cell f x y
def p2 (y z : Fin 21) : ℕ → Fin 21 → Bool := fun f x => cell f x 0 && cell f x y && cell f x z
def A1 : Array ℕ := (((List.finRange 21).filter fun y => R4.unit y).map fun y => bits (p1 y)).toArray
def A2 : Array ℕ := (((List.finRange 21).flatMap fun y => (List.finRange 21).map fun z => (y, z)).filter
  (fun c => R4.unit c.1 && R4.unit c.2 && R4.unit (c.2 - c.1)) |>.map fun c => bits (p2 c.1 c.2)).toArray

end SqPack.T13.Opus.Front10
