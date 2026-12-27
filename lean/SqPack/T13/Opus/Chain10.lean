import SqPack.T13.Opus.ColourLift
import Std.Data.HashSet

/-! R(10, t) >= 273 t - 2687 for every t >= 11.

Base: points 0, 1, 2, ..; `u < v` are joined when `S (v - u)`.  From distance 5 on the rule has period 13, so a distance
counts only through `fold`.  Each point carries the 21-vertex block of `R4.lean` (`BlockLift.lean`).
No clique of 10: `Free k P` = no `k` vertices with all places in the mask `P` (18 folded distances, 21 labels) are pairwise joined.
`run` walks through all reachable masks level by level; each mask of a level must lead into the next list (the lists are found by
a program that is not trusted, the lookup is compared).  Unjoined base points: `T` lists all 118 states with a potential, so
`k` further points need at least `13 k - 50` places. -/

namespace SqPack.T13.Opus.Chain10

open R4 (Point unit step)
open BlockLift (edge joined far)

def S (d : ℕ) : Bool := decide (d = 1 ∨ d = 2 ∨ d = 4 ∨ (5 ≤ d ∧ (d % 13 = 5 ∨ d % 13 = 7 ∨ d % 13 = 10)))
def rule (_ d : ℕ) : Bool := S d
def fold (e : ℕ) : ℕ := if e < 18 then e else 5 + (e - 5) % 13

theorem fold_lt (e : ℕ) : fold e < 18 := by unfold fold; split <;> omega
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
def rows : Array ℕ := #[6070985471341818541186430940051005011449532206981662190925468356991210962704428547160941308995149169522783235382, 12141970942683637082372861880102010022899060963091796491126363828502405005244058812383979105978429302792118491756, 24283941885367274164745723760204020045798118475312065091528154771524793090323319342830054699944989569330789004504, 48567883770734548329491447520408040091596233499752602292331736657569569260481840403722205887878110102408132127152, 97135767541469096658982895040816080183192463548633676693938900429659121600798882525506508263744351168562816275296, 194271535082938193317965790081632160366384923646395825497153227973838226281432966769075113015476833300872184571584, 388543070165876386635931580163264320732769843841920123103581883062196435642701135256212322518941797565490923261312, 161429793513089035580003158761784675761168761582817642020471681683053468605758354709076734805306788243378286271232, 322859587026178071160006317523569351522337519714763756150218790480626920291351911136215566098601707450503124563456, 30062827233692404628152633482394737340304113328504908113745496519914437903059906469083221964626608013402688875520, 60125654467384809256305266964789474680608223206138288336766420154348858885955014656228540417241346990551929772032, 120251308934769618512610533929578949361216442961405048782808267423217700851745231030519177322470824944850411565056, 240502617869539237025221067859157898722432882471938569674891961960955384783325663779100451132929780853447377248256, 481005235739078474050442135718315797444865761493005611459059351036430752646486529276262998753847692670641306517504, 346354124659493210409024269871887629185360596884988618731426617631522102613329142749178087275118578453679052783616, 77051902500322683126188538179031292666350267668954633276161150821704802547014369695008264317660350019754545315840, 154103805000645366252377076358062585332700531887037738661597728757929588173863941108078625123308831003255642652672, 308207610001290732504754152716125170665401060323203949432470884630379159427563083934219346734605792970257837326336, 758873183917727317648303867506375626431194545385294678249684819418916175482252065090783236634779052912114401280, 1517746367835454635296607735012751252862385639899061465774796753357815430799705848243662961257689069570780823552, 3035492735670909270593215470025502505724767828926595040825020621235613941434613414549422410503509102888113668096]
theorem rows_ok : ∀ x y : Fin 21, ∀ f : Fin 18, rowf x f.val y = true → (rows[x.val]!).testBit (21 * f.val + y.val) = true := by
  decide +kernel

def ext (P : ℕ) : ℕ := P ||| ((P >>> 105) <<< 378) ||| ((P >>> 105) <<< 651)
def next (P i : ℕ) : ℕ := (ext P >>> (21 * (i / 21))) &&& rows[i % 21]!

theorem ext_bit (P m y : ℕ) (hm : m < 35) (hy : y < 21) (h : P.testBit (21 * fold m + y) = true) :
    (ext P).testBit (21 * m + y) = true := by
  unfold ext
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  unfold fold at h
  split at h
  · rw [h]; rfl
  · by_cases l : m < 31
    · have e : 105 + (21 * m + y - 378) = 21 * (5 + (m - 5) % 13) + y := by omega
      have g : 21 * m + y ≥ 378 := by omega
      rw [e, h]; simp [g]
    · have e : 105 + (21 * m + y - 651) = 21 * (5 + (m - 5) % 13) + y := by omega
      have g : 21 * m + y ≥ 651 := by omega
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

def levelOk (A B : Array ℕ) : Bool := A.toList.all fun P => scan (into B P) 378 P

structure Key where
  v : ℕ
  deriving BEq
instance : Hashable Key := ⟨fun k => UInt64.ofNat (k.v % 18446744073709551557)⟩

def collect (P : ℕ) : ℕ → ℕ → Std.HashSet Key → Std.HashSet Key
  | 0, _, H => H
  | n + 1, X, H => if X = 0 then H else
      collect P n (X ^^^ (1 <<< X.log2)) (if next P X.log2 = 0 then H else H.insert ⟨next P X.log2⟩)
def gen (A : Array ℕ) : Array ℕ := ((A.foldl (fun H P => collect P 378 P H) {}).toArray.map Key.v).qsort (· < ·)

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

theorem red_ok : run 8 #[rows[0]!] = true := by native_decide

theorem start_free : Free 9 (rows[0]!) := run_sound 8 _ red_ok _ (by simp)

/-! Unjoined base points. -/

def maskB : ℕ := 260936
theorem maskB_ok : ∀ f : Fin 18, f.val ≠ 0 → S f.val = false → maskB.testBit f.val = true := by decide +kernel
def extB (Q : ℕ) : ℕ := Q ||| ((Q >>> 5) <<< 18) ||| ((Q >>> 5) <<< 31)
def nextB (Q e : ℕ) : ℕ := (extB Q >>> e) &&& maskB

theorem extB_bit (P m : ℕ) (hm : m < 35) (h : P.testBit (fold m) = true) : (extB P).testBit m = true := by
  unfold extB
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  unfold fold at h
  split at h
  · rw [h]; rfl
  · by_cases l : m < 31
    · have e : 5 + (m - 18) = 5 + (m - 5) % 13 := by omega
      have g : m ≥ 18 := by omega
      rw [e, h]; simp [g]
    · have e : 5 + (m - 31) = 5 + (m - 5) % 13 := by omega
      have g : m ≥ 31 := by omega
      rw [e, h]; simp [g]

def T : List (ℕ × ℕ) := [(260936, 50), (97096, 40), (109384, 37), (224072, 35), (241992, 37), (256328, 37), (258568, 37), (129288, 38), (195136, 39), (178944, 41), (76616, 30), (106824, 24), (223560, 35), (241672, 24), (125192, 25), (193024, 26), (47360, 28), (78152, 27), (107016, 24), (92424, 25), (176192, 24), (174336, 22), (158272, 26), (92488, 25), (108808, 15), (93000, 30), (176384, 18), (108872, 24), (110856, 24), (176640, 26), (94728, 27), (43584, 24), (142080, 22), (221704, 23), (190528, 26), (96520, 27), (43776, 28), (237896, 24), (126984, 25), (178688, 28), (31296, 27), (205128, 22), (253960, 24), (63488, 26), (15104, 28), (74056, 20), (106504, 11), (176128, 13), (43264, 15), (77832, 14), (41472, 13), (10496, 15), (157760, 26), (110600, 24), (29184, 14), (221192, 23), (59392, 13), (14592, 15), (237576, 11), (61440, 13), (122888, 12), (47104, 15), (11008, 17), (204808, 10), (188416, 13), (10816, 17), (74248, 17), (41024, 11), (141568, 22), (156160, 13), (12352, 14), (139328, 9), (26624, 13), (45056, 13), (90120, 12), (174080, 13), (172096, 11), (141824, 13), (76040, 15), (172288, 9), (78088, 14), (41216, 5), (76104, 20), (106760, 11), (12544, 5), (73992, 10), (172032, 0), (27200, 17), (45312, 18), (139776, 13), (90632, 17), (43072, 11), (12800, 14), (139520, 9), (26688, 13), (43008, 2), (94216, 14), (43520, 15), (14848, 15), (30720, 14), (73736, 10), (40960, 0), (12288, 1), (8704, 4), (155648, 13), (10240, 2), (57344, 0), (28672, 1), (14336, 2), (10752, 4), (24576, 0), (8256, 7), (139264, 0), (141312, 13), (8448, 5), (8192, 0), (10304, 7), (25088, 4)]

theorem table_ok : (T.all fun a => (List.range 18).all fun e => !(a.1.testBit e) || e == 0 ||
    T.any fun b => b.1 == nextB a.1 e && decide (13 + b.2 ≤ a.2 + e)) = true := by decide +kernel

theorem long (k : ℕ) : ∀ a ∈ T, ∀ (c b : ℕ) (s : Finset ℕ), s.card = k →
    (∀ v ∈ s, c < v ∧ v ≤ b ∧ a.1.testBit (fold (v - c)) = true) →
    (∀ u ∈ s, ∀ v ∈ s, u < v → S (v - u) = false) → c ≤ b → 13 * k ≤ (b - c) + a.2 := by
  classical
  induction k with
  | zero => intro a _ c b s _ _ _ _; omega
  | succ k ih =>
    intro a ha c b s hs cov off cb
    have ne : s.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨v, hv, least⟩ := Finset.exists_min_image s id ne
    obtain ⟨cv, vb, bit⟩ := cov v hv
    have f1 := fold_lt (v - c)
    have nz : fold (v - c) ≠ 0 := fun h => by have := (fold_zero _).mp h; omega
    have line := List.all_eq_true.mp (List.all_eq_true.mp table_ok a ha) (fold (v - c)) (List.mem_range.mpr f1)
    rw [bit] at line
    have line : (T.any fun b => b.1 == nextB a.1 (fold (v - c)) && decide (13 + b.2 ≤ a.2 + fold (v - c))) = true := by
      simpa [nz] using line
    obtain ⟨t, ht, both⟩ := List.any_eq_true.mp line
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp both
    have e1 := eq_of_beq e1
    have e2 := of_decide_eq_true e2
    have rest := ih t ht v b (s.erase v) (by rw [Finset.card_erase_of_mem hv, hs]; rfl)
      (by
        intro w hw
        obtain ⟨nw, kw⟩ := Finset.mem_erase.mp hw
        have le : v ≤ w := least w kw
        have lt : v < w := lt_of_le_of_ne le (Ne.symm nw)
        refine ⟨lt, (cov w kw).2.1, ?_⟩
        have f2 := fold_lt (w - v)
        rw [e1, nextB, Nat.testBit_and, Nat.testBit_shiftRight]
        have whole : v - c + (w - v) = w - c := by omega
        rw [extB_bit a.1 (fold (v - c) + fold (w - v)) (by omega) (by rw [fold_add, whole]; exact (cov w kw).2.2)]
        exact maskB_ok ⟨fold (w - v), f2⟩ (fun h => by have := (fold_zero _).mp h; omega)
          (by show S (fold (w - v)) = false; rw [S_fold]; exact off v hv w kw lt))
      (fun u hu w hw => off u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)) vb
    have := fold_le (v - c)
    omega

/-- The lower bound for every `a`: base with `13 a - 50` points, lift with `21` times as many vertices. -/
theorem ramsey_linear (a : ℕ) (ha : 5 ≤ a) : 21 * (13 * a - 50) + 1 ≤ classicalRamseyNumber 10 (a + 6) := by
  classical
  refine BlockLift.bound 1 rule (13 * a - 50) a 9 (by decide) (by omega) (List.all_eq_true.mpr fun r hr => ?_)
    (List.all_eq_true.mpr fun r hr => ?_)
  · have r0 : r = 0 := by have := List.mem_range.mp hr; omega
    subst r0
    apply ColourLift.free_complete _ (BlockLift.edge_self 1 rule) (BlockLift.edge_symm 1 rule)
    intro s hs adj
    apply start_free 0 s _ adj
    intro v hv
    have e := (Bool.and_eq_true_iff.mp (List.mem_filter.mp (hs v hv)).2).2
    refine ⟨Nat.zero_le _, ?_⟩
    have ne : ((0, 0) : Point) ≠ v := fun h => by
      rw [← h, BlockLift.edge_self] at e
      exact Bool.noConfusion e
    exact rows_ok 0 v.2 ⟨fold (v.1 - 0), fold_lt _⟩ (row_of_edge (0, 0) v (by simp) ne e)
  · have r0 : r = 0 := by have := List.mem_range.mp hr; omega
    subst r0
    apply ColourLift.free_complete
    · intro v; simp [far]
    · intro v w
      unfold far
      rcases lt_trichotomy v w with l | l | l
      · simp [l, l.not_gt]
      · simp [l]
      · simp [l, l.not_gt]
    intro s hs pair
    have low : ∀ v ∈ s, 0 < v ∧ v < 13 * a - 50 ∧ S v = false := by
      intro v hv
      obtain ⟨x, y⟩ := List.mem_filter.mp (hs v hv)
      obtain ⟨y1, y2⟩ := Bool.and_eq_true_iff.mp y
      exact ⟨of_decide_eq_true y1, List.mem_range.mp x, by simpa [joined, rule] using y2⟩
    have := long s.card (maskB, 50) (by simp [T, maskB]) 0 (13 * a - 50 - 1) s rfl
      (by
        intro v hv
        obtain ⟨x, y, z⟩ := low v hv
        refine ⟨x, by omega, ?_⟩
        exact maskB_ok ⟨fold (v - 0), fold_lt _⟩ (fun h => by have := (fold_zero _).mp h; omega)
          (by show S (fold (v - 0)) = false; rw [S_fold]; exact z))
      (by
        intro u hu v hv l
        have := pair u hu v hv l.ne
        simpa [far, l, joined, rule] using this)
      (by omega)
    omega

theorem ramsey_10_19_ge_2500 : 2500 ≤ classicalRamseyNumber 10 19 := ramsey_linear 13 (by decide)
theorem ramsey_10_20_ge_2773 : 2773 ≤ classicalRamseyNumber 10 20 := ramsey_linear 14 (by decide)
theorem ramsey_10_21_ge_3046 : 3046 ≤ classicalRamseyNumber 10 21 := ramsey_linear 15 (by decide)
theorem ramsey_10_22_ge_3319 : 3319 ≤ classicalRamseyNumber 10 22 := ramsey_linear 16 (by decide)

#print axioms ramsey_linear

end SqPack.T13.Opus.Chain10
