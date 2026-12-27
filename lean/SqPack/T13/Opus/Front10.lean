import SqPack.T13.Opus.Front10.Chain
import SqPack.T13.Opus.Front10.F0
import SqPack.T13.Opus.Front10.F1
import SqPack.T13.Opus.Front10.F2

/-! R(10,t) >= 273 t - 2666 for every t >= 11: the period-13 chain and one point in front of it.  -/

namespace SqPack.T13.Opus.Front10

open R4 (Point unit step)
open BlockLift (edge joined far)


theorem start_free : Free 9 (rows[0]!) := run_sound 8 _ red_ok _ (by simp)

/-! Unjoined base points. -/

def maskB : ℕ := 2137783112
theorem maskB_ok : ∀ f : Fin 31, f.val ≠ 0 → S f.val = false → maskB.testBit f.val = true := by decide +kernel
def extB (Q : ℕ) : ℕ := Q ||| ((Q >>> 18) <<< 31) ||| ((Q >>> 18) <<< 44) ||| ((Q >>> 18) <<< 57)
def nextB (Q e : ℕ) : ℕ := (extB Q >>> e) &&& maskB

theorem extB_bit (P m : ℕ) (hm : m < 61) (h : P.testBit (fold m) = true) : (extB P).testBit m = true := by
  unfold extB
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  unfold fold at h
  split at h
  · rw [h]; rfl
  · by_cases l : m < 44
    · have e : 18 + (m - 31) = 18 + (m - 18) % 13 := by omega
      have g : m ≥ 31 := by omega
      rw [e, h]; simp [g]
    · by_cases l2 : m < 57
      · have e : 18 + (m - 44) = 18 + (m - 18) % 13 := by omega
        have g : m ≥ 44 := by omega
        rw [e, h]; simp [g]
      · have e : 18 + (m - 57) = 18 + (m - 18) % 13 := by omega
        have g : m ≥ 57 := by omega
        rw [e, h]; simp [g]

def T : List (ℕ × ℕ) := [(2137783112, 50), (2078788082, 49), (795441992, 40), (896117576, 37), (1835756360, 35), (1982574920, 37), (2100029768, 37), (2118382088, 37), (1059191048, 38), (1598749248, 39), (1466088192, 41), (2103697480, 37), (1328183304, 40), (1732983368, 40), (1936431872, 41), (2036583168, 35), (2087445320, 37), (1863022664, 40), (2103700232, 37), (1047130952, 50), (526973760, 44), (1328183616, 40), (1596651840, 40), (2001451592, 50), (627649352, 30), (875143496, 24), (1831561544, 35), (1979953160, 24), (1025632520, 25), (1581445632, 26), (388020480, 28), (640233800, 27), (876716552, 24), (757164296, 25), (1443541056, 24), (1428334848, 22), (1296722496, 26), (757688648, 25), (891398408, 15), (761883464, 30), (1445114112, 18), (891922760, 24), (908177672, 24), (1447211520, 26), (776040968, 27), (357083712, 24), (1164061440, 22), (1816355336, 23), (1560995904, 26), (790722824, 27), (358656768, 28), (1949016392, 24), (1040314376, 25), (1463990784, 28), (256408128, 27), (1680548168, 22), (2080628744, 24), (520157184, 26), (123747072, 28), (254310408, 27), (828476160, 28), (1042411784, 25), (524876352, 39), (254310720, 27), (1195522560, 15), (745104200, 30), (1445638464, 31), (1963698248, 24), (694242048, 30), (1009377608, 25), (507572736, 26), (654391304, 15), (1415750400, 22), (354986304, 20), (1699424840, 35), (621357128, 20), (1948492040, 11), (489220416, 25), (1308782592, 14), (375436032, 31), (1835232008, 35), (908702024, 37), (1294625088, 35), (1715679752, 27), (1548411456, 24), (778662728, 40), (1461893376, 28), (894020168, 37), (371765568, 31), (1695230024, 22), (1008853256, 12), (508097088, 37), (1191327744, 14), (789149768, 27), (895593224, 28), (224947008, 30), (1177170240, 18), (1594554432, 39), (761359112, 30), (86518080, 20), (1577250816, 26), (922859528, 28), (659110472, 40), (879338312, 37), (1712009288, 27), (2084823560, 24), (522254592, 38), (1326086208, 27), (1829464136, 35), (1980477512, 37), (2099505416, 37), (1044509192, 37), (253786368, 27), (1196046912, 27), (359181120, 31), (2083250504, 37), (788625416, 27), (1464515136, 37), (1432529664, 35), (625551944, 30), (1563093312, 35), (1845719048, 27), (1564666368, 26), (392215296, 41), (606675272, 20), (872521736, 11), (1443016704, 13), (354461952, 15), (637612040, 14), (339780096, 13), (85993728, 15), (1292527680, 26), (906080264, 24), (239104512, 14), (1812160520, 23), (486598656, 13), (119552256, 15), (1946394632, 11), (503377920, 13), (1006755848, 12), (385923072, 15), (90188544, 17), (1677926408, 10), (1543692288, 13), (88615488, 17), (608248328, 17), (336109632, 11), (1159866624, 22), (1279418880, 13), (101199936, 14), (1141514304, 9), (218130432, 13), (369143808, 13), (738287624, 12), (1426237440, 13), (1409982528, 11), (1161964032, 13), (622930184, 15), (1411555584, 9), (639709448, 14), (337682688, 5), (623454536, 20), (874619144, 11), (102772992, 5), (606150920, 10), (1409458176, 0), (222849600, 17), (371241216, 18), (1145184768, 13), (742482440, 17), (352888896, 11), (104870400, 14), (1143087360, 9), (218654784, 13), (352364544, 2), (771846152, 14), (356559360, 15), (121649664, 15), (251688960, 14), (560007936, 17), (117454848, 2), (338207040, 20), (740385032, 12), (369668160, 24), (1157769216, 13), (206070336, 17), (103297344, 18), (1143611712, 9), (252213312, 14), (610870088, 30), (1946918984, 24), (487123008, 13), (234909696, 1), (73409280, 5), (220752192, 25), (1174548480, 1), (1426761792, 24), (773943560, 14), (88091136, 4), (1412079936, 22), (390117888, 28), (740909384, 25), (620832776, 15), (341877504, 18), (1678450760, 22), (469819392, 0), (205545984, 4), (1162488384, 22), (373338624, 26), (67117056, 0), (1275224064, 13), (84420672, 7), (889825352, 24), (1178743296, 14), (641806856, 27), (340304448, 24), (1413652992, 13), (1680023816, 10), (106967808, 18), (627125000, 17), (1459795968, 26), (1711484936, 14), (1547887104, 13), (1682121224, 22), (1544216640, 24), (1296198144, 26), (1158293568, 22), (83896320, 2), (69738816, 7), (470343744, 12), (755591240, 25), (90712896, 30), (889301000, 15), (335585280, 0), (222325248, 17), (604577864, 20), (488696064, 25), (638136392, 27), (220227840, 25), (1175072832, 14), (122174016, 27), (1560471552, 26), (755066888, 25), (1430432256, 26), (604053512, 10), (100675584, 1), (71311872, 4), (201351168, 0), (67641408, 7), (1140989952, 0), (69214464, 5), (71836224, 17), (201875520, 12)]

theorem memB : (maskB, 50) ∈ T := List.Mem.head _

theorem table_ok : (T.all fun a => (List.range 31).all fun e => !(a.1.testBit e) || e == 0 ||
    T.any fun b => b.1 == nextB a.1 e && decide (13 + b.2 ≤ a.2 + e)) = true := by native_decide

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
    have := long s.card (maskB, 50) memB 0 (13 * a - 50 - 1) s rfl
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


#print axioms ramsey_linear

/-! ## One point in front of the chain

Point `0` of the base is new; the points `1, 2, ..` are the chain (the rule depends on differences only).  Point `0` is joined to
`e` when `N e`.  A clique through the new point has at most three vertices in its block; for every such part the mask of the
vertices joined to all of them starts the same level-by-level search. -/

def rule2 (r d : ℕ) : Bool := if r = 0 then N d else S d

theorem N_fold (d : ℕ) : N (fold d) = N d := by
  unfold N fold
  split
  · rfl
  · rw [decide_eq_decide]; omega

theorem edge_tail {n : ℕ} {p w : Point} (p0 : p.1 ≠ 0) (pn : p.1 < n) (w0 : w.1 ≠ 0) (wn : w.1 < n) :
    edge n rule2 p w = edge 1 rule p w := by
  have e1 : p.1 % n = p.1 := Nat.mod_eq_of_lt pn
  have e2 : w.1 % n = w.1 := Nat.mod_eq_of_lt wn
  simp [edge, joined, e1, e2, rule2, rule, p0, w0]


theorem front_cell {n : ℕ} {v : Point} (q : Fin 21) (v0 : v.1 ≠ 0) (e : edge n rule2 (0, q) v = true) :
    cell (fold (v.1 - 0)) v.2 q = true := by
  have z : (0 : ℕ) ≠ v.1 := Ne.symm v0
  have l : 0 < v.1 := Nat.pos_of_ne_zero v0
  have nz : fold v.1 ≠ 0 := fun h => v0 ((fold_zero _).mp h)
  simp only [edge, joined, if_neg z, if_pos l, Nat.zero_mod, rule2, if_true, Nat.sub_zero] at e
  simp only [cell, Nat.sub_zero, N_fold, bne_iff_ne, ne_eq, nz, not_false_eq_true, Bool.and_eq_true, true_and]
  exact e


theorem holds_bit (m : ℕ) (p : ℕ → Fin 21 → Bool) (h : holdsM m p = true) (f : ℕ) (hf : f < 31) (x : Fin 21)
    (hp : p f x = true) : m.testBit (21 * f + x.val) = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h f (List.mem_range.mpr hf)) x (List.mem_finRange x)
  simpa [hp] using this

theorem mask0_ok : holdsM (bits p0) p0 = true := by native_decide
theorem mask1_ok : ((List.finRange 21).all fun y => holdsM (bits (p1 y)) (p1 y)) = true := by native_decide
theorem mask2_ok : ((List.finRange 21).all fun y => (List.finRange 21).all fun z => holdsM (bits (p2 y z)) (p2 y z)) = true := by
  native_decide


theorem block_ok : ((List.finRange 21).all fun x => (List.finRange 21).all fun y => (List.finRange 21).all fun z =>
    !(R4.unit x && R4.unit y && R4.unit z && R4.unit (y - x) && R4.unit (z - x) && R4.unit (z - y))) = true := by native_decide

theorem edge_block {n : ℕ} (x y : Fin 21) : edge n rule2 (0, x) (0, y) = R4.unit (y - x) := by simp [edge]

theorem front_few {n : ℕ} (s : Finset Point) (low : ∀ v ∈ s, v.1 < n) (zero : ∀ v ∈ s, edge n rule2 (0, 0) v = true)
    (adj : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge n rule2 p r = true) : s.card < 9 := by
  classical
  have total := Finset.card_filter_add_card_filter_not (s := s) (fun v => v.1 = 0)
  have in0 : ∀ v ∈ s.filter (fun v => v.1 = 0), v ∈ s ∧ v = (0, v.2) := fun v hv => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hv
    exact ⟨a, Prod.ext b rfl⟩
  have un : ∀ v ∈ s.filter (fun v => v.1 = 0), R4.unit v.2 = true := fun v hv => by
    obtain ⟨a, b⟩ := in0 v hv
    have := zero v a
    rw [b, edge_block] at this
    simpa using this
  have two : ∀ u ∈ s.filter (fun v => v.1 = 0), ∀ v ∈ s.filter (fun v => v.1 = 0), u ≠ v → R4.unit (v.2 - u.2) = true := by
    intro u hu v hv ne
    obtain ⟨a, b⟩ := in0 u hu
    obtain ⟨c, d⟩ := in0 v hv
    have := adj u a v c ne
    rw [b, d, edge_block] at this
    exact this
  have tail : ∀ p ∈ s.filter (fun v => ¬ v.1 = 0), ∀ r ∈ s.filter (fun v => ¬ v.1 = 0), p ≠ r → edge 1 rule p r = true := by
    intro p hp r hr ne
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hp
    obtain ⟨c, d⟩ := Finset.mem_filter.mp hr
    rw [← edge_tail b (low p a) d (low r c)]
    exact adj p a r c ne
  have c0 : ∀ v ∈ s.filter (fun v => ¬ v.1 = 0), cell (fold (v.1 - 0)) v.2 0 = true := fun v hv => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hv
    exact front_cell 0 b (zero v a)
  have cu : ∀ u ∈ s.filter (fun v => v.1 = 0), ∀ v ∈ s.filter (fun v => ¬ v.1 = 0), cell (fold (v.1 - 0)) v.2 u.2 = true := by
    intro u hu v hv
    obtain ⟨a, b⟩ := in0 u hu
    obtain ⟨c, d⟩ := Finset.mem_filter.mp hv
    have ne : u ≠ v := fun h => d (by rw [← h, b])
    have := adj u a v c ne
    rw [b] at this
    exact front_cell u.2 d this
  have few : (s.filter fun v => v.1 = 0).card ≤ 2 := by
    by_contra big
    obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := Finset.two_lt_card.mp (not_le.mp big)
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp block_ok x.2 (List.mem_finRange _)) y.2
      (List.mem_finRange _)) z.2 (List.mem_finRange _)
    rw [un x hx, un y hy, un z hz, two x hx y hy xy, two x hx z hz xz, two y hy z hz yz] at this
    exact Bool.noConfusion this
  rcases Nat.lt_or_ge (s.filter fun v => v.1 = 0).card 1 with h | h
  · have := run_sound 8 _ front0 (bits p0) (by simp) 0 _
      (fun v hv => ⟨Nat.zero_le _, holds_bit _ _ mask0_ok _ (fold_lt _) v.2 (c0 v hv)⟩) tail
    omega
  rcases Nat.lt_or_ge (s.filter fun v => v.1 = 0).card 2 with h' | h'
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.lt_succ_iff.mp h') h)
    have mu : u ∈ s.filter (fun v => v.1 = 0) := by rw [hu]; exact Finset.mem_singleton_self u
    have mem : bits (p1 u.2) ∈ A1.toList := by
      simp only [A1, List.toList_toArray, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨u.2, un u mu, rfl⟩
    have := run_sound 7 _ front1 _ mem 0 _
      (fun v hv => ⟨Nat.zero_le _, holds_bit _ _ (List.all_eq_true.mp mask1_ok u.2 (List.mem_finRange _)) _ (fold_lt _) v.2
        (by simp only [p1, c0 v hv, cu u mu v hv, Bool.and_self])⟩) tail
    omega
  · obtain ⟨u, w, ne, hu⟩ := Finset.card_eq_two.mp (le_antisymm few h')
    have mu : u ∈ s.filter (fun v => v.1 = 0) := by rw [hu]; simp
    have mw : w ∈ s.filter (fun v => v.1 = 0) := by rw [hu]; simp
    have mem : bits (p2 u.2 w.2) ∈ A2.toList := by
      simp only [A2, List.toList_toArray, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨(u.2, w.2), ⟨⟨u.2, w.2, rfl⟩, by rw [un u mu, un w mw, two u mu w mw ne]; rfl⟩, rfl⟩
    have := run_sound 6 _ front2 _ mem 0 _
      (fun v hv => ⟨Nat.zero_le _, holds_bit _ _ (List.all_eq_true.mp (List.all_eq_true.mp mask2_ok u.2 (List.mem_finRange _))
        w.2 (List.mem_finRange _)) _ (fold_lt _) v.2 (by simp only [p2, c0 v hv, cu u mu v hv, cu w mw v hv, Bool.and_self])⟩) tail
    omega

def maskU : ℕ := 2078788082
theorem memU : (maskU, 49) ∈ T := List.Mem.tail _ (List.Mem.head _)
theorem maskU_ok : ∀ f : Fin 31, f.val ≠ 0 → N f.val = false → maskU.testBit f.val = true := by decide +kernel

/-- One point more than `ramsey_linear`, for every `a`. -/
theorem ramsey_front (a : ℕ) (ha : 5 ≤ a) : 21 * (13 * a - 49) + 1 ≤ classicalRamseyNumber 10 (a + 6) := by
  classical
  refine BlockLift.bound (13 * a - 49) rule2 (13 * a - 49) a 9 (by omega) (by omega) (List.all_eq_true.mpr fun r hr => ?_)
    (List.all_eq_true.mpr fun r hr => ?_)
  · have rn := List.mem_range.mp hr
    apply ColourLift.free_complete _ (BlockLift.edge_self _ rule2) (BlockLift.edge_symm _ rule2)
    intro s hs adj
    have facts : ∀ v ∈ s, v.1 < 13 * a - 49 ∧ r ≤ v.1 ∧ edge (13 * a - 49) rule2 (r, 0) v = true := by
      intro v hv
      obtain ⟨x, y⟩ := List.mem_filter.mp (hs v hv)
      obtain ⟨y1, y2⟩ := Bool.and_eq_true_iff.mp y
      refine ⟨?_, of_decide_eq_true y1, y2⟩
      unfold R4.pool at x
      obtain ⟨u, hu, w⟩ := List.mem_flatMap.mp x
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp w
      exact List.mem_range.mp hu
    by_cases r0 : r = 0
    · subst r0
      exact front_few s (fun v hv => (facts v hv).1) (fun v hv => (facts v hv).2.2) adj
    · have adj' : ∀ p ∈ s, ∀ w ∈ s, p ≠ w → edge 1 rule p w = true := by
        intro p hp w hw ne
        have a1 := facts p hp
        have a2 := facts w hw
        rw [← edge_tail (by omega) a1.1 (by omega) a2.1]
        exact adj p hp w hw ne
      apply start_free r s _ adj'
      intro v hv
      obtain ⟨vn, rv, e⟩ := facts v hv
      rw [edge_tail (p := (r, 0)) r0 rn (by omega) vn] at e
      refine ⟨rv, ?_⟩
      have ne : ((r, 0) : Point) ≠ v := fun h => by
        rw [← h, BlockLift.edge_self] at e
        exact Bool.noConfusion e
      exact rows_ok 0 v.2 ⟨fold (v.1 - r), fold_lt _⟩ (row_of_edge (r, 0) v (by simp; omega) ne e)
  · have rn := List.mem_range.mp hr
    apply ColourLift.free_complete
    · intro v; simp [far]
    · intro v w
      unfold far
      rcases lt_trichotomy v w with l | l | l
      · simp [l, l.not_gt]
      · simp [l]
      · simp [l, l.not_gt]
    intro s hs pair
    have low : ∀ v ∈ s, r < v ∧ v < 13 * a - 49 ∧ rule2 r (v - r) = false := by
      intro v hv
      obtain ⟨x, y⟩ := List.mem_filter.mp (hs v hv)
      obtain ⟨y1, y2⟩ := Bool.and_eq_true_iff.mp y
      exact ⟨of_decide_eq_true y1, List.mem_range.mp x, by simpa [joined, Nat.mod_eq_of_lt rn] using y2⟩
    have off : ∀ u ∈ s, ∀ v ∈ s, u < v → S (v - u) = false := by
      intro u hu v hv l
      have h := pair u hu v hv l.ne
      have u0 : u ≠ 0 := by have := (low u hu).1; omega
      simpa [far, l, joined, Nat.mod_eq_of_lt (low u hu).2.1, rule2, u0] using h
    by_cases r0 : r = 0
    · subst r0
      have := long s.card (maskU, 49) memU 0 (13 * a - 49 - 1) s rfl
        (by
          intro v hv
          obtain ⟨x, y, z⟩ := low v hv
          refine ⟨x, by omega, ?_⟩
          exact maskU_ok ⟨fold (v - 0), fold_lt _⟩ (fun h => by have := (fold_zero _).mp h; omega)
            (by show N (fold (v - 0)) = false; rw [N_fold]; simpa [rule2] using z)) off (by omega)
      omega
    · have := long s.card (maskB, 50) memB r (13 * a - 49 - 1) s rfl
        (by
          intro v hv
          obtain ⟨x, y, z⟩ := low v hv
          refine ⟨x, by omega, ?_⟩
          exact maskB_ok ⟨fold (v - r), fold_lt _⟩ (fun h => by have := (fold_zero _).mp h; omega)
            (by show S (fold (v - r)) = false; rw [S_fold]; simpa [rule2, r0] using z)) off (by omega)
      omega

theorem ramsey_10_15_ge_1429 : 1429 ≤ classicalRamseyNumber 10 15 := ramsey_front 9 (by decide)
theorem ramsey_10_19_ge_2521 : 2521 ≤ classicalRamseyNumber 10 19 := ramsey_front 13 (by decide)
theorem ramsey_10_20_ge_2794 : 2794 ≤ classicalRamseyNumber 10 20 := ramsey_front 14 (by decide)
theorem ramsey_10_21_ge_3067 : 3067 ≤ classicalRamseyNumber 10 21 := ramsey_front 15 (by decide)
theorem ramsey_10_22_ge_3340 : 3340 ≤ classicalRamseyNumber 10 22 := ramsey_front 16 (by decide)

#print axioms ramsey_front
#print axioms ramsey_10_22_ge_3340

end SqPack.T13.Opus.Front10
