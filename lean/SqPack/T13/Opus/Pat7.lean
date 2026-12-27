import SqPack.T13.Opus.PatW7

/-! The ordered patterns behind a clique of 7 points in the block lift of a triangle-free base (`PatKernel`): 8 patterns and the
triangle.  `c<i>` is a search for the pattern number `i` in a base, `t<i>` says what it proves; `walk_ends` is the walk through all label
sequences of a clique of 7 points.  Written by `r29/mkpat.py`; every list is checked here by the kernel. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Pat7

open CircKernel (force force_eq andK andK_eq)
open TagKernel (ones empty_of)
open PatKernel

def c0 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p3 => force (r p3) fun r3 =>
      each (fun p1 => force (r p1) fun r1 =>
        each (fun p2 => force (r p2) fun r2 =>
          Nat.ble (Nat.land (Nat.land r1 r2) (up G p3)) ones) n (Nat.land (Nat.land r0 (up G p1)) (dn p3))) n (Nat.land (Nat.land r3 (up G p0)) (dn p3))) n (Nat.land r0 (up G p0))) n A

theorem t0 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c0 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 5 [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have top : v 4 < n := low _ _ e14
  have lt : ∀ i, i < 5 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 4 with h | h
    · exact (mono i 4 h (by decide)).trans top
    · rw [show i = 4 by omega]
      exact top
  unfold c0 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e03).1 (up_bit (mono 0 3 (by decide) (by decide)) (lt 3 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e13).2 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 3 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e02).1 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide))))
  have z := empty_of h3 (Nat.le_add_left 64 (v 4))
  have y := land_bit (land_bit (hr _ _ e14).1 (hr _ _ e24).1) (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c1 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p1 => force (r p1) fun r1 =>
        each (fun p2 => force (r p2) fun r2 =>
          Nat.ble (Nat.land (Nat.land (Nat.land r1 r2) (up G p2)) (dn p4)) ones) n (Nat.land (Nat.land r0 (up G p1)) (dn p4))) n (Nat.land (Nat.land r4 (up G p0)) (dn p4))) n (Nat.land r0 (up G p0))) n A

theorem t1 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c1 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 5 [(0, 2), (1, 3), (2, 3), (0, 4), (1, 4)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e23 : R (v 2) (v 3) := e (2, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have top : v 4 < n := low _ _ e04
  have lt : ∀ i, i < 5 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 4 with h | h
    · exact (mono i 4 h (by decide)).trans top
    · rw [show i = 4 by omega]
      exact top
  unfold c1 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).1 (up_bit (mono 0 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e14).2 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e02).1 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have z := empty_of h3 (Nat.le_add_left 64 (v 3))
  have y := land_bit (land_bit (land_bit (hr _ _ e13).1 (hr _ _ e23).1) (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c2 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p3 => force (r p3) fun r3 =>
          Nat.ble (Nat.land (Nat.land (Nat.land r2 r3) (up G p0)) (dn p2)) ones) n (Nat.land (Nat.land r0 (up G p2)) (dn p4))) n (Nat.land (Nat.land r4 (up G p0)) (dn p4))) n (Nat.land r0 (up G p0))) n A

theorem t2 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c2 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 5 [(1, 2), (0, 3), (1, 3), (0, 4), (2, 4)] := by
  intro v mono e
  have e12 : R (v 1) (v 2) := e (1, 2) (by decide)
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have top : v 4 < n := low _ _ e04
  have lt : ∀ i, i < 5 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 4 with h | h
    · exact (mono i 4 h (by decide)).trans top
    · rw [show i = 4 by omega]
      exact top
  unfold c2 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).1 (up_bit (mono 0 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).2 (up_bit (mono 0 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e03).1 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have z := empty_of h3 (Nat.le_add_left 64 (v 1))
  have y := land_bit (land_bit (land_bit (hr _ _ e12).2 (hr _ _ e13).2) (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 2 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c3 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p1 => force (r p1) fun r1 =>
        each (fun p3 => force (r p3) fun r3 =>
          Nat.ble (Nat.land (Nat.land (Nat.land r1 r3) (up G p1)) (dn p3)) ones) n (Nat.land (Nat.land r0 (up G p1)) (dn p4))) n (Nat.land (Nat.land r4 (up G p0)) (dn p4))) n (Nat.land r0 (up G p0))) n A

theorem t3 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c3 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 5 [(1, 2), (0, 3), (2, 3), (0, 4), (1, 4)] := by
  intro v mono e
  have e12 : R (v 1) (v 2) := e (1, 2) (by decide)
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e23 : R (v 2) (v 3) := e (2, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have top : v 4 < n := low _ _ e04
  have lt : ∀ i, i < 5 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 4 with h | h
    · exact (mono i 4 h (by decide)).trans top
    · rw [show i = 4 by omega]
      exact top
  unfold c3 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).1 (up_bit (mono 0 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e14).2 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e03).1 (up_bit (mono 1 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have z := empty_of h3 (Nat.le_add_left 64 (v 2))
  have y := land_bit (land_bit (land_bit (hr _ _ e12).1 (hr _ _ e23).2) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c4 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p2 => force (r p2) fun r2 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p3 => force (r p3) fun r3 =>
        each (fun p4 => force (r p4) fun r4 =>
          each (fun p0 => force (r p0) fun r0 =>
            each (fun p6 => force (r p6) fun r6 =>
              Nat.ble (Nat.land (Nat.land (Nat.land r3 r6) (up G p0)) (dn p2)) ones) n (Nat.land r0 (up G p5))) n (Nat.land r4 (dn p2))) n (Nat.land (Nat.land r2 (up G p3)) (dn p5))) n (Nat.land (Nat.land r5 (up G p2)) (dn p5))) n (Nat.land r2 (up G p2))) n A

theorem t4 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c4 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 7 [(1, 3), (0, 4), (2, 4), (2, 5), (3, 5), (0, 6), (1, 6)] := by
  intro v mono e
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e06 : R (v 0) (v 6) := e (0, 6) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have top : v 6 < n := low _ _ e06
  have lt : ∀ i, i < 7 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · exact (mono i 6 h (by decide)).trans top
    · rw [show i = 6 by omega]
      exact top
  unfold c4 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 2 + 64) (Nat.le_add_left _ _) (all_bit (lt 2 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e25).1 (up_bit (mono 2 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e35).2 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).1 (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h4 := each_ok _ _ _ h3 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).2 (dn_bit (mono 0 2 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e06).1 (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have z := empty_of h5 (Nat.le_add_left 64 (v 1))
  have y := land_bit (land_bit (land_bit (hr _ _ e13).2 (hr _ _ e16).2) (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 2 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c5 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p3 => force (r p3) fun r3 =>
          each (fun p6 => force (r p6) fun r6 =>
            each (fun p0 => force (r p0) fun r0 =>
              Nat.ble (Nat.land (Nat.land (Nat.land r3 r0) (up G p4)) (dn p6)) ones) n (Nat.land r6 (dn p1))) n (Nat.land r2 (up G p4))) n (Nat.land (Nat.land r1 (up G p2)) (dn p4))) n (Nat.land (Nat.land r4 (up G p1)) (dn p4))) n (Nat.land r1 (up G p1))) n A

theorem t5 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c5 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 7 [(1, 3), (1, 4), (2, 4), (0, 5), (3, 5), (0, 6), (2, 6)] := by
  intro v mono e
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e06 : R (v 0) (v 6) := e (0, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have top : v 6 < n := low _ _ e06
  have lt : ∀ i, i < 7 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · exact (mono i 6 h (by decide)).trans top
    · rw [show i = 6 by omega]
      exact top
  unfold c5 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e14).1 (up_bit (mono 1 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e13).1 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have h4 := each_ok _ _ _ h3 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e26).1 (up_bit (mono 4 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h5 := each_ok _ _ _ h4 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e06).2 (dn_bit (mono 0 1 (by decide) (by decide))))
  have z := empty_of h5 (Nat.le_add_left 64 (v 5))
  have y := land_bit (land_bit (land_bit (hr _ _ e35).1 (hr _ _ e05).1) (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide)))) (dn_bit (mono 5 6 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c6 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p3 => force (r p3) fun r3 =>
    each (fun p6 => force (r p6) fun r6 =>
      each (fun p5 => force (r p5) fun r5 =>
        each (fun p1 => each (fun p2 => force (r p2) fun r2 =>
            each (fun p0 => force (r p0) fun r0 =>
              Nat.ble (Nat.land (Nat.land (Nat.land r2 r0) (up G p3)) (dn p5)) ones) n (Nat.land r5 (dn p1))) n (Nat.land (Nat.land r6 (up G p1)) (dn p3))) n (Nat.land (Nat.land r3 r5) (dn p3))) n (Nat.land (Nat.land r6 (up G p3)) (dn p6))) n (Nat.land r3 (up G p3))) n A

theorem t6 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c6 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 7 [(1, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 6), (3, 6), (5, 6)] := by
  intro v mono e
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e56 : R (v 5) (v 6) := e (5, 6) (by decide)
  have top : v 6 < n := low _ _ e26
  have lt : ∀ i, i < 7 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · exact (mono i 6 h (by decide)).trans top
    · rw [show i = 6 by omega]
      exact top
  unfold c6 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 3 + 64) (Nat.le_add_left _ _) (all_bit (lt 3 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e36).1 (up_bit (mono 3 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e56).2 (up_bit (mono 3 5 (by decide) (by decide)) (lt 5 (by decide)))) (dn_bit (mono 5 6 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e13).2 (hr _ _ e15).2) (dn_bit (mono 1 3 (by decide) (by decide))))
  have h4 := each_ok _ _ _ h3 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e26).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e05).2 (dn_bit (mono 0 1 (by decide) (by decide))))
  have z := empty_of h5 (Nat.le_add_left 64 (v 4))
  have y := land_bit (land_bit (land_bit (hr _ _ e24).1 (hr _ _ e04).1) (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c7 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p3 => force (r p3) fun r3 =>
        each (fun p0 => force (r p0) fun r0 =>
          each (fun p4 => force (r p4) fun r4 =>
            each (fun p6 => force (r p6) fun r6 =>
              Nat.ble (Nat.land (Nat.land (Nat.land r4 r6) (up G p1)) (dn p3)) ones) n (Nat.land r1 (up G p5))) n (Nat.land (Nat.land r0 (up G p3)) (dn p5))) n (Nat.land (Nat.land r1 r3) (dn p1))) n (Nat.land (Nat.land r5 (up G p1)) (dn p5))) n (Nat.land r1 (up G p1))) n A

theorem t7 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c7 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 7 [(0, 1), (0, 3), (0, 4), (2, 4), (1, 5), (3, 5), (1, 6), (2, 6)] := by
  intro v mono e
  have e01 : R (v 0) (v 1) := e (0, 1) (by decide)
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have top : v 6 < n := low _ _ e16
  have lt : ∀ i, i < 7 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · exact (mono i 6 h (by decide)).trans top
    · rw [show i = 6 by omega]
      exact top
  unfold c7 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e15).1 (up_bit (mono 1 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e35).2 (up_bit (mono 1 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e01).2 (hr _ _ e03).2) (dn_bit (mono 0 1 (by decide) (by decide))))
  have h4 := each_ok _ _ _ h3 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e04).1 (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e16).1 (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have z := empty_of h5 (Nat.le_add_left 64 (v 2))
  have y := land_bit (land_bit (land_bit (hr _ _ e24).2 (hr _ _ e26).2) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c8 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p1 => force (r p1) fun r1 =>
      Nat.ble (Nat.land (Nat.land r0 r1) (up G p1)) ones) n (Nat.land r0 (up G p0))) n A

theorem t8 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c8 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 3 [(0, 1), (0, 2), (1, 2)] := by
  intro v mono e
  have e01 : R (v 0) (v 1) := e (0, 1) (by decide)
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e12 : R (v 1) (v 2) := e (1, 2) (by decide)
  have top : v 2 < n := low _ _ e02
  have lt : ∀ i, i < 3 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 2 with h | h
    · exact (mono i 2 h (by decide)).trans top
    · rw [show i = 2 by omega]
      exact top
  unfold c8 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e01).1 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide))))
  have z := empty_of h1 (Nat.le_add_left 64 (v 2))
  have y := land_bit (land_bit (hr _ _ e02).1 (hr _ _ e12).1) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def pats : List (ℕ × List (ℕ × ℕ)) := [(5, [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]),
  (5, [(0, 2), (1, 3), (2, 3), (0, 4), (1, 4)]),
  (5, [(1, 2), (0, 3), (1, 3), (0, 4), (2, 4)]),
  (5, [(1, 2), (0, 3), (2, 3), (0, 4), (1, 4)]),
  (7, [(1, 3), (0, 4), (2, 4), (2, 5), (3, 5), (0, 6), (1, 6)]),
  (7, [(1, 3), (1, 4), (2, 4), (0, 5), (3, 5), (0, 6), (2, 6)]),
  (7, [(1, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 6), (3, 6), (5, 6)]),
  (7, [(0, 1), (0, 3), (0, 4), (2, 4), (1, 5), (3, 5), (1, 6), (2, 6)]),
  (3, [(0, 1), (0, 2), (1, 2)])]

/-- One search for all patterns. -/
def clean (r : ℕ → ℕ) (G A n : ℕ) : Bool := andK (c0 r G A n) ( andK (c1 r G A n) ( andK (c2 r G A n) ( andK (c3 r G A n) ( andK (c4 r G A n) ( andK (c5 r G A n) ( andK (c6 r G A n) ( andK (c7 r G A n) (c8 r G A n))))))))

theorem split {a b : Bool} (h : andK a b = true) : a = true ∧ b = true := by
  rw [andK_eq] at h
  exact Bool.and_eq_true_iff.mp h

theorem avoid {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n G A : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1) (ok : clean r G A n = true) : ∀ P ∈ pats, Avoid R P.1 P.2 := by
  rw [hG, hA] at ok
  unfold clean at ok
  obtain ⟨k0, ok⟩ := split ok
  obtain ⟨k1, ok⟩ := split ok
  obtain ⟨k2, ok⟩ := split ok
  obtain ⟨k3, ok⟩ := split ok
  obtain ⟨k4, ok⟩ := split ok
  obtain ⟨k5, ok⟩ := split ok
  obtain ⟨k6, ok⟩ := split ok
  obtain ⟨k7, ok⟩ := split ok
  unfold pats
  exact List.forall_mem_cons.mpr ⟨t0 hr low k0, List.forall_mem_cons.mpr ⟨t1 hr low k1, List.forall_mem_cons.mpr ⟨t2 hr low k2, List.forall_mem_cons.mpr ⟨t3 hr low k3, List.forall_mem_cons.mpr ⟨t4 hr low k4, List.forall_mem_cons.mpr ⟨t5 hr low k5, List.forall_mem_cons.mpr ⟨t6 hr low k6, List.forall_mem_cons.mpr ⟨t7 hr low k7, List.forall_mem_cons.mpr ⟨t8 hr low ok, fun _ h => by cases h⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Where a listed set comes from: the set, the pattern number, the blocks. -/
def pairs : List ((ℕ × ℕ) × (ℕ × List ℕ)) := [((25820200960, 16), (0, [0, 1, 2, 3, 4])), ((6597120163840, 32), (0, [0, 1, 2, 3, 5])), ((1688849910661120, 64), (0, [0, 1, 2, 3, 6])), ((6609954734080, 32), (0, [0, 1, 2, 4, 5])), ((1688862745231360, 64), (0, [0, 1, 2, 4, 6])), ((1692148395212800, 64), (0, [0, 1, 2, 5, 6])), ((11008017956864, 32), (0, [0, 1, 3, 4, 5])), ((2814762668785664, 64), (0, [0, 1, 3, 4, 6])), ((2818048318767104, 64), (0, [0, 1, 3, 5, 6])), ((5069852410642432, 64), (0, [0, 1, 4, 5, 6])), ((13215631147008, 32), (0, [0, 2, 3, 4, 5])), ((3377721212141568, 64), (0, [0, 2, 3, 4, 6])), ((3383197295443968, 64), (0, [0, 2, 3, 5, 6])), ((5635001387319296, 64), (0, [0, 2, 4, 5, 6])), ((6765299340673024, 64), (0, [0, 3, 4, 5, 6])), ((13219942891520, 32), (0, [1, 2, 3, 4, 5])), ((3377725523886080, 64), (0, [1, 2, 3, 4, 6])), ((3384296823848960, 64), (0, [1, 2, 3, 5, 6])), ((5636105193914368, 64), (0, [1, 2, 4, 5, 6])), ((6766403147268096, 64), (0, [1, 3, 4, 5, 6])), ((6768610760458240, 64), (0, [2, 3, 4, 5, 6])), ((12985630720, 16), (1, [0, 1, 2, 3, 4])), ((3298635612160, 32), (1, [0, 1, 2, 3, 5])), ((844425030860800, 64), (1, [0, 1, 2, 3, 6])), ((3324304752640, 32), (1, [0, 1, 2, 4, 5])), ((844450700001280, 64), (1, [0, 1, 2, 4, 6])), ((851021999964160, 64), (1, [0, 1, 2, 5, 6])), ((3341501333504, 32), (1, [0, 1, 3, 4, 5])), ((844467896582144, 64), (1, [0, 1, 3, 4, 6])), ((855420063186944, 64), (1, [0, 1, 3, 5, 6])), ((864220434399232, 64), (1, [0, 1, 4, 5, 6])), ((5549114523648, 32), (1, [0, 2, 3, 4, 5])), ((1407426439938048, 64), (1, [0, 2, 3, 4, 6])), ((1420569039863808, 64), (1, [0, 2, 3, 5, 6])), ((1429369411076096, 64), (1, [0, 2, 4, 5, 6])), ((2559667364429824, 64), (1, [0, 3, 4, 5, 6])), ((6648642928640, 32), (1, [1, 2, 3, 4, 5])), ((1688901433425920, 64), (1, [1, 2, 3, 4, 6])), ((1702044033351680, 64), (1, [1, 2, 3, 5, 6])), ((1710848682754048, 64), (1, [1, 2, 4, 5, 6])), ((2841146636107776, 64), (1, [1, 3, 4, 5, 6])), ((3404105179463680, 64), (1, [2, 3, 4, 5, 6])), ((21525299200, 16), (2, [0, 1, 2, 3, 4])), ((5497608601600, 32), (2, [0, 1, 2, 3, 5])), ((1407374934016000, 64), (2, [0, 1, 2, 3, 6])), ((5510443171840, 32), (2, [0, 1, 2, 4, 5])), ((1407387768586240, 64), (2, [0, 1, 2, 4, 6])), ((1410673418567680, 64), (2, [0, 1, 2, 5, 6])), ((9908523106304, 32), (2, [0, 1, 3, 4, 5])), ((2533287708852224, 64), (2, [0, 1, 3, 4, 6])), ((2536573358833664, 64), (2, [0, 1, 3, 5, 6])), ((4788381728899072, 64), (2, [0, 1, 4, 5, 6])), ((9917146595328, 32), (2, [0, 2, 3, 4, 5])), ((2533296332341248, 64), (2, [0, 2, 3, 4, 6])), ((2538772415643648, 64), (2, [0, 2, 3, 5, 6])), ((4790589342089216, 64), (2, [0, 2, 4, 5, 6])), ((4795004568469504, 64), (2, [0, 3, 4, 5, 6])), ((11020953190400, 32), (2, [1, 2, 3, 4, 5])), ((2814775604019200, 64), (2, [1, 2, 3, 4, 6])), ((2821346903982080, 64), (2, [1, 2, 3, 5, 6])), ((5073163830427648, 64), (2, [1, 2, 4, 5, 6])), ((5077579056807936, 64), (2, [1, 3, 4, 5, 6])), ((5642728033484800, 64), (2, [2, 3, 4, 5, 6])), ((12968919040, 16), (3, [0, 1, 2, 3, 4])), ((3298618900480, 32), (3, [0, 1, 2, 3, 5])), ((844425014149120, 64), (3, [0, 1, 2, 3, 6])), ((3320009850880, 32), (3, [0, 1, 2, 4, 5])), ((844446405099520, 64), (3, [0, 1, 2, 4, 6])), ((849922488401920, 64), (3, [0, 1, 2, 5, 6])), ((3337223143424, 32), (3, [0, 1, 3, 4, 5])), ((844463618392064, 64), (3, [0, 1, 3, 4, 6])), ((854320568336384, 64), (3, [0, 1, 3, 5, 6])), ((863125217738752, 64), (3, [0, 1, 4, 5, 6])), ((5536279953408, 32), (3, [0, 2, 3, 4, 5])), ((1407413605367808, 64), (3, [0, 2, 3, 4, 6])), ((1417270555312128, 64), (3, [0, 2, 3, 5, 6])), ((1426083761094656, 64), (3, [0, 2, 4, 5, 6])), ((2552000847806464, 64), (3, [0, 3, 4, 5, 6])), ((6640086548480, 32), (3, [1, 2, 3, 4, 5])), ((1688892877045760, 64), (3, [1, 2, 3, 4, 6])), ((1699845043650560, 64), (3, [1, 2, 3, 5, 6])), ((1708658249433088, 64), (3, [1, 2, 4, 5, 6])), ((2834575336144896, 64), (3, [1, 3, 4, 5, 6])), ((3399724312821760, 64), (3, [2, 3, 4, 5, 6])), ((857640578056192, 64), (4, [0, 1, 2, 3, 4, 5, 6])), ((1417296291561472, 64), (5, [0, 1, 2, 3, 4, 5, 6])), ((12388219018543104, 64), (6, [0, 1, 2, 3, 4, 5, 6])), ((1699866468155648, 64), (7, [0, 1, 2, 3, 4, 5, 6]))]

theorem hits_eq : hits = pairs.map Prod.fst := by decide +kernel
theorem listed : (pairs.all fun z => fits pats z.1 z.2) = true := by decide +kernel

theorem good : ∀ h ∈ hits, ∃ x : ℕ × List ℕ, fits pats h x = true := by
  intro h hh
  rw [hits_eq] at hh
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
  exact ⟨z.2, List.all_eq_true.mp listed z hz⟩

/-- `R(7, a + 6) ≥ 21 n + 1` from an ordered base that contains none of the patterns and at most `a` pairwise unjoined points. -/
theorem bound {q n a w W T G A v V B B' P O O' N : ℕ} {S : ℕ → ℕ → Bool} (hq : 0 < q) (hqn : q ≤ n) (ha : 5 ≤ a)
    (tab : joinTable q S n w W T = true) (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1)
    (red : clean (SixKernel.look w W T) G A n = true) (far : farTables q S n v V B B' P O O' = true)
    (few : TagKernel.go (SixKernel.look v V B) (SixKernel.look v V B') N a P = true) :
    21 * n + 1 ≤ classicalRamseyNumber 7 (a + 6) :=
  have none := avoid (rows_of q S n tab) (fun _ _ h => h.2.1) hG hA red
  PatKernel.bound q S hq ha (blue_of q S far hqn few) (no_clique q S n (by decide)
    (tri_of q S n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [pats]))) (done_of q S n good none) walk_ends)

#print axioms bound

end SqPack.T13.Opus.Pat7
