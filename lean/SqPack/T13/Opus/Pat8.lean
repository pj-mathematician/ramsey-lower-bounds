import SqPack.T13.Opus.PatW8

/-! The ordered patterns behind a clique of 8 points in the block lift of a triangle-free base (`PatKernel`): 12 patterns and the
triangle.  `c<i>` is a search for the pattern number `i` in a base, `t<i>` says what it proves; `walk_ends` is the walk through all label
sequences of a clique of 8 points.  Written by `r29/mkpat.py`; every list is checked here by the kernel. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Pat8

open CircKernel (force force_eq andK andK_eq)
open TagKernel (ones empty_of)
open PatKernel

def c0 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p2 => force (r p2) fun r2 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p3 => force (r p3) fun r3 =>
        each (fun p7 => force (r p7) fun r7 =>
          each (fun p4 => force (r p4) fun r4 =>
            each (fun p1 => each (fun p6 => force (r p6) fun r6 =>
                Nat.ble (Nat.land (Nat.land r3 r6) (dn p1)) ones) n (Nat.land (Nat.land r2 (up G p5)) (dn p7))) n (Nat.land (Nat.land r5 r4) (dn p2))) n (Nat.land (Nat.land r7 (up G p3)) (dn p5))) n (Nat.land (Nat.land r2 r3) (up G p5))) n (Nat.land (Nat.land r5 (up G p2)) (dn p5))) n (Nat.land r2 (up G p2))) n A

theorem t0 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c0 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 3), (1, 4), (1, 5), (2, 5), (3, 5), (0, 6), (2, 6), (2, 7), (3, 7), (4, 7)] := by
  intro v mono e
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e06 : R (v 0) (v 6) := e (0, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e27 : R (v 2) (v 7) := e (2, 7) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have top : v 7 < n := low _ _ e27
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c0 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 2 + 64) (Nat.le_add_left _ _) (all_bit (lt 2 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e25).1 (up_bit (mono 2 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e35).2 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e27).1 (hr _ _ e37).1) (up_bit (mono 5 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e47).2 (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e15).2 (hr _ _ e14).2) (dn_bit (mono 1 2 (by decide) (by decide))))
  have h6 := each_ok _ _ _ h5 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e26).1 (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide)))) (dn_bit (mono 6 7 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 0))
  have y := land_bit (land_bit (hr _ _ e03).2 (hr _ _ e06).2) (dn_bit (mono 0 1 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c1 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p5 => force (r p5) fun r5 =>
          each (fun p3 => force (r p3) fun r3 =>
            each (fun p6 => each (fun p1 => force (r p1) fun r1 =>
                Nat.ble (Nat.land (Nat.land r4 r1) (up G p6)) ones) n (Nat.land (Nat.land r5 (up G p0)) (dn p2))) n (Nat.land (Nat.land r2 r3) (up G p5))) n (Nat.land (Nat.land r0 (up G p2)) (dn p4))) n (Nat.land (Nat.land r0 r2) (up G p4))) n (Nat.land (Nat.land r4 (up G p0)) (dn p4))) n (Nat.land r0 (up G p0))) n A

theorem t1 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c1 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 5), (2, 6), (3, 6), (1, 7), (4, 7)] := by
  intro v mono e
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e17 : R (v 1) (v 7) := e (1, 7) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have top : v 7 < n := low _ _ e17
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c1 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).1 (up_bit (mono 0 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).2 (up_bit (mono 0 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e05).1 (hr _ _ e25).1) (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e03).1 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e26).1 (hr _ _ e36).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h6 := each_ok _ _ _ h5 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e15).2 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 2 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 7))
  have y := land_bit (land_bit (hr _ _ e47).1 (hr _ _ e17).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c2 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p3 => force (r p3) fun r3 =>
    each (fun p6 => force (r p6) fun r6 =>
      each (fun p4 => force (r p4) fun r4 =>
        each (fun p1 => force (r p1) fun r1 =>
          each (fun p5 => force (r p5) fun r5 =>
            each (fun p2 => each (fun p0 => force (r p0) fun r0 =>
                Nat.ble (Nat.land (Nat.land r3 r0) (up G p6)) ones) n (Nat.land r4 (dn p1))) n (Nat.land (Nat.land (Nat.land r6 r5) (up G p1)) (dn p3))) n (Nat.land (Nat.land r1 (up G p4)) (dn p6))) n (Nat.land (Nat.land r3 r4) (dn p3))) n (Nat.land (Nat.land r6 (up G p3)) (dn p6))) n (Nat.land r3 (up G p3))) n A

theorem t2 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c2 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(1, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6), (4, 6), (0, 7), (3, 7)] := by
  intro v mono e
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e46 : R (v 4) (v 6) := e (4, 6) (by decide)
  have e07 : R (v 0) (v 7) := e (0, 7) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have top : v 7 < n := low _ _ e07
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c2 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 3 + 64) (Nat.le_add_left _ _) (all_bit (lt 3 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e36).1 (up_bit (mono 3 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e46).2 (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 6 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e13).2 (hr _ _ e14).2) (dn_bit (mono 1 3 (by decide) (by decide))))
  have h4 := each_ok _ _ _ h3 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e15).1 (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide)))) (dn_bit (mono 5 6 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e26).2 (hr _ _ e25).2) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide))))
  have h6 := each_ok _ _ _ h5 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).2 (dn_bit (mono 0 1 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 7))
  have y := land_bit (land_bit (hr _ _ e37).1 (hr _ _ e07).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c3 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p6 => force (r p6) fun r6 =>
          each (fun p4 => force (r p4) fun r4 =>
            each (fun p7 => each (fun p3 => force (r p3) fun r3 =>
                Nat.ble (Nat.land (Nat.land r2 r3) (dn p1)) ones) n (Nat.land (Nat.land r1 (up G p2)) (dn p4))) n (Nat.land (Nat.land r5 r4) (up G p6))) n (Nat.land (Nat.land r6 (up G p2)) (dn p5))) n (Nat.land (Nat.land r1 r2) (up G p5))) n (Nat.land (Nat.land r5 (up G p1)) (dn p5))) n (Nat.land r1 (up G p1))) n A

theorem t3 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c3 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 2), (0, 3), (1, 3), (1, 5), (2, 5), (1, 6), (2, 6), (4, 6), (4, 7), (5, 7)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e46 : R (v 4) (v 6) := e (4, 6) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have e57 : R (v 5) (v 7) := e (5, 7) (by decide)
  have top : v 7 < n := low _ _ e47
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c3 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e15).1 (up_bit (mono 1 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e25).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e26).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e46).2 (up_bit (mono 2 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e57).1 (hr _ _ e47).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h6 := each_ok _ _ _ h5 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e13).1 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 0))
  have y := land_bit (land_bit (hr _ _ e02).2 (hr _ _ e03).2) (dn_bit (mono 0 1 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c4 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p5 => force (r p5) fun r5 =>
          each (fun p3 => force (r p3) fun r3 =>
            each (fun p7 => force (r p7) fun r7 =>
              each (fun p6 => force (r p6) fun r6 =>
                Nat.ble (Nat.land (Nat.land (Nat.land r5 r6) (up G p0)) (dn p2)) ones) n (Nat.land (Nat.land (Nat.land r4 r7) (up G p5)) (dn p7))) n (Nat.land (Nat.land r2 r3) (up G p5))) n (Nat.land (Nat.land r0 (up G p2)) (dn p4))) n (Nat.land (Nat.land r0 r2) (up G p4))) n (Nat.land (Nat.land r4 (up G p0)) (dn p4))) n (Nat.land r0 (up G p0))) n A

theorem t4 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c4 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 5), (1, 6), (4, 6), (2, 7), (3, 7), (6, 7)] := by
  intro v mono e
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e46 : R (v 4) (v 6) := e (4, 6) (by decide)
  have e27 : R (v 2) (v 7) := e (2, 7) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e67 : R (v 6) (v 7) := e (6, 7) (by decide)
  have top : v 7 < n := low _ _ e27
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c4 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).1 (up_bit (mono 0 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).2 (up_bit (mono 0 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e05).1 (hr _ _ e25).1) (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e03).1 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e27).1 (hr _ _ e37).1) (up_bit (mono 5 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h6 := each_ok _ _ _ h5 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e46).1 (hr _ _ e67).2) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide)))) (dn_bit (mono 6 7 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 1))
  have y := land_bit (land_bit (land_bit (hr _ _ e15).2 (hr _ _ e16).2) (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 2 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c5 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p6 => force (r p6) fun r6 =>
          each (fun p3 => force (r p3) fun r3 =>
            each (fun p0 => each (fun p7 => force (r p7) fun r7 =>
                Nat.ble (Nat.land (Nat.land (Nat.land r1 r7) (up G p4)) (dn p6)) ones) n (Nat.land (Nat.land r2 r3) (up G p6))) n (Nat.land (Nat.land r4 r3) (dn p1))) n (Nat.land (Nat.land r6 (up G p2)) (dn p4))) n (Nat.land (Nat.land r1 r2) (up G p4))) n (Nat.land (Nat.land r4 (up G p1)) (dn p4))) n (Nat.land r1 (up G p1))) n A

theorem t5 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c5 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 3), (0, 4), (1, 4), (2, 4), (1, 5), (1, 6), (2, 6), (3, 6), (2, 7), (3, 7), (5, 7)] := by
  intro v mono e
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e27 : R (v 2) (v 7) := e (2, 7) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e57 : R (v 5) (v 7) := e (5, 7) (by decide)
  have top : v 7 < n := low _ _ e27
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c5 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e14).1 (up_bit (mono 1 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e26).1) (up_bit (mono 4 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e36).2 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e04).2 (hr _ _ e03).2) (dn_bit (mono 0 1 (by decide) (by decide))))
  have h6 := each_ok _ _ _ h5 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e27).1 (hr _ _ e37).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 5))
  have y := land_bit (land_bit (land_bit (hr _ _ e15).1 (hr _ _ e57).2) (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide)))) (dn_bit (mono 5 6 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c6 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p1 => force (r p1) fun r1 =>
        each (fun p5 => force (r p5) fun r5 =>
          each (fun p3 => force (r p3) fun r3 =>
            each (fun p7 => each (fun p6 => force (r p6) fun r6 =>
                Nat.ble (Nat.land (Nat.land (Nat.land r0 r6) (up G p1)) (dn p3)) ones) n (Nat.land (Nat.land (Nat.land r1 r3) (up G p5)) (dn p7))) n (Nat.land (Nat.land r4 r3) (up G p5))) n (Nat.land (Nat.land r5 (up G p1)) (dn p4))) n (Nat.land (Nat.land r0 r1) (up G p4))) n (Nat.land (Nat.land r4 (up G p0)) (dn p4))) n (Nat.land r0 (up G p0))) n A

theorem t6 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c6 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 2), (0, 4), (1, 4), (0, 5), (1, 5), (3, 5), (1, 6), (2, 6), (3, 6), (3, 7), (4, 7)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have top : v 7 < n := low _ _ e37
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c6 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e04).1 (up_bit (mono 0 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e14).2 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e05).1 (hr _ _ e15).1) (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e35).2 (up_bit (mono 1 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e47).1 (hr _ _ e37).1) (up_bit (mono 5 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h6 := each_ok _ _ _ h5 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e36).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide)))) (dn_bit (mono 6 7 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 2))
  have y := land_bit (land_bit (land_bit (hr _ _ e02).1 (hr _ _ e26).2) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c7 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p4 => force (r p4) fun r4 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p6 => force (r p6) fun r6 =>
          each (fun p3 => force (r p3) fun r3 =>
            each (fun p7 => force (r p7) fun r7 =>
              each (fun p5 => force (r p5) fun r5 =>
                Nat.ble (Nat.land (Nat.land r2 r5) (dn p1)) ones) n (Nat.land (Nat.land (Nat.land r1 r7) (up G p4)) (dn p6))) n (Nat.land (Nat.land r4 r3) (up G p6))) n (Nat.land (Nat.land r6 (up G p2)) (dn p4))) n (Nat.land (Nat.land r1 r2) (up G p4))) n (Nat.land (Nat.land r4 (up G p1)) (dn p4))) n (Nat.land r1 (up G p1))) n A

theorem t7 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c7 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 2), (1, 4), (2, 4), (0, 5), (1, 5), (1, 6), (2, 6), (3, 6), (3, 7), (4, 7), (5, 7)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e24 : R (v 2) (v 4) := e (2, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have e57 : R (v 5) (v 7) := e (5, 7) (by decide)
  have top : v 7 < n := low _ _ e37
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c7 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e14).1 (up_bit (mono 1 4 (by decide) (by decide)) (lt 4 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e24).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 4 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e26).1) (up_bit (mono 4 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e36).2 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e47).1 (hr _ _ e37).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h6 := each_ok _ _ _ h5 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e15).1 (hr _ _ e57).2) (up_bit (mono 4 5 (by decide) (by decide)) (lt 5 (by decide)))) (dn_bit (mono 5 6 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 0))
  have y := land_bit (land_bit (hr _ _ e02).2 (hr _ _ e05).2) (dn_bit (mono 0 1 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c8 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p6 => force (r p6) fun r6 =>
          each (fun p3 => force (r p3) fun r3 =>
            each (fun p7 => each (fun p4 => force (r p4) fun r4 =>
                Nat.ble (Nat.land (Nat.land r2 r4) (dn p1)) ones) n (Nat.land (Nat.land (Nat.land r1 r3) (up G p3)) (dn p5))) n (Nat.land (Nat.land r5 r3) (up G p6))) n (Nat.land (Nat.land r6 (up G p2)) (dn p5))) n (Nat.land (Nat.land r1 r2) (up G p5))) n (Nat.land (Nat.land r5 (up G p1)) (dn p5))) n (Nat.land r1 (up G p1))) n A

theorem t8 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c8 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 2), (0, 4), (1, 4), (3, 4), (1, 5), (2, 5), (1, 6), (2, 6), (3, 6), (3, 7), (5, 7)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e34 : R (v 3) (v 4) := e (3, 4) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e57 : R (v 5) (v 7) := e (5, 7) (by decide)
  have top : v 7 < n := low _ _ e37
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c8 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e15).1 (up_bit (mono 1 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e25).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e26).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e36).2 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e57).1 (hr _ _ e37).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h6 := each_ok _ _ _ h5 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e14).1 (hr _ _ e34).1) (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 0))
  have y := land_bit (land_bit (hr _ _ e02).2 (hr _ _ e04).2) (dn_bit (mono 0 1 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c9 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p3 => force (r p3) fun r3 =>
        each (fun p6 => force (r p6) fun r6 =>
          each (fun p4 => force (r p4) fun r4 =>
            each (fun p0 => force (r p0) fun r0 =>
              each (fun p2 => force (r p2) fun r2 =>
                Nat.ble (Nat.land (Nat.land r5 r2) (up G p6)) ones) n (Nat.land (Nat.land (Nat.land r6 r0) (up G p1)) (dn p3))) n (Nat.land (Nat.land r3 r4) (dn p1))) n (Nat.land (Nat.land r1 (up G p3)) (dn p5))) n (Nat.land (Nat.land r1 r3) (up G p5))) n (Nat.land (Nat.land r5 (up G p1)) (dn p5))) n (Nat.land r1 (up G p1))) n A

theorem t9 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c9 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 2), (0, 3), (0, 4), (1, 4), (1, 5), (3, 5), (1, 6), (2, 6), (3, 6), (2, 7), (5, 7)] := by
  intro v mono e
  have e02 : R (v 0) (v 2) := e (0, 2) (by decide)
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e14 : R (v 1) (v 4) := e (1, 4) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e36 : R (v 3) (v 6) := e (3, 6) (by decide)
  have e27 : R (v 2) (v 7) := e (2, 7) (by decide)
  have e57 : R (v 5) (v 7) := e (5, 7) (by decide)
  have top : v 7 < n := low _ _ e27
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c9 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e15).1 (up_bit (mono 1 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e35).2 (up_bit (mono 1 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e36).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e14).1 (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e03).2 (hr _ _ e04).2) (dn_bit (mono 0 1 (by decide) (by decide))))
  have h6 := each_ok _ _ _ h5 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e26).2 (hr _ _ e02).1) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 3 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 7))
  have y := land_bit (land_bit (hr _ _ e57).1 (hr _ _ e27).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c10 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p2 => force (r p2) fun r2 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p3 => force (r p3) fun r3 =>
        each (fun p7 => force (r p7) fun r7 =>
          each (fun p4 => force (r p4) fun r4 =>
            each (fun p0 => force (r p0) fun r0 =>
              each (fun p1 => force (r p1) fun r1 =>
                Nat.ble (Nat.land (Nat.land (Nat.land r2 r1) (up G p5)) (dn p7)) ones) n (Nat.land (Nat.land (Nat.land r3 r0) (up G p0)) (dn p2))) n (Nat.land (Nat.land r5 r4) (dn p2))) n (Nat.land (Nat.land r7 (up G p3)) (dn p5))) n (Nat.land (Nat.land r2 r3) (up G p5))) n (Nat.land (Nat.land r5 (up G p2)) (dn p5))) n (Nat.land r2 (up G p2))) n A

theorem t10 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c10 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 1), (1, 3), (0, 4), (0, 5), (2, 5), (3, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 7)] := by
  intro v mono e
  have e01 : R (v 0) (v 1) := e (0, 1) (by decide)
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e35 : R (v 3) (v 5) := e (3, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e27 : R (v 2) (v 7) := e (2, 7) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have top : v 7 < n := low _ _ e27
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c10 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 2 + 64) (Nat.le_add_left _ _) (all_bit (lt 2 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e25).1 (up_bit (mono 2 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 3 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e35).2 (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e27).1 (hr _ _ e37).1) (up_bit (mono 5 7 (by decide) (by decide)) (lt 7 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e47).2 (up_bit (mono 3 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e05).2 (hr _ _ e04).2) (dn_bit (mono 0 2 (by decide) (by decide))))
  have h6 := each_ok _ _ _ h5 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (land_bit (hr _ _ e13).2 (hr _ _ e01).1) (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide)))) (dn_bit (mono 1 2 (by decide) (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 6))
  have y := land_bit (land_bit (land_bit (hr _ _ e26).1 (hr _ _ e16).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide)))) (dn_bit (mono 6 7 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c11 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p1 => force (r p1) fun r1 =>
    each (fun p5 => force (r p5) fun r5 =>
      each (fun p2 => force (r p2) fun r2 =>
        each (fun p6 => force (r p6) fun r6 =>
          each (fun p4 => force (r p4) fun r4 =>
            each (fun p0 => force (r p0) fun r0 =>
              each (fun p7 => force (r p7) fun r7 =>
                Nat.ble (Nat.land (Nat.land (Nat.land (Nat.land r1 r0) r7) (up G p2)) (dn p4)) ones) n (Nat.land (Nat.land r2 r4) (up G p6))) n (Nat.land (Nat.land r5 r4) (dn p1))) n (Nat.land (Nat.land r6 (up G p2)) (dn p5))) n (Nat.land (Nat.land r1 r2) (up G p5))) n (Nat.land (Nat.land r5 (up G p1)) (dn p5))) n (Nat.land r1 (up G p1))) n A

theorem t11 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c11 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 8 [(0, 3), (1, 3), (0, 4), (0, 5), (1, 5), (2, 5), (1, 6), (2, 6), (4, 6), (2, 7), (3, 7), (4, 7)] := by
  intro v mono e
  have e03 : R (v 0) (v 3) := e (0, 3) (by decide)
  have e13 : R (v 1) (v 3) := e (1, 3) (by decide)
  have e04 : R (v 0) (v 4) := e (0, 4) (by decide)
  have e05 : R (v 0) (v 5) := e (0, 5) (by decide)
  have e15 : R (v 1) (v 5) := e (1, 5) (by decide)
  have e25 : R (v 2) (v 5) := e (2, 5) (by decide)
  have e16 : R (v 1) (v 6) := e (1, 6) (by decide)
  have e26 : R (v 2) (v 6) := e (2, 6) (by decide)
  have e46 : R (v 4) (v 6) := e (4, 6) (by decide)
  have e27 : R (v 2) (v 7) := e (2, 7) (by decide)
  have e37 : R (v 3) (v 7) := e (3, 7) (by decide)
  have e47 : R (v 4) (v 7) := e (4, 7) (by decide)
  have top : v 7 < n := low _ _ e27
  have lt : ∀ i, i < 8 → v i < n := by
    intro i hi
    rcases Nat.lt_or_ge i 7 with h | h
    · exact (mono i 7 h (by decide)).trans top
    · rw [show i = 7 by omega]
      exact top
  unfold c11 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 1 + 64) (Nat.le_add_left _ _) (all_bit (lt 1 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 5 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e15).1 (up_bit (mono 1 5 (by decide) (by decide)) (lt 5 (by decide))))
  have h2 := each_ok _ _ _ h1 (v 2 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e25).2 (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))) (dn_bit (mono 2 5 (by decide) (by decide))))
  have h3 := each_ok _ _ _ h2 (v 6 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e16).1 (hr _ _ e26).1) (up_bit (mono 5 6 (by decide) (by decide)) (lt 6 (by decide))))
  have h4 := each_ok _ _ _ h3 (v 4 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e46).2 (up_bit (mono 2 4 (by decide) (by decide)) (lt 4 (by decide)))) (dn_bit (mono 4 5 (by decide) (by decide))))
  have h5 := each_ok _ _ _ h4 (v 0 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e05).2 (hr _ _ e04).2) (dn_bit (mono 0 1 (by decide) (by decide))))
  have h6 := each_ok _ _ _ h5 (v 7 + 64) (Nat.le_add_left _ _) (land_bit (land_bit (hr _ _ e27).1 (hr _ _ e47).1) (up_bit (mono 6 7 (by decide) (by decide)) (lt 7 (by decide))))
  have z := empty_of h6 (Nat.le_add_left 64 (v 3))
  have y := land_bit (land_bit (land_bit (land_bit (hr _ _ e13).1 (hr _ _ e03).1) (hr _ _ e37).2) (up_bit (mono 2 3 (by decide) (by decide)) (lt 3 (by decide)))) (dn_bit (mono 3 4 (by decide) (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def c12 (r : ℕ → ℕ) (G A n : ℕ) : Bool :=
  each (fun p0 => force (r p0) fun r0 =>
    each (fun p1 => force (r p1) fun r1 =>
      Nat.ble (Nat.land (Nat.land r0 r1) (up G p1)) ones) n (Nat.land r0 (up G p0))) n A

theorem t12 {r : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} (hr : Rows r R) (low : ∀ u v, R u v → v < n)
    (ok : c12 r (2 ^ (n + 64) + ones) (2 ^ (n + 64) - 1) n = true) : Avoid R 3 [(0, 1), (0, 2), (1, 2)] := by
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
  unfold c12 at ok
  simp only [force_eq] at ok
  have h0 := each_ok _ _ _ ok (v 0 + 64) (Nat.le_add_left _ _) (all_bit (lt 0 (by decide)))
  have h1 := each_ok _ _ _ h0 (v 1 + 64) (Nat.le_add_left _ _) (land_bit (hr _ _ e01).1 (up_bit (mono 0 1 (by decide) (by decide)) (lt 1 (by decide))))
  have z := empty_of h1 (Nat.le_add_left 64 (v 2))
  have y := land_bit (land_bit (hr _ _ e02).1 (hr _ _ e12).1) (up_bit (mono 1 2 (by decide) (by decide)) (lt 2 (by decide)))
  rw [z] at y
  exact Bool.noConfusion y

def pats : List (ℕ × List (ℕ × ℕ)) := [(8, [(0, 3), (1, 4), (1, 5), (2, 5), (3, 5), (0, 6), (2, 6), (2, 7), (3, 7), (4, 7)]),
  (8, [(0, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 5), (2, 6), (3, 6), (1, 7), (4, 7)]),
  (8, [(1, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6), (4, 6), (0, 7), (3, 7)]),
  (8, [(0, 2), (0, 3), (1, 3), (1, 5), (2, 5), (1, 6), (2, 6), (4, 6), (4, 7), (5, 7)]),
  (8, [(0, 3), (0, 4), (2, 4), (0, 5), (1, 5), (2, 5), (1, 6), (4, 6), (2, 7), (3, 7), (6, 7)]),
  (8, [(0, 3), (0, 4), (1, 4), (2, 4), (1, 5), (1, 6), (2, 6), (3, 6), (2, 7), (3, 7), (5, 7)]),
  (8, [(0, 2), (0, 4), (1, 4), (0, 5), (1, 5), (3, 5), (1, 6), (2, 6), (3, 6), (3, 7), (4, 7)]),
  (8, [(0, 2), (1, 4), (2, 4), (0, 5), (1, 5), (1, 6), (2, 6), (3, 6), (3, 7), (4, 7), (5, 7)]),
  (8, [(0, 2), (0, 4), (1, 4), (3, 4), (1, 5), (2, 5), (1, 6), (2, 6), (3, 6), (3, 7), (5, 7)]),
  (8, [(0, 2), (0, 3), (0, 4), (1, 4), (1, 5), (3, 5), (1, 6), (2, 6), (3, 6), (2, 7), (5, 7)]),
  (8, [(0, 1), (1, 3), (0, 4), (0, 5), (2, 5), (3, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 7)]),
  (8, [(0, 3), (1, 3), (0, 4), (0, 5), (1, 5), (2, 5), (1, 6), (2, 6), (4, 6), (2, 7), (3, 7), (4, 7)]),
  (3, [(0, 1), (0, 2), (1, 2)])]

/-- One search for all patterns. -/
def clean (r : ℕ → ℕ) (G A n : ℕ) : Bool := andK (c0 r G A n) ( andK (c1 r G A n) ( andK (c2 r G A n) ( andK (c3 r G A n) ( andK (c4 r G A n) ( andK (c5 r G A n) ( andK (c6 r G A n) ( andK (c7 r G A n) ( andK (c8 r G A n) ( andK (c9 r G A n) ( andK (c10 r G A n) ( andK (c11 r G A n) (c12 r G A n))))))))))))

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
  obtain ⟨k8, ok⟩ := split ok
  obtain ⟨k9, ok⟩ := split ok
  obtain ⟨k10, ok⟩ := split ok
  obtain ⟨k11, ok⟩ := split ok
  unfold pats
  exact List.forall_mem_cons.mpr ⟨t0 hr low k0, List.forall_mem_cons.mpr ⟨t1 hr low k1, List.forall_mem_cons.mpr ⟨t2 hr low k2, List.forall_mem_cons.mpr ⟨t3 hr low k3, List.forall_mem_cons.mpr ⟨t4 hr low k4, List.forall_mem_cons.mpr ⟨t5 hr low k5, List.forall_mem_cons.mpr ⟨t6 hr low k6, List.forall_mem_cons.mpr ⟨t7 hr low k7, List.forall_mem_cons.mpr ⟨t8 hr low k8, List.forall_mem_cons.mpr ⟨t9 hr low k9, List.forall_mem_cons.mpr ⟨t10 hr low k10, List.forall_mem_cons.mpr ⟨t11 hr low k11, List.forall_mem_cons.mpr ⟨t12 hr low ok, fun _ h => by cases h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Where a listed set comes from: the set, the pattern number, the blocks. -/
def pairs : List ((ℕ × ℕ) × (ℕ × List ℕ)) := [((2019035409715036160, 128), (0, [0, 1, 2, 3, 4, 5, 6, 7])), ((1300422110476238848, 128), (1, [0, 1, 2, 3, 4, 5, 6, 7])), ((656406255677472768, 128), (2, [0, 1, 2, 3, 4, 5, 6, 7])), ((3464963560428339200, 128), (3, [0, 1, 2, 3, 4, 5, 6, 7])), ((5481451414536323072, 128), (4, [0, 1, 2, 3, 4, 5, 6, 7])), ((3174477016447582208, 128), (5, [0, 1, 2, 3, 4, 5, 6, 7])), ((1733335014097092608, 128), (6, [0, 1, 2, 3, 4, 5, 6, 7])), ((4039169240102666240, 128), (7, [0, 1, 2, 3, 4, 5, 6, 7])), ((2886251055505539072, 128), (8, [0, 1, 2, 3, 4, 5, 6, 7])), ((2598025043057377280, 128), (9, [0, 1, 2, 3, 4, 5, 6, 7])), ((2019315780901929216, 128), (10, [0, 1, 2, 3, 4, 5, 6, 7])), ((2023812783476310016, 128), (11, [0, 1, 2, 3, 4, 5, 6, 7]))]

theorem hits_eq : hits = pairs.map Prod.fst := by decide +kernel
theorem listed : (pairs.all fun z => fits pats z.1 z.2) = true := by decide +kernel

theorem good : ∀ h ∈ hits, ∃ x : ℕ × List ℕ, fits pats h x = true := by
  intro h hh
  rw [hits_eq] at hh
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
  exact ⟨z.2, List.all_eq_true.mp listed z hz⟩

/-- `R(8, a + 6) ≥ 21 n + 1` from an ordered base that contains none of the patterns and at most `a` pairwise unjoined points. -/
theorem bound {q n a w W T G A v V B B' P O O' N : ℕ} {S : ℕ → ℕ → Bool} (hq : 0 < q) (hqn : q ≤ n) (ha : 5 ≤ a)
    (tab : joinTable q S n w W T = true) (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1)
    (red : clean (SixKernel.look w W T) G A n = true) (far : farTables q S n v V B B' P O O' = true)
    (few : TagKernel.go (SixKernel.look v V B) (SixKernel.look v V B') N a P = true) :
    21 * n + 1 ≤ classicalRamseyNumber 8 (a + 6) :=
  have none := avoid (rows_of q S n tab) (fun _ _ h => h.2.1) hG hA red
  PatKernel.bound q S hq ha (blue_of q S far hqn few) (no_clique q S n (by decide)
    (tri_of q S n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [pats]))) (done_of q S n good none) walk_ends)

#print axioms bound

end SqPack.T13.Opus.Pat8
