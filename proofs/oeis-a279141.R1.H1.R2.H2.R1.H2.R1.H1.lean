import OMAReductions.R_oeis_a279141_R1_H1_R2_H2_R1_H2_R1

-- Credit: @gaogentleman-beep
-- Packed-grid idea and index from @Polymath45, team note #3164210.
-- Source: https://lefttosolve.com/p/oeis-a279141.R1.H1.R2.H2.R1.H2.R1.H1
-- This checks every column in the interval, without needing the parity assumption.

namespace OMA.P_oeis_a279141_R1_H1_R2_H2_R1_H2_R1_H1

open OMA.S_oeis_a279141

private def pos (i j : ℤ) : ℕ := (280000 + i + 900 * j).toNat

private def tick (z : ℕ) : ℕ :=
  let e := z >>> 1
  let w := z <<< 1
  let n := z >>> 900
  let s := z <<< 900
  (((1 <<< 560000) - 1) ^^^ (z ||| e ||| w ||| n ||| s)) |||
    (z &&& (e ^^^ w ^^^ n ^^^ s))

private def plane : ℕ → ℕ
  | 0 => 1 <<< 280000
  | t + 1 => tick (plane t)

private lemma seed (w i : ℕ) :
    ((1 : ℕ) <<< w).testBit i = decide (w = i) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma truth (c e w n s : Bool) :
    ((true ^^ (c || e || w || n || s)) || (c && (e ^^ w ^^ n ^^ s))) =
      (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

private lemma tick_bit (z b : ℕ) (lo : 900 ≤ b) (hi : b < 560000) :
    (tick z).testBit b =
      (137 : ℕ).testBit ((z.testBit b).toNat + 2 * ((z.testBit (1+b)).toNat +
        (z.testBit (b-1)).toNat + (z.testBit (900+b)).toNat + (z.testBit (b-900)).toNat)) := by
  have h : 1 ≤ b := by omega
  simp only [tick, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.shiftLeft_eq 1 560000, one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, decide_eq_true lo, decide_eq_true h,
    Bool.true_and]
  exact truth _ _ _ _ _

-- The trusted rectangle loses one cell at each edge per step.  This also
-- excludes wrapping across row boundaries and dependence on unused bits.
private lemma correct (t : ℕ) (i j : ℤ)
    (lx : (t : ℤ) - 302 ≤ i) (ux : i + t ≤ 587)
    (ly : (t : ℤ) - 298 ≤ j) (uy : j + t ≤ 306) :
    (plane t).testBit (pos i j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero =>
    have eq : 280000 = pos i j ↔ i = 0 ∧ j = 0 := by unfold pos; omega
    rw [plane, seed, cell]
    simp only [eq]
  | succ t ih =>
    rw [plane, tick_bit _ _ (by unfold pos; omega) (by unfold pos; omega), cell]
    rw [show 1 + pos i j = pos (i+1) j by unfold pos; omega,
        show pos i j - 1 = pos (i-1) j by unfold pos; omega,
        show 900 + pos i j = pos i (j+1) by unfold pos; omega,
        show pos i j - 900 = pos i (j-1) by unfold pos; omega]
    simp only [ih i j (by omega) (by omega) (by omega) (by omega),
      ih (i+1) j (by omega) (by omega) (by omega) (by omega),
      ih (i-1) j (by omega) (by omega) (by omega) (by omega),
      ih i (j+1) (by omega) (by omega) (by omega) (by omega),
      ih i (j-1) (by omega) (by omega) (by omega) (by omega)]

-- At y = 4 the row starts at bit 283600.  Keep precisely x = 0, …, t−15.
private def row (t z : ℕ) : ℕ := (z >>> 283600) % (1 <<< (t - 14))

-- Compare the two grids on that segment before advancing by a single step.
private def check : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, t, z =>
    let a := tick z
    (row t (tick a) == row t z) && check k (t+1) a

private lemma check_sound (k t : ℕ) (ok : check k t (plane t) = true)
    (u : ℕ) (lo : t ≤ u) (hi : u < t+k) :
    row u (plane (u+2)) = row u (plane u) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [check, Bool.and_eq_true, beq_iff_eq] at ok
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact ok.1
    · exact ih (t+1) ok.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma verified : check 276 25 (plane 25) = true := by rfl

theorem finite_period (t x : ℕ) (hi : t ≤ 300) (lo : 25 ≤ t) (hx : x + 15 ≤ t) :
    cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4 := by
  have h := congrArg (fun a : ℕ => a.testBit x) (check_sound 276 25 verified t lo (by omega))
  have hb : x < t - 14 := by omega
  have hp : 283600 + x = pos (x : ℤ) 4 := by unfold pos; omega
  simp only [row, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
    Nat.testBit_shiftRight, hp] at h
  rwa [correct (t + 2) x 4 (by omega) (by omega) (by omega) (by omega),
    correct t x 4 (by omega) (by omega) (by omega) (by omega)] at h

end OMA.P_oeis_a279141_R1_H1_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R2_H2_R1_H2_R1.H1 :=
  fun t x hi lo _ hx => OMA.P_oeis_a279141_R1_H1_R2_H2_R1_H2_R1_H1.finite_period t x hi lo hx
