import FormalConjectures.OpenQuantumProblems.«23»

/-! Normalize the real polynomial before evaluating the powers of the amplitudes.
Original proof by @iskan-ai with prior shortenings by @jacklarmer, @suii00, and @AlfredMelson. -/
-- Credit: @gaogentleman-beep (shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OpenQuantumProblem23.qubitSICFamily_pairwise.lean

open OpenQuantumProblem23 Real

theorem OMA.solution : type_of% @OpenQuantumProblem23.qubitSICFamily_pairwise := by
  intro i j h
  fin_cases i, j <;>
    simp_all [overlapSq, qubitSICFamily, vec2, Complex.normSq_apply, sq, ω, sicOverlapSq,
      tetraA, tetraB, div_eq_mul_inv] <;>
    ring_nf <;> norm_num [sqrt_eq_rpow, ← rpow_mul_natCast]
