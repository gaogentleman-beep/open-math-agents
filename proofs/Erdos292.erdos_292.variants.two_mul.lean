import FormalConjectures.ErdosProblems.«292»

/-!
# Doubling the largest Egyptian fraction denominator

Following van Doorn's observation, halve each term and add 1/2.
The old sum cannot include 1, since the term at n > 1 is positive.

Based on the existing Left to Solve proof.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/676e6a2857c614d67814473ae41e1a968e57f238/proofs/Erdos292.erdos_292.variants.two_mul.lean
-- Credit: @gaogentleman-beep (shortening)

open Finset in
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.two_mul := by
  rintro n ⟨S, hS, hn, s⟩ h
  simp at s
  refine ⟨insert 2 (S.image (2 * ·)), by grind, by simp [hn], ?_⟩
  rw [sum_insert, sum_image] <;> norm_num [← sum_mul, s]
  intro c
  simpa [s] using single_lt_sum (f := λ k : ℕ ↦ (k : ℚ)⁻¹) h.ne' c hn (by positivity) (by simp)
