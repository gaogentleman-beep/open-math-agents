import FormalConjectures.ErdosProblems.«1136»

-- Original proof by @Genbox (PR #23).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/50a023aefd33d1efb78a07a46be92390783ee132/proofs/Erdos1136.erdos_1136.variants.multiples_of_three.lean
-- Credit: @gaogentleman-beep
-- Shortened by using convergence of the ceiling ratio directly.
-- Tripling maps the indices below ⌈n/3⌉ bijectively to the multiples of 3 below n.
open Set Nat

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  refine ⟨fun a ha b hb k h ↦
    (by decide : ¬ 3 ∣ 2) (prime_three.dvd_of_dvd_pow (h ▸ dvd_add ha hb)),
    ((tendsto_nat_ceil_mul_div_atTop (by simp)).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_⟩
  simp [partialDensity]
  congr
  rw [← ncard_Iio ⌈_⌉₊]
  apply ncard_congr (fun a _ ↦ 3 * a) <;>
    simp [lt_ceil, lt_inv_mul_iff₀, dvd_def] <;> norm_cast <;> grind
