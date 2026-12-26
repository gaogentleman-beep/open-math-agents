import FormalConjectures.WrittenOnTheWallII.Test

/-!
# Girth of the Petersen graph

Bounded closed walks witness a cycle of length at most five and exclude
all shorter cycles. A shortest cycle must therefore have length five.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.Test.petersen_girth.lean
-- Credit: @gaogentleman-beep (shortening)

open SimpleGraph Walk

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.petersen_girth := by
  let W n a := {w : petersenGraph.Walk a a // w.length < n}
  have ⟨⟨a, p, h⟩, u⟩ : (∃ a, ∃ p : W 6 a, p.1.IsCycle) ∧
      ∀ a, ∀ p : W 5 a, ¬p.1.IsCycle := by
    simp_rw [W, isCycle_def, isTrail_def]
    constructor <;> decide +kernel
  have ⟨b, q, g, e⟩ := exists_girth_eq_length.2 (· _ h)
  exact Nat.eq_of_lt_succ_of_not_lt (h.girth_le_length.trans_lt p.2)
    λ l ↦ u b ⟨q, e ▸ l⟩ g
