import OMAReductions.R_mo_93972_R1_H2_R1

-- Step mo-93972.R1.H2.R1.H1
-- Credit: @gaogentleman-beep
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385827
-- The private predicates of the reduction by @bigdegenenergy are restated below.

/- The failed row has exactly four cells of the pivot's color. If no other
row blocks the toggle, toggling makes every row safe. A swap with an
opposite cell in the same block restores balance, so it must break some
row containing that other cell. Transversality excludes the original row. -/

namespace RowRepair
open Finset

abbrev Cell (ℓ : ℕ) := Fin ℓ × Fin 8

def Balanced {ℓ : ℕ} (A : Finset (Cell ℓ)) : Prop :=
  ∀ b, (A.filter (fun p => p.1 = b)).card = 4

def Safe {ℓ : ℕ} (T A : Finset (Cell ℓ)) : Prop :=
  (T ∩ A).card ≤ 3 ∨ (T \ A).card ≤ 3

def Solvable {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ)) : Prop :=
  ∃ A, Balanced A ∧ ∀ j, Safe (S j) A

def Transversal {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ)) : Prop :=
  ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y

def Exchange {ℓ : ℕ} (A : Finset (Cell ℓ)) (p q : Cell ℓ) : Finset (Cell ℓ) :=
  A.map (Equiv.swap p q).toEmbedding

def Toggle {ℓ : ℕ} (A : Finset (Cell ℓ)) (p : Cell ℓ) : Finset (Cell ℓ) :=
  if p ∈ A then A.erase p else insert p A

def Repair {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ))
    (i : ι) (p : Cell ℓ) (A : Finset (Cell ℓ)) : Prop :=
  Balanced A ∧ Safe ((S i).erase p) A ∧ ∀ j, j ≠ i → Safe (S j) A

def Pivotal {ℓ : ℕ} {ι : Type} (S : ι → Finset (Cell ℓ))
    (i : ι) (p : Cell ℓ) (A : Finset (Cell ℓ)) : Prop :=
  Repair S i p A ∧
  ((p ∈ A ∧ (S i ∩ A).card = 4) ∨ (p ∉ A ∧ (S i \ A).card = 4)) ∧
  ((∃ j, j ≠ i ∧ p ∈ S j ∧ ¬ Safe (S j) (Toggle A p)) ∨
   ∀ q, q.1 = p.1 → (q ∈ A ↔ p ∉ A) →
     ∃ j, j ≠ i ∧ q ∈ S j ∧ ¬ Safe (S j) (Exchange A p q))

variable {ℓ : ℕ} {ι : Type} {S : ι → Finset (Cell ℓ)} {i : ι} {p q : Cell ℓ}
  {T A B : Finset (Cell ℓ)}

theorem balance (h : Balanced A) (hq : q.1 = p.1) : Balanced (Exchange A p q) := by
  intro b
  have row (x : Cell ℓ) : ((Equiv.swap p q).toEmbedding x).1 = x.1 := by
    change (Equiv.swap p q x).1 = x.1
    by_cases hp : x = p
    · subst x
      rw [Equiv.swap_apply_left, hq]
    by_cases hx : x = q
    · subst x
      rw [Equiv.swap_apply_right, hq]
    rw [Equiv.swap_apply_of_ne_of_ne hp hx]
  have eq : (Exchange A p q).filter (fun x => x.1 = b) =
      (A.filter (fun x => x.1 = b)).map (Equiv.swap p q).toEmbedding := by
    unfold Exchange
    ext y
    constructor
    · intro hy
      obtain ⟨hm, hb⟩ := mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hm
      exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, (row x).symm.trans hb⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨ha, hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_map.mpr ⟨x, ha, rfl⟩, (row x).trans hb⟩
  rw [eq, card_map]
  exact h b

theorem exchange_mem (opp : q ∈ A ↔ p ∉ A) {x : Cell ℓ} (hx : x ≠ q) :
    x ∈ Exchange A p q ↔ x ∈ Toggle A p := by
  have pull (y : Cell ℓ) (hy : Equiv.swap p q y = x) :
      x ∈ Exchange A p q ↔ y ∈ A := by
    unfold Exchange
    constructor
    · intro h
      obtain ⟨z, hz, he⟩ := mem_map.mp h
      have e : z = y := (Equiv.swap p q).injective (he.trans hy.symm)
      exact e ▸ hz
    · intro h
      exact mem_map.mpr ⟨y, h, hy⟩
  by_cases h : x = p
  · rw [pull q ((Equiv.swap_apply_right p q).trans h.symm), opp, h]
    by_cases hp : p ∈ A <;> simp [Toggle, hp]
  · rw [pull x (Equiv.swap_apply_of_ne_of_ne h hx)]
    by_cases hp : p ∈ A <;> simp [Toggle, hp, h]

theorem exact_four (hp : p ∈ T) (hs : Safe (T.erase p) A) (hn : ¬ Safe T A) :
    (p ∈ A ∧ (T ∩ A).card = 4) ∨ (p ∉ A ∧ (T \ A).card = 4) := by
  have hi : T.erase p ∩ A = (T ∩ A).erase p := by
    ext x
    simp only [mem_inter, mem_erase, and_assoc]
  have hd : T.erase p \ A = (T \ A).erase p := by
    ext x
    simp only [mem_sdiff, mem_erase, and_assoc]
  unfold Safe at hs hn
  rw [hi, hd] at hs
  by_cases ha : p ∈ A
  · refine .inl ⟨ha, ?_⟩
    have hout : p ∉ T \ A := fun h => (mem_sdiff.mp h).2 ha
    rw [card_erase_of_mem (mem_inter.mpr ⟨hp, ha⟩), erase_eq_of_notMem hout] at hs
    omega
  · refine .inr ⟨ha, ?_⟩
    have hout : p ∉ T ∩ A := fun h => ha (mem_inter.mp h).2
    rw [erase_eq_of_notMem hout, card_erase_of_mem (mem_sdiff.mpr ⟨hp, ha⟩)] at hs
    omega

theorem toggle_safe (hp : p ∈ T)
    (hf : (p ∈ A ∧ (T ∩ A).card = 4) ∨ (p ∉ A ∧ (T \ A).card = 4)) :
    Safe T (Toggle A p) := by
  rcases hf with ⟨ha, h4⟩ | ⟨ha, h4⟩
  · left
    have eq : T ∩ A.erase p = (T ∩ A).erase p := by
      ext x
      simp only [mem_inter, mem_erase]
      tauto
    rw [Toggle, if_pos ha, eq, card_erase_of_mem (mem_inter.mpr ⟨hp, ha⟩), h4]
  · right
    have eq : T \ insert p A = (T \ A).erase p := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    rw [Toggle, if_neg ha, eq, card_erase_of_mem (mem_sdiff.mpr ⟨hp, ha⟩), h4]

theorem safe_congr (h : ∀ x ∈ T, x ∈ A ↔ x ∈ B) : Safe T A ↔ Safe T B := by
  have hi : T ∩ A = T ∩ B := by
    ext x
    by_cases hx : x ∈ T
    · simp only [mem_inter, h x hx]
    · simp [hx]
  have hd : T \ A = T \ B := by
    ext x
    by_cases hx : x ∈ T
    · simp only [mem_sdiff, h x hx]
    · simp [hx]
  unfold Safe
  rw [hi, hd]

theorem safe_away (h : p ∉ T) : Safe T (Toggle A p) ↔ Safe T A := by
  apply safe_congr
  intro x hx
  have hxp : x ≠ p := by
    intro he
    exact h (he ▸ hx)
  by_cases hp : p ∈ A <;> simp [Toggle, hp, hxp]

theorem obstruct (tr : Transversal S) (hp : p ∈ S i)
    (hr : Repair S i p A) (bad : ¬ Solvable S) : Pivotal S i p A := by
  classical
  have fail : ¬ Safe (S i) A := by
    intro ok
    refine bad ⟨A, hr.1, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      exact ok
    · exact hr.2.2 j hj
  have four := exact_four hp hr.2.1 fail
  refine ⟨hr, four, ?_⟩
  by_cases blocked : ∃ j, j ≠ i ∧ p ∈ S j ∧ ¬ Safe (S j) (Toggle A p)
  · exact Or.inl blocked
  have good (j : ι) : Safe (S j) (Toggle A p) := by
    by_cases hj : j = i
    · subst j
      exact toggle_safe hp four
    by_cases h : p ∈ S j
    · by_contra hn
      exact blocked ⟨j, hj, h, hn⟩
    · exact (safe_away h).mpr (hr.2.2 j hj)
  right
  intro q hq opp
  have away : q ∉ S i := by
    intro mem
    have e := tr i q mem p hp hq
    subst q
    by_cases h : p ∈ A
    · exact (opp.mp h) h
    · exact h (opp.mpr h)
  by_contra noBlock
  refine bad ⟨Exchange A p q, balance hr.1 hq, ?_⟩
  intro j
  by_cases mem : q ∈ S j
  · have hj : j ≠ i := by
      intro e
      subst j
      exact away mem
    by_contra hn
    exact noBlock ⟨j, hj, mem, hn⟩
  · have agree : ∀ x ∈ S j, x ∈ Exchange A p q ↔ x ∈ Toggle A p := by
      intro x hx
      exact exchange_mem opp (fun e => mem (e ▸ hx))
    exact (safe_congr agree).mpr (good j)

end RowRepair

theorem OMA.solution : OMA.R_mo_93972_R1_H2_R1.H1 := by
  intro ℓ ι S tr i p A hp hr bad
  exact RowRepair.obstruct (S := S) (i := i) (p := p) (A := A) tr hp hr bad
