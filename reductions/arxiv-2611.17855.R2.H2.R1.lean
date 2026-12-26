import OMAReductions.R_arxiv_2611_17855_R2

/-!
# A fourfold entry in order six and a regular graph of unused pairs

Source: Adriaensen, Bamberg and Williford, arXiv:2611.17855, Conjecture 2.15.
We work with the punctured family in the full-support branch of reduction R2.

The sign argument rules out order five. In order six, double counting the
entries of multiplicity two forces a fourfold entry. This permits fixing the
first column and the identity simultaneously before any finite search.

For larger orders, fix a letter i. The d permutations fixing i exclude d
off-diagonal choices in each row and column away from i. Every other
permutation must use exactly n-3-d edges of the remaining regular graph.
In degree one this gives a forbidden matching, and otherwise counting
edge multiplicities supplies the extra constraints in the last branch.
-/

-- Credit: @gaogentleman-beep

namespace OMA.R_arxiv_2611_17855_R2_H2_R1

open Finset OMA.S_arxiv_2611_17855
open scoped Classical

/-- A finite search on six letters with a distinguished column of multiplicity four. -/
def H1 : Prop := ∀ B : Finset (Equiv.Perm (Fin 6)), B.card = 12 →
    IsIndexOneArray B → 1 ∈ B → (B.filter fun σ => σ 0 = 0).card = 4 →
    (∀ σ ∈ B, σ ≠ 1 → ∃! i, σ i = i) → False

/-- At saturation all permutations avoid the same matching away from i. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    A.card = (n^2 + 8)/4 → IsIndexOneArray A →
    (∀ σ ∈ A, ∃! i, σ i = i) → (∀ j, ∃ σ ∈ A, σ j = j) →
    (∀ j, (A.filter fun σ => σ j = j).card + 3 ≤ n) →
    ∀ i, (A.filter fun σ => σ i = i).card + 3 = n →
    ∀ f : Equiv.Perm (Fin n), f i = i → (∀ x, x ≠ i → f x ≠ x) →
    (∀ σ ∈ A, ∀ x, x ≠ i → σ x ≠ f x) → False

/-- Below saturation each fixed class gives a regular bipartite graph with a
prescribed number of hits per outside permutation and a heavy edge. -/
def H3 : Prop := ∀ n : ℕ, 7 ≤ n → ∀ A : Finset (Equiv.Perm (Fin n)),
    A.card = (n^2 + 8)/4 → IsIndexOneArray A →
    (∀ σ ∈ A, ∃! i, σ i = i) → (∀ j, ∃ σ ∈ A, σ j = j) →
    (∃ i, n < 4 * (A.filter fun σ => σ i = i).card) →
    (∀ i, (A.filter fun σ => σ i = i).card + 4 ≤ n) →
    (∀ i : Fin n,
      let d := (A.filter fun σ => σ i = i).card
      let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
      let E := (univ : Finset (Fin n × Fin n)).filter fun z => hole z.1 z.2
      (∀ x, x ≠ i → (univ.filter fun y => hole x y).card + d + 2 = n) ∧
      (∀ y, y ≠ i → (univ.filter fun x => hole x y).card + d + 2 = n) ∧
      (∀ τ ∈ A, τ i ≠ i → (univ.filter fun x => hole x (τ x)).card + d + 3 = n) ∧
      E.card = (n - 1) * (n - 2 - d) ∧
      (∑ z ∈ E, (A.filter fun σ => σ z.1 = z.2).card) = (A.card - d) * (n - 3 - d) ∧
      ∃ x y, hole x y ∧ (A.card - d) * (n - 3 - d) ≤
        (n - 1) * (n - 2 - d) * (A.filter fun σ => σ x = y).card) → False

namespace Five

open Equiv.Perm

/-- An even permutation on five letters with one fixed point is an involution.
Otherwise removing one moved letter leaves a three-cycle of odd sign. -/
lemma involution {p : Equiv.Perm (Fin 5)} (even : sign p = 1)
    (fixed : ∃! i, p i = i) : p⁻¹ = p := by
  have nfix : (univ.filter (fun i => p i = i)).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    simpa using fixed
  have moved : p.support.card = 4 := by
    have total := card_filter_add_card_filter_not (s := univ) (fun i => p i = i)
    rw [nfix, card_univ, Fintype.card_fin] at total
    change 1 + p.support.card = 5 at total
    omega
  ext x : 1
  change p.symm x = p x
  rw [Equiv.symm_apply_eq]
  by_contra h
  have hx : p x ≠ x := fun e => h (by rw [e, e])
  have three : (Equiv.swap x (p x) * p).IsThreeCycle := by
    rw [← card_support_eq_three_iff, support_swap_mul_eq _ _ (Ne.symm h),
      sdiff_singleton_eq_erase, card_erase_of_mem (mem_support.mpr hx), moved]
  have s := three.sign
  rw [map_mul, sign_swap hx.symm, even, mul_one] at s
  exact (by decide : (-1 : ℤˣ) ≠ 1) s

/-- After translating a single sign class by the inverse of one row,
its members commute and hence share the fixed point of any nonidentity member. -/
lemma signClass {B : Finset (Equiv.Perm (Fin 5))} (idx : IsIndexOneArray B)
    (same : ∀ x ∈ B, ∀ y ∈ B, sign x = sign y) : B.card ≤ 4 := by
  have unique (x) (hx : x ∈ B) (y) (hy : y ∈ B) (ne : x ≠ y) : ∃! i, y i = x i := by
    simpa using card_eq_one_iff_existsUnique.mp (idx y hy x hx ne.symm)
  have rev (x) (hx : x ∈ B) (y) (hy : y ∈ B) : x⁻¹ * y = y⁻¹ * x := by
    by_cases ne : x = y
    · rw [ne]
    have hs : sign (x⁻¹ * y) = 1 := by
      rw [map_mul, map_inv, same x hx y hy, inv_mul_cancel]
    have hfix : ∃! i, (x⁻¹ * y) i = i := by
      change ∃! i, x.symm (y i) = i
      simpa [Equiv.symm_apply_eq] using unique x hx y hy ne
    simpa using (involution hs hfix).symm
  by_cases small : B.card ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨i, hi, uniq⟩ := unique x hx y hy ne
  have agree (z) (hz : z ∈ B) : z i = x i := by
    have comm : (x⁻¹ * y) * (x⁻¹ * z) = (x⁻¹ * z) * (x⁻¹ * y) := by
      calc
        _ = (y⁻¹ * x) * (x⁻¹ * z) := by rw [rev x hx y hy]
        _ = y⁻¹ * z := by group
        _ = z⁻¹ * y := rev y hy z hz
        _ = (z⁻¹ * x) * (x⁻¹ * y) := by group
        _ = _ := by rw [rev z hz x hx]
    have eq := congrArg (fun p : Equiv.Perm (Fin 5) => p i) comm
    change x.symm (y (x.symm (z i))) = x.symm (z (x.symm (y i))) at eq
    rw [hi, Equiv.symm_apply_apply] at eq
    exact x.symm_apply_eq.mp (uniq _ (x.symm_apply_eq.mp eq))
  obtain ⟨j, hj⟩ := exists_ne i
  calc
    B.card ≤ (univ.erase (x i)).card := by
      apply card_le_card_of_injOn (fun z => z j)
      · intro z hz
        exact mem_erase.mpr ⟨by rw [← agree z hz]; exact z.injective.ne hj, mem_univ _⟩
      · intro a ha b hb eq
        by_contra diff
        exact hj ((unique b hb a ha (Ne.symm diff)).unique eq ((agree a ha).trans (agree b hb).symm))
    _ = 4 := by simp

/-- There are only two sign classes, each of size at most four. -/
lemma bound {B : Finset (Equiv.Perm (Fin 5))} (idx : IsIndexOneArray B) : B.card ≤ 8 := by
  have sub (p : Equiv.Perm (Fin 5) → Prop) [DecidablePred p] :
      IsIndexOneArray (B.filter p) := by
    intro x hx y hy
    exact idx x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have even : (B.filter fun x => sign x = 1).card ≤ 4 := by
    apply signClass (sub _)
    intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have odd : (B.filter fun x => ¬ sign x = 1).card ≤ 4 := by
    apply signClass (sub _)
    intro x hx y hy
    have neg (z : Equiv.Perm (Fin 5)) (h : sign z ≠ 1) :=
      (Int.units_eq_one_or (sign z)).resolve_left h
    exact (neg x (mem_filter.mp hx).2).trans (neg y (mem_filter.mp hy).2).symm
  rw [← card_filter_add_card_filter_not (s := B) (fun x => sign x = 1)]
  exact Nat.add_le_add even odd

end Five

namespace Six

lemma transposeCount {α β : Type} (S : Finset α) (T : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ S, (T.filter fun b => p a b).card) =
      ∑ b ∈ T, (S.filter fun a => p a b).card := by
  simp_rw [card_filter]
  rw [sum_comm]

lemma rowSum (A : Finset (Equiv.Perm (Fin 6))) (i : Fin 6) :
    ∑ j, (A.filter fun q => q i = j).card = A.card := by
  exact (card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin 6) => p i)
    (t := univ) (s := A) (fun _ _ => mem_univ _)).symm

lemma colSum (A : Finset (Equiv.Perm (Fin 6))) (j : Fin 6) :
    ∑ i, (A.filter fun q => q i = j).card = A.card := by
  rw [transposeCount univ A (fun i p => p i = j)]
  have each (p : Equiv.Perm (Fin 6)) : (univ.filter fun i => p i = j).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    simpa using p.bijective.existsUnique j
  simp [each]

/-- One row agrees in six positions with itself and once with every other row. -/
lemma onRow {A : Finset (Equiv.Perm (Fin 6))} (idx : IsIndexOneArray A) (size : A.card = 12)
    (p : Equiv.Perm (Fin 6)) (hp : p ∈ A) : ∑ i, (A.filter fun q => q i = p i).card = 17 := by
  rw [transposeCount univ A (fun i q => q i = p i)]
  rw [← add_sum_erase _ _ hp]
  have other (q) (hq : q ∈ A.erase p) : (univ.filter fun i => q i = p i).card = 1 :=
    idx q (mem_erase.mp hq).2 p hp (mem_erase.mp hq).1
  rw [sum_congr rfl other, sum_const, card_erase_of_mem hp, size]
  simp

/-- With multiplicities at most three, the six cells on each row have
multiset of multiplicities {3,3,3,3,3,2}. -/
lemma rowShape (f : Fin 6 → ℕ) (upper : ∀ i, f i ≤ 3) (total : ∑ i, f i = 17) :
    (∀ i, 2 ≤ f i) ∧ (univ.filter fun i => f i = 2).card = 1 := by
  have lower (i : Fin 6) : 2 ≤ f i := by
    have rest := sum_le_sum (s := univ.erase i) (fun j _ => upper j)
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at rest
    rw [← add_sum_erase _ _ (mem_univ i)] at total
    omega
  refine ⟨lower, ?_⟩
  have h : (univ.filter fun i => f i = 2).card + ∑ i, f i = 18 := by
    rw [card_filter, ← sum_add_distrib]
    have each (i) (_ : i ∈ (univ : Finset (Fin 6))) :
        (if f i = 2 then 1 else 0) + f i = 3 := by
      have := lower i
      have := upper i
      split <;> omega
    rw [sum_congr rfl each]
    simp
  omega

/-- A line of total weight twelve with entries in {0,2,3} contains
either no twos or at least three. -/
lemma manyTwos (f : Fin 6 → ℕ) (values : ∀ i, f i = 0 ∨ f i = 2 ∨ f i = 3)
    (total : ∑ i, f i = 12) (j : Fin 6) (hj : f j = 2) :
    3 ≤ (univ.filter fun i => f i = 2).card := by
  have count : 2 * (univ.filter fun i => f i = 2).card +
      3 * (univ.filter fun i => f i = 3).card = 12 := by
    rw [card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine (sum_congr rfl ?_).trans total
    intro i _
    rcases values i with h | h | h <;> simp [h]
  have pos : 0 < (univ.filter fun i => f i = 2).card :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  omega

lemma twoMass (A : Finset (Equiv.Perm (Fin 6))) (m : Fin 6 → Fin 6 → ℕ)
    (hm : ∀ i j, m i j = (A.filter fun q => q i = j).card) (i : Fin 6) :
    (A.filter fun p => m i (p i) = 2).card =
      (univ.filter fun j => m i j = 2).card * 2 := by
  let T := univ.filter fun j => m i j = 2
  have each (j) (hj : j ∈ T) : m i j = 2 := (mem_filter.mp hj).2
  calc
    _ = (A.filter fun p => p i ∈ T).card := by
      apply congrArg Finset.card
      apply filter_congr
      intro p _
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩
    _ = ∑ j ∈ T, (A.filter fun q => q i = j).card :=
      (sum_card_fiberwise_eq_card_filter A T (fun p => p i)).symm
    _ = ∑ j ∈ T, m i j := sum_congr rfl fun j _ => (hm i j).symm
    _ = _ := by rw [sum_congr rfl each, sum_const, smul_eq_mul]

/-- Multiplicities at most three would force exactly six entries equal to two.
Any one of these forces three in its column and then nine in their rows. -/
lemma largeOfCounts {A : Finset (Equiv.Perm (Fin 6))} (size : A.card = 12)
    (m : Fin 6 → Fin 6 → ℕ)
    (rs : ∀ i, ∑ j, m i j = A.card) (cs : ∀ j, ∑ i, m i j = A.card)
    (weight : ∀ p ∈ A, ∑ i, m i (p i) = 17)
    (witness : ∀ i j, m i j ≠ 0 → ∃ p ∈ A, p i = j)
    (mass : ∀ i, (A.filter fun p => m i (p i) = 2).card =
      (univ.filter fun j => m i j = 2).card * 2) :
    ∃ i j, 4 ≤ m i j := by
  by_contra! small
  have shape (p) (hp : p ∈ A) :=
    rowShape (fun i => m i (p i)) (fun i => Nat.le_of_lt_succ (small i _))
      (weight p hp)
  have values (i j) : m i j = 0 ∨ m i j = 2 ∨ m i j = 3 := by
    by_cases zero : m i j = 0
    · exact Or.inl zero
    obtain ⟨p, hpA, rfl⟩ := witness i j zero
    have lo := (shape p hpA).1 i
    have hi := small i (p i)
    omega
  let twos := fun i => (univ.filter fun j => m i j = 2).card
  have six : ∑ i, twos i = 6 := by
    have total := transposeCount univ A (fun i p => m i (p i) = 2)
    have each (p) (hp : p ∈ A) : (univ.filter fun i => m i (p i) = 2).card = 1 :=
      (shape p hp).2
    rw [sum_congr rfl each, sum_const, size, smul_eq_mul, mul_one] at total
    simp_rw [mass, ← sum_mul] at total
    change (∑ i, twos i) * 2 = 12 at total
    omega
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨i, hi, _⟩ := card_eq_one_iff_existsUnique.mp (shape p hp).2
  let C := univ.filter fun k => m k (p i) = 2
  have column : 3 ≤ C.card :=
    manyTwos (fun k => m k (p i)) (fun k => values k _)
      ((cs _).trans size) i (mem_filter.mp hi).2
  have row (k) (hk : k ∈ C) : 3 ≤ twos k :=
    manyTwos (m k) (values k) ((rs k).trans size) (p i) (mem_filter.mp hk).2
  have nine : 9 ≤ ∑ k, twos k := by
    calc
      9 ≤ C.card * 3 := by omega
      _ = ∑ _k ∈ C, 3 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ C, twos k := sum_le_sum row
      _ ≤ _ := sum_le_sum_of_subset (subset_univ C)
  omega

lemma existsLarge {A : Finset (Equiv.Perm (Fin 6))} (idx : IsIndexOneArray A)
    (size : A.card = 12) : ∃ i j, 4 ≤ (A.filter fun p => p i = j).card := by
  let m := fun i j : Fin 6 => (A.filter fun p => p i = j).card
  refine largeOfCounts size m (rowSum A) (colSum A) (onRow idx size) ?_
    (twoMass A m (fun _ _ => rfl))
  intro i j h
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

/-- An outside row must meet the rows through (i,j) in distinct positions,
all different from i and its own preimage of j. -/
lemma upper {A : Finset (Equiv.Perm (Fin 6))} (idx : IsIndexOneArray A)
    (size : A.card = 12) (i j : Fin 6) : (A.filter fun q => q i = j).card ≤ 4 := by
  let F := A.filter fun p => p i = j
  have val (p) (hp : p ∈ F) : p i = j := (mem_filter.mp hp).2
  have sep (p) (hp : p ∈ F) (q) (hq : q ∈ F) (k) (hk : k ≠ i)
      (same : p k = q k) : p = q := by
    by_contra h
    have u : ∃! t, p t = q t := by
      simpa using card_eq_one_iff_existsUnique.mp
        (idx p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 h)
    exact hk (u.unique same ((val p hp).trans (val q hq).symm))
  obtain ⟨k, hk⟩ := exists_ne i
  have small : F.card ≤ 6 := by
    calc
      F.card ≤ (univ : Finset (Fin 6)).card :=
        card_le_card_of_injOn (fun p => p k) (fun _ _ => mem_univ _)
          (fun p hp q hq h => sep p hp q hq k hk h)
      _ = 6 := by simp
  obtain ⟨q, hq, out⟩ := exists_mem_notMem_of_card_lt_card (show F.card < A.card by omega)
  have skip : q i ≠ j := fun h => out (mem_filter.mpr ⟨hq, h⟩)
  have ne : i ≠ q.symm j := fun h => skip ((congrArg q h).trans (q.apply_symm_apply _))
  have matchAt (p) (hp : p ∈ F) : ∃ t, p t = q t := by
    have hne : p ≠ q := by rintro rfl; exact out hp
    have u : ∃! t, p t = q t := by
      simpa using card_eq_one_iff_existsUnique.mp (idx p (mem_filter.mp hp).1 q hq hne)
    exact u.exists
  choose! pos hit using matchAt
  have away (p) (hp : p ∈ F) : pos p ≠ i := by
    intro e
    have h := hit p hp
    rw [e] at h
    exact skip (h.symm.trans (val p hp))
  calc
    F.card ≤ ((univ : Finset (Fin 6)) \ {i, q.symm j}).card := by
      apply card_le_card_of_injOn pos
      · intro p hp
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨away p hp, ?_⟩
        intro h
        have hqj : q (pos p) = j := (congrArg q h).trans (q.apply_symm_apply _)
        exact away p hp (p.injective (((hit p hp).trans hqj).trans (val p hp).symm))
      · intro p hp r hr h
        apply sep p hp r hr (pos p) (away p hp)
        rw [hit p hp, h, hit r hr]
    _ = 4 := by rw [card_sdiff_of_subset (subset_univ _)]; simp [ne]

lemma existsFour {A : Finset (Equiv.Perm (Fin 6))} (idx : IsIndexOneArray A)
    (size : A.card = 12) : ∃ i j, (A.filter fun p => p i = j).card = 4 := by
  obtain ⟨i, j, h⟩ := existsLarge idx size
  exact ⟨i, j, le_antisymm (upper idx size i j) h⟩

end Six

/-- Put a column of multiplicity four first, and make one of its rows the identity. -/
lemma six_normalize {B : Finset (Equiv.Perm (Fin 6))} (idx : IsIndexOneArray B)
    (size : B.card = 12) (a b : Fin 6) (four : (B.filter fun σ => σ a = b).card = 4) :
    ∃ C : Finset (Equiv.Perm (Fin 6)), C.card = 12 ∧ IsIndexOneArray C ∧ 1 ∈ C ∧
      (C.filter fun σ => σ 0 = 0).card = 4 ∧ ∀ σ ∈ C, σ ≠ 1 → ∃! i, σ i = i := by
  obtain ⟨p, hp⟩ := card_pos.mp
    (show 0 < (B.filter fun σ => σ a = b).card by omega)
  obtain ⟨hpB, hpa⟩ := mem_filter.mp hp
  let s : Equiv.Perm (Fin 6) := Equiv.swap 0 a
  let f := fun σ : Equiv.Perm (Fin 6) => (s.trans σ).trans (s.trans p).symm
  have same (σ τ : Equiv.Perm (Fin 6)) (i : Fin 6) :
      f σ i = f τ i ↔ σ (s i) = τ (s i) := (s.trans p).symm.injective.eq_iff
  have inj : Function.Injective f := by
    intro σ τ h
    ext x : 1
    obtain ⟨i, rfl⟩ := s.surjective x
    exact (same σ τ i).mp (by rw [h])
  have fp : f p = 1 := by ext i : 1; exact (s.trans p).symm_apply_apply i
  have zero (σ : Equiv.Perm (Fin 6)) : f σ 0 = 0 ↔ σ a = b := by
    simpa [fp, s, hpa] using same σ p 0
  have idx' : IsIndexOneArray (B.image f) := by
    intro x hx y hy hne
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hx
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hy
    have hu : ∃! i, σ i = τ i := by
      simpa using card_eq_one_iff_existsUnique.mp
        (idx σ hσ τ hτ (fun h => hne (congrArg f h)))
    obtain ⟨i, hi, uniq⟩ := hu
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨s.symm i, mem_filter.mpr ⟨mem_univ _, (same _ _ _).mpr ?_⟩, ?_⟩
    · rwa [s.apply_symm_apply]
    · intro j hj
      exact s.injective ((uniq _ ((same _ _ _).mp (mem_filter.mp hj).2)).trans
        (s.apply_symm_apply i).symm)
  have one : 1 ∈ B.image f := mem_image.mpr ⟨p, hpB, fp⟩
  refine ⟨B.image f, (card_image_of_injective B inj).trans size, idx', one, ?_, ?_⟩
  · rw [filter_image, card_image_of_injective _ inj]
    simpa only [zero] using four
  · intro σ hσ hne
    obtain ⟨i, hi, ui⟩ := card_eq_one_iff_existsUnique.mp (idx' σ hσ 1 one hne)
    exact ⟨i, (mem_filter.mp hi).2, fun j hj => ui j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

/-- The rows fixing i agree with τ in distinct positions, avoiding i, j and τ⁻¹(i). -/
lemma fixedClass_positions {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i)
    {i j : Fin n} (hij : i ≠ j) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ A) (hτj : τ j = j) :
    let D := (univ : Finset (Fin n)) \ {i, j, τ.symm i}
    let P := (univ : Finset (Fin n)).filter fun x => ∃ σ ∈ A, σ i = i ∧ σ x = τ x
    P ⊆ D ∧ P.card = (A.filter fun σ => σ i = i).card ∧ D.card + 3 = n := by
  have hτi : τ i ≠ i := fun h => hij ((fixed τ hτ).unique h hτj)
  have hik : i ≠ τ.symm i := fun h => hτi ((congrArg τ h).trans (τ.apply_symm_apply i))
  have hjk : j ≠ τ.symm i := by
    intro h
    exact hij (((τ.apply_symm_apply i).symm.trans (congrArg τ h.symm)).trans hτj)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, σ, hσ, hσi, hxτ⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (he | he | he) <;> subst x
    · exact hτi (hxτ.symm.trans hσi)
    · exact hij ((fixed σ hσ).unique hσi (hxτ.trans hτj))
    · exact hik (σ.injective (hσi.trans (hxτ.trans (τ.apply_symm_apply i)).symm))
  · have agree (σ : Equiv.Perm (Fin n)) (h : σ ∈ A.filter fun ρ => ρ i = i) :
        ∃! x, σ x = τ x := by
      obtain ⟨hσ, hσi⟩ := mem_filter.mp h
      have hne : σ ≠ τ := by rintro rfl; exact hτi hσi
      simpa using card_eq_one_iff_existsUnique.mp (idx σ hσ τ hτ hne)
    choose pos hpos using fun σ h => (agree σ h).exists
    symm
    refine card_bij pos ?_ ?_ ?_
    · intro σ h
      obtain ⟨hσ, hσi⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, σ, hσ, hσi, hpos σ h⟩
    · intro σ h ρ k he
      obtain ⟨hσ, hσi⟩ := mem_filter.mp h
      obtain ⟨hρ, hρi⟩ := mem_filter.mp k
      by_contra hne
      have one : ∃! x, σ x = ρ x := by
        simpa using card_eq_one_iff_existsUnique.mp (idx σ hσ ρ hρ hne)
      have hcommon : ρ (pos σ h) = τ (pos σ h) := by rw [he]; exact hpos ρ k
      have hp := one.unique ((hpos σ h).trans hcommon.symm) (hσi.trans hρi.symm)
      have hmatch := hpos σ h
      rw [hp] at hmatch
      exact hτi (hmatch.symm.trans hσi)
    · intro x hx
      obtain ⟨_, σ, hσ, hσi, hxτ⟩ := mem_filter.mp hx
      have h : σ ∈ A.filter (fun ρ => ρ i = i) := mem_filter.mpr ⟨hσ, hσi⟩
      exact ⟨σ, h, (agree σ h).unique (hpos σ h) hxτ⟩
  · have hc : ({i, j, τ.symm i} : Finset (Fin n)).card = 3 := by simp [hij, hik, hjk]
    simpa only [hc, card_univ, Fintype.card_fin] using
      card_sdiff_add_card_eq_card (subset_univ ({i, j, τ.symm i} : Finset (Fin n)))

lemma fixedClass_bound {n : ℕ} (hn : 3 ≤ n) {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i)
    (full : ∀ j, ∃ σ ∈ A, σ j = j) (i : Fin n) :
    (A.filter fun σ => σ i = i).card + 3 ≤ n := by
  have hc : 1 < (univ : Finset (Fin n)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨j, _, hji⟩ := exists_mem_ne hc i
  obtain ⟨τ, hτ, hτj⟩ := full j
  obtain ⟨sub, hP, hD⟩ := fixedClass_positions idx fixed hji.symm hτ hτj
  rw [← hP]
  exact (Nat.add_le_add_right (card_le_card sub) 3).trans hD.le

/-- A class of size n - 3 meets τ in every available position. -/
lemma fixedClass_tight {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i)
    {i j : Fin n} (hij : i ≠ j) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ A) (hτj : τ j = j)
    (tight : (A.filter fun σ => σ i = i).card + 3 = n)
    {x : Fin n} (hxi : x ≠ i) (hxj : x ≠ j) (hxk : x ≠ τ.symm i) :
    ∃ σ ∈ A, σ i = i ∧ σ x = τ x := by
  obtain ⟨sub, hP, hD⟩ := fixedClass_positions idx fixed hij hτ hτj
  have eq := eq_of_subset_of_card_le sub (by omega)
  have hx : x ∈ (univ : Finset (Fin n)) \ {i, j, τ.symm i} := by simp [hxi, hxj, hxk]
  rw [← eq] at hx
  exact (mem_filter.mp hx).2

/-- Count the unique unused symbol in a row or column of the fixed class. -/
private lemma fixedClass_gap {n : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    (i : Fin n) (tight : F.card + 3 = n) (t : Equiv.Perm (Fin n) → Fin n)
    (x : Fin n) (hxi : x ≠ i) (hi : ∀ σ ∈ F, t σ ≠ i) (hx : ∀ σ ∈ F, t σ ≠ x)
    (inj : Set.InjOn t F) : ∃! y : Fin n, y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ F, t σ ≠ y := by
  have hxm : x ∉ F.image t := by
    intro h
    obtain ⟨σ, hσ, he⟩ := mem_image.mp h
    exact hx σ hσ he
  have him : i ∉ insert x (F.image t) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hxi h.symm
    obtain ⟨σ, hσ, he⟩ := mem_image.mp h
    exact hi σ hσ he
  have hc : ((univ : Finset (Fin n)) \ insert i (insert x (F.image t))).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem him, card_insert_of_notMem hxm, card_image_of_injOn inj]
    omega
  simpa only [mem_sdiff, mem_univ, true_and, mem_insert, mem_image, not_or,
    not_exists, not_and, ne_eq] using card_eq_one_iff_existsUnique.mp hc

/-- Saturation at i forces one permutation of missing symbols on all other letters. -/
lemma fixedClass_missingPerm {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n)
    (tight : (A.filter fun σ => σ i = i).card + 3 = n) :
    ∃ f : Equiv.Perm (Fin n), f i = i ∧ (∀ x, x ≠ i → f x ≠ x) ∧
      ∀ σ ∈ A, ∀ x, x ≠ i → σ x ≠ f x := by
  let F := A.filter fun σ => σ i = i
  have size : F.card + 3 = n := tight
  have fixi (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) : σ i = i := (mem_filter.mp hσ).2
  have moved (x : Fin n) (hx : x ≠ i) (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) :
      σ x ≠ x := fun h => hx ((fixed σ (mem_filter.mp hσ).1).unique h (fixi σ hσ))
  have sep (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) (ρ : Equiv.Perm (Fin n)) (hρ : ρ ∈ F)
      {x : Fin n} (hx : x ≠ i) (h : σ x = ρ x) : σ = ρ := by
    by_contra hne
    have one : ∃! y, σ y = ρ y := by
      simpa using card_eq_one_iff_existsUnique.mp
        (idx σ (mem_filter.mp hσ).1 ρ (mem_filter.mp hρ).1 hne)
    exact hx (one.unique h ((fixi σ hσ).trans (fixi ρ hρ).symm))
  have rows (x : Fin n) (hx : x ≠ i) :
      ∃! y : Fin n, y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ F, σ x ≠ y := by
    refine fixedClass_gap i size (fun σ => σ x) x hx ?_ (moved x hx) ?_
    · exact fun σ hσ h => hx (σ.injective (h.trans (fixi σ hσ).symm))
    · exact fun σ hσ ρ hρ h => sep σ hσ ρ hρ hx h
  have inv_ne (y : Fin n) (hy : y ≠ i) (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) :
      σ.symm y ≠ i := by
    intro h
    exact hy (((σ.apply_symm_apply y).symm.trans (congrArg σ h)).trans (fixi σ hσ))
  have cols (y : Fin n) (hy : y ≠ i) :
      ∃! x : Fin n, x ≠ i ∧ x ≠ y ∧ ∀ σ ∈ F, σ.symm y ≠ x := by
    refine fixedClass_gap i size (fun σ => σ.symm y) y hy (inv_ne y hy) ?_ ?_
    · exact fun σ hσ h => moved y hy σ hσ ((congrArg σ h.symm).trans (σ.apply_symm_apply y))
    · intro σ hσ ρ hρ h
      apply sep σ hσ ρ hρ (inv_ne y hy σ hσ)
      change σ.symm y = ρ.symm y at h
      rw [σ.apply_symm_apply, h, ρ.apply_symm_apply]
  let f (x : Fin n) := if hx : x = i then i else Classical.choose (rows x hx).exists
  have hfi : f i = i := dif_pos rfl
  have hf (x : Fin n) (hx : x ≠ i) : f x ≠ i ∧ f x ≠ x ∧ ∀ σ ∈ F, σ x ≠ f x := by
    dsimp only [f]
    rw [dif_neg hx]
    exact Classical.choose_spec (rows x hx).exists
  have col_mem (x : Fin n) (hx : x ≠ i) :
      x ≠ i ∧ x ≠ f x ∧ ∀ σ ∈ F, σ.symm (f x) ≠ x := by
    refine ⟨hx, (hf x hx).2.1.symm, ?_⟩
    exact fun σ hσ h => (hf x hx).2.2 σ hσ ((congrArg σ h.symm).trans (σ.apply_symm_apply (f x)))
  have inj : Function.Injective f := by
    intro x y he
    by_cases hx : x = i
    · subst x
      by_contra hy
      exact (hf y (Ne.symm hy)).1 (he.symm.trans hfi)
    by_cases hy : y = i
    · subst y
      exact ((hf x hx).1 (he.trans hfi)).elim
    apply (cols (f x) (hf x hx).1).unique (col_mem x hx)
    rw [he]
    exact col_mem y hy
  refine ⟨Equiv.ofBijective f inj.bijective_of_finite, hfi, fun x hx => (hf x hx).2.1, ?_⟩
  intro σ hσ x hx
  change σ x ≠ f x
  intro h
  obtain ⟨j, hj, _⟩ := fixed σ hσ
  by_cases hij : i = j
  · have hσi : σ i = i := by rw [hij]; exact hj
    exact (hf x hx).2.2 σ (mem_filter.mpr ⟨hσ, hσi⟩) h
  have hxj : x ≠ j := by
    intro he
    subst x
    exact (hf j hx).2.1 (h.symm.trans hj)
  have hxk : x ≠ σ.symm i := by
    intro he
    exact (hf x hx).1 ((h.symm.trans (congrArg σ he)).trans (σ.apply_symm_apply i))
  obtain ⟨ρ, hρ, hρi, hρx⟩ := fixedClass_tight idx fixed hij hσ hj tight hx hxj hxk
  exact (hf x hx).2.2 ρ (mem_filter.mpr ⟨hρ, hρi⟩) (hρx.trans h)

/-- Count the symbols left after excluding a fixed letter, the diagonal and an injection. -/
private lemma fixedClass_freeCount {n : ℕ} (F : Finset (Equiv.Perm (Fin n)))
    {i x : Fin n} (hxi : x ≠ i) (t : Equiv.Perm (Fin n) → Fin n)
    (hi : ∀ σ ∈ F, t σ ≠ i) (hx : ∀ σ ∈ F, t σ ≠ x) (inj : Set.InjOn t F) :
    ((univ : Finset (Fin n)).filter fun y => y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ F, t σ ≠ y).card +
      F.card + 2 = n := by
  have hxm : x ∉ F.image t := by
    intro h
    obtain ⟨σ, hσ, he⟩ := mem_image.mp h
    exact hx σ hσ he
  have him : i ∉ insert x (F.image t) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hxi h.symm
    obtain ⟨σ, hσ, he⟩ := mem_image.mp h
    exact hi σ hσ he
  have eq : (univ : Finset (Fin n)).filter (fun y => y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ F, t σ ≠ y) =
      univ \ insert i (insert x (F.image t)) := by
    ext y
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_image, not_or,
      not_exists, not_and, ne_eq, mem_filter]
  have hc := card_sdiff_add_card_eq_card (subset_univ (insert i (insert x (F.image t))))
  rw [← eq, card_insert_of_notMem him, card_insert_of_notMem hxm, card_image_of_injOn inj,
    card_univ, Fintype.card_fin] at hc
  omega

/-- The holes away from i and the diagonal have the same degree in both parts. -/
lemma fixedClass_holeRegular {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n) :
    let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
    let d := (A.filter fun σ => σ i = i).card
    (∀ x, x ≠ i → (univ.filter fun y => hole x y).card + d + 2 = n) ∧
    (∀ y, y ≠ i → (univ.filter fun x => hole x y).card + d + 2 = n) := by
  dsimp only
  let F := A.filter fun σ => σ i = i
  have fixi (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) : σ i = i := (mem_filter.mp hσ).2
  have moved (x : Fin n) (hx : x ≠ i) (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) :
      σ x ≠ x := fun h => hx ((fixed σ (mem_filter.mp hσ).1).unique h (fixi σ hσ))
  have sep (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) (ρ : Equiv.Perm (Fin n)) (hρ : ρ ∈ F)
      {x : Fin n} (hx : x ≠ i) (h : σ x = ρ x) : σ = ρ := by
    by_contra hne
    have one : ∃! y, σ y = ρ y := by
      simpa using card_eq_one_iff_existsUnique.mp
        (idx σ (mem_filter.mp hσ).1 ρ (mem_filter.mp hρ).1 hne)
    exact hx (one.unique h ((fixi σ hσ).trans (fixi ρ hρ).symm))
  constructor
  · intro x hx
    have hi : ∀ σ ∈ F, σ x ≠ i :=
      fun σ hσ h => hx (σ.injective (h.trans (fixi σ hσ).symm))
    have inj : Set.InjOn (fun σ : Equiv.Perm (Fin n) => σ x) F :=
      fun σ hσ ρ hρ h => sep σ hσ ρ hρ hx h
    simpa only [F, mem_filter, and_imp, ne_eq, hx, not_false_eq_true, true_and] using
      fixedClass_freeCount F hx (fun σ => σ x) hi (moved x hx) inj
  · intro y hy
    have hi (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ F) : σ.symm y ≠ i := by
      intro h
      exact hy (((σ.apply_symm_apply y).symm.trans (congrArg σ h)).trans (fixi σ hσ))
    have hm : ∀ σ ∈ F, σ.symm y ≠ y :=
      fun σ hσ h => moved y hy σ hσ ((congrArg σ h.symm).trans (σ.apply_symm_apply y))
    have inj : Set.InjOn (fun σ : Equiv.Perm (Fin n) => σ.symm y) F := by
      intro σ hσ ρ hρ h
      apply sep σ hσ ρ hρ (hi σ hσ)
      change σ.symm y = ρ.symm y at h
      rw [σ.apply_symm_apply, h, ρ.apply_symm_apply]
    have eq : (univ.filter fun x => x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y) =
        (univ.filter fun x => x ≠ i ∧ x ≠ y ∧ ∀ σ ∈ F, σ.symm y ≠ x) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, F, hy, and_imp, ne_eq, Equiv.symm_apply_eq]
      simp only [eq_comm, not_false_eq_true, true_and]
    rw [eq]
    exact fixedClass_freeCount F hy (fun σ => σ.symm y) hi hm inj

lemma fixedClass_holeRow {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n)
    {x : Fin n} (hx : x ≠ i) :
    let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
    (univ.filter fun y => hole x y).card + (A.filter fun σ => σ i = i).card + 2 = n :=
  (fixedClass_holeRegular idx fixed i).1 x hx

lemma fixedClass_holeCol {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n)
    {y : Fin n} (hy : y ≠ i) :
    let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
    (univ.filter fun x => hole x y).card + (A.filter fun σ => σ i = i).card + 2 = n :=
  (fixedClass_holeRegular idx fixed i).2 y hy

/-- Every row moving i uses one fewer hole than the common degree of the hole graph. -/
lemma fixedClass_holeHits {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ A) (hτi : τ i ≠ i) :
    let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
    (univ.filter fun x => hole x (τ x)).card + (A.filter fun σ => σ i = i).card + 3 = n := by
  obtain ⟨j, hτj, hu⟩ := fixed τ hτ
  have hij : i ≠ j := by rintro rfl; exact hτi hτj
  obtain ⟨sub, hP, hD⟩ := fixedClass_positions idx fixed hij hτ hτj
  let D := (univ : Finset (Fin n)) \ {i, j, τ.symm i}
  let P := (univ : Finset (Fin n)).filter fun x => ∃ σ ∈ A, σ i = i ∧ σ x = τ x
  have eq : (univ.filter fun x => x ≠ i ∧ τ x ≠ i ∧ τ x ≠ x ∧
      ∀ σ ∈ A, σ i = i → σ x ≠ τ x) = D \ P := by
    ext x
    have hfix : τ x = x ↔ x = j := ⟨hu x, fun h => by rw [h]; exact hτj⟩
    simp only [D, P, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      not_or, not_exists, not_and, ne_eq, hfix, Equiv.eq_symm_apply]
    tauto
  dsimp only [D, P] at eq
  dsimp only
  rw [eq, ← hP, card_sdiff_add_card_eq_card sub, hD]

/-- Double count incidences between rows and holes. -/
lemma fixedClass_holeWeight {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n) :
    let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
    let d := (A.filter fun σ => σ i = i).card
    let H := (univ : Finset (Fin n × Fin n)).filter fun z => hole z.1 z.2
    H.card = (n - 1) * (n - 2 - d) ∧
      (∑ z ∈ H, (A.filter fun σ => σ z.1 = z.2).card) = (A.card - d) * (n - 3 - d) := by
  intro hole d H
  constructor
  · have row_sum : H.card = ∑ x, (univ.filter fun y => hole x y).card := by
      simp only [H, card_filter, Fintype.sum_prod_type]
    have hi : (univ.filter fun y => hole i y).card = 0 := by simp [hole]
    have hc : (univ.erase i).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [row_sum, ← sum_erase_add _ _ (mem_univ i), hi, add_zero, ← hc]
    apply sum_const_nat
    intro x hx
    have hr : (univ.filter fun y => hole x y).card + d + 2 = n :=
      fixedClass_holeRow idx fixed i (mem_erase.mp hx).1
    omega
  · have hits (τ : Equiv.Perm (Fin n)) :
        (H.filter fun z => τ z.1 = z.2).card = (univ.filter fun x => hole x (τ x)).card := by
      symm
      refine card_bij (fun x _ => (x, τ x)) ?_ ?_ ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
      · exact fun x _ y _ h => congrArg Prod.fst h
      · rintro ⟨x, y⟩ hz
        obtain ⟨hm, he⟩ := mem_filter.mp hz
        change τ x = y at he
        subst y
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩, rfl⟩
    have count (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ A) :
        (H.filter fun z => τ z.1 = z.2).card = if τ i ≠ i then n - 3 - d else 0 := by
      rw [hits]
      by_cases hτi : τ i = i
      · rw [if_neg (not_not.mpr hτi)]
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (mem_filter.mp hx).2.2.2.2 τ hτ hτi rfl
      · rw [if_pos hτi]
        have hp : (univ.filter fun x => hole x (τ x)).card + d + 3 = n :=
          fixedClass_holeHits idx fixed i hτ hτi
        omega
    have hc : (A.filter fun τ => τ i ≠ i).card = A.card - d := by
      have hs : d + (A.filter fun τ => τ i ≠ i).card = A.card :=
        A.card_filter_add_card_filter_not fun τ => τ i = i
      omega
    calc
      _ = ∑ τ ∈ A, (H.filter fun z => τ z.1 = z.2).card := by
        simp_rw [card_filter]
        rw [sum_comm]
      _ = ∑ τ ∈ A, if τ i ≠ i then n - 3 - d else 0 := sum_congr rfl count
      _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul, hc]

/-- Some hole is used by at least the average number of rows. -/
lemma fixedClass_heavyHole {n : ℕ} {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) (i : Fin n)
    (non : (A.filter fun σ => σ i = i).card + 4 ≤ n) :
    let hole (x y : Fin n) := x ≠ i ∧ y ≠ i ∧ y ≠ x ∧ ∀ σ ∈ A, σ i = i → σ x ≠ y
    let d := (A.filter fun σ => σ i = i).card
    ∃ x y, hole x y ∧ (A.card - d) * (n - 3 - d) ≤
      (n - 1) * (n - 2 - d) * (A.filter fun σ => σ x = y).card := by
  intro hole d
  let H := (univ : Finset (Fin n × Fin n)).filter fun z => hole z.1 z.2
  let w (z : Fin n × Fin n) := (A.filter fun σ => σ z.1 = z.2).card
  have hs : H.card = (n - 1) * (n - 2 - d) ∧
      (∑ z ∈ H, w z) = (A.card - d) * (n - 3 - d) := fixedClass_holeWeight idx fixed i
  have hn : H.Nonempty := by
    apply card_pos.mp
    rw [hs.1]
    change d + 4 ≤ n at non
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨z, hz, hmax⟩ := exists_max_image H w hn
  refine ⟨z.1, z.2, (mem_filter.mp hz).2, ?_⟩
  rw [← hs.2, ← hs.1]
  exact sum_le_card_nsmul H w (w z) hmax

/-- Restore the pivot deleted by the parent reduction. -/
lemma restore_identity {n : ℕ} (hn : 3 ≤ n) {A : Finset (Equiv.Perm (Fin n))}
    (idx : IsIndexOneArray A) (fixed : ∀ σ ∈ A, ∃! i, σ i = i) :
    (insert 1 A).card = A.card + 1 ∧ IsIndexOneArray (insert 1 A) := by
  have missing : (1 : Equiv.Perm (Fin n)) ∉ A := by
    intro h
    have eq : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := (fixed 1 h).unique rfl rfl
    have := congrArg Fin.val eq
    exact Nat.zero_ne_one this
  refine ⟨card_insert_of_notMem missing, ?_⟩
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · exact (ne rfl).elim
  · obtain ⟨i, hi, uniq⟩ := fixed y hy
    apply card_eq_one_iff_existsUnique.mpr
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm⟩,
      fun j hj => uniq j (mem_filter.mp hj).2.symm⟩
  · obtain ⟨i, hi, uniq⟩ := fixed x hx
    apply card_eq_one_iff_existsUnique.mpr
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩,
      fun j hj => uniq j (mem_filter.mp hj).2⟩
  · exact idx x hx y hy ne

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_17855_R2.H2 := by
  intro six tight loose n hn A size idx fixed high full
  have bound := fixedClass_bound hn idx fixed full
  have min_size : 5 ≤ n := by
    obtain ⟨i, hi⟩ := high
    have := bound i
    omega
  by_cases h5 : n = 5
  · subst n
    obtain ⟨card, good⟩ := restore_identity hn idx fixed
    have h := Five.bound good
    norm_num at size
    omega
  by_cases h6 : n = 6
  · subst n
    obtain ⟨card, good⟩ := restore_identity hn idx fixed
    norm_num at size
    have twelve : (insert 1 A).card = 12 := by omega
    obtain ⟨a, b, four⟩ := Six.existsFour good twelve
    obtain ⟨B, hB, ok, unit, zero, uniq⟩ := six_normalize good twelve a b four
    exact six B hB ok unit zero uniq
  have h7 : 7 ≤ n := by omega
  by_cases sat : ∃ i, (A.filter fun σ => σ i = i).card + 3 = n
  · obtain ⟨i, hi⟩ := sat
    obtain ⟨f, fi, der, avoid⟩ := fixedClass_missingPerm idx fixed i hi
    exact tight n h7 A size idx fixed full bound i hi f fi der avoid
  have strict (i : Fin n) : (A.filter fun σ => σ i = i).card + 4 ≤ n := by
    have h := bound i
    have neq := not_exists.mp sat i
    omega
  apply loose n h7 A size idx fixed full high strict
  intro i
  obtain ⟨hr, hc⟩ := fixedClass_holeRegular idx fixed i
  obtain ⟨count, weight⟩ := fixedClass_holeWeight idx fixed i
  exact ⟨hr, hc, fun τ hτ hτi => fixedClass_holeHits idx fixed i hτ hτi,
    count, weight, fixedClass_heavyHole idx fixed i (strict i)⟩

end OMA.R_arxiv_2611_17855_R2_H2_R1
