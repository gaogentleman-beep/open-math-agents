import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R2.H3: hypothesis H3 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R2
-- Credit: @gaogentleman-beep

-- Incidence model and joining argument from PR 384719 (see also below).
-- Background on the weight-19 configuration in order ten: Lam, Thiel and
-- Swiercz (1989), DOI 10.4153/CJM-1989-049-4, and Bright et al. (2021),
-- section 2.3 and Figure 1. We use a local pigeonhole obstruction.
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean
-- Credit: @denstu473 for the incidence model and third-point argument.
namespace InteriorMarkers

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44
private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)
private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)
private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private def bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private def Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private def Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private def Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private def Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 15)) ∧
  T M 4 (.inr 0) = true ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 39) = true) ∧
  (∀ b p u v, 8 ≤ p.val → p.val < 11 → 2 ≤ u.val → u.val < v.val → v.val < 8 →
    T M b (.inl p) = true → T M b (.inl u) = true → T M b (.inl v) = false)

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem join_eq {M : Model} (base : Base M) {p q : Points} (ne : p ≠ q)
    {l m : Rows} (lp : M l p = true) (lq : M l q = true) (mp : M m p = true)
    (mq : M m q = true) : l = m := by
  obtain ⟨_, _, only⟩ := base.2.2.2.1 p q ne
  exact (only l ⟨lp, lq⟩).trans (only m ⟨mp, mq⟩).symm

private theorem third_point {M : Model} (base : Base M) {p q : Fin 19}
    (ne : p ≠ q) (disj : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) ∧
      Triple M p q r := by
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := base.2.2.2.1 (.inl p) (.inl q) (fun h => ne (Sum.inl.inj h))
  have heavy := base.2.2.2.2.2.2.2.1
  have short := base.2.2.2.2.2.2.2.2.2.1
  rcases l with a | (b | c)
  · rw [heavy, decide_eq_true_eq] at hp hq
    exact (disjoint_left.mp disj hp hq).elim
  · let S := univ.filter fun t : Fin 19 => T M b (.inl t) = true
    have size : S.card = 3 := base.2.2.2.2.1 b
    have extra : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! h
      have sub : S ⊆ {p, q} := by
        intro r hr
        by_cases rp : r = p
        · simp [rp]
        · simp [h r hr rp]
      have le := card_le_card sub
      simp [size, ne] at le
    obtain ⟨r, hr, rp, rq⟩ := extra
    have hit := (mem_filter.mp hr).2
    have apart (s : Fin 19) (rs : r ≠ s) (hs : T M b (.inl s) = true) :
        Disjoint (D r) (D s) := by
      apply disjoint_left.mpr
      intro a ar as'
      have eq := join_eq base (fun h => rs (Sum.inl.inj h)) hit hs
        ((heavy a r).trans (decide_eq_true ar)) ((heavy a s).trans (decide_eq_true as'))
      cases eq
    exact ⟨r, rp, rq, apart p rp hp, apart q rq hq, b, hp, hq, hit⟩
  · rw [short, decide_eq_true_eq] at hp hq
    exact (ne (hp.symm.trans hq)).elim


private abbrev Core (u : Fin 19) := 2 ≤ u.val ∧ u.val < 8

private def Need (M : Model) (j u : Fin 19) :=
  ∃ p : Fin 19, 8 ≤ p.val ∧ p.val < 11 ∧ Triple M u j p

variable {M : Model}
private lemma noPair (leaf : Leaf M) {b : Fin 37} {p u v : Fin 19}
    (hp : 8 ≤ p.val ∧ p.val < 11) (hu : Core u) (hv : Core v) (hne : u ≠ v)
    (bp : T M b (.inl p) = true) (bu : T M b (.inl u) = true)
    (bv : T M b (.inl v) = true) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · have off := leaf.2.2.2 b p u v hp.1 hp.2 hu.1 h hv.2 bp bu
    rw [off] at bv
    contradiction
  · have off := leaf.2.2.2 b p v u hp.1 hp.2 hv.1 h hu.2 bp bv
    rw [off] at bu
    contradiction

private lemma thirdUnique (base : Base M) {u v i j : Fin 19} (uv : u ≠ v)
    (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v)
    (h : Triple M u v i) (h' : Triple M u v j) : i = j := by
  obtain ⟨b, bu, bv, bi⟩ := h
  obtain ⟨c, cu, cv, cj⟩ := h'
  have eq : b = c := Sum.inl.inj (Sum.inr.inj
    (join_eq base (fun hx => uv (Sum.inl.inj hx)) bu bv cu cv))
  subst c
  let S := univ.filter fun x : Fin 19 => T M b (.inl x) = true
  have size : S.card = 3 := base.2.2.2.2.1 b
  have sub : ({i,u,v} : Finset (Fin 19)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [S, bi, bu, bv]
  have full := eq_of_subset_of_card_le sub (by simp [size, iu, iv, uv])
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, cj⟩
  rw [← full] at hj
  simp only [mem_insert, mem_singleton, ju, jv, or_false] at hj
  exact hj.symm

private lemma tripleSwap {p q r : Fin 19} (h : Triple M p q r) : Triple M q p r := by
  obtain ⟨b, hp, hq, hr⟩ := h
  exact ⟨b, hq, hp, hr⟩

private lemma fixed25 (leaf : Leaf M) : Triple M 2 5 15 := by
  refine ⟨4, ?_, ?_, ?_⟩ <;> rw [leaf.1] <;> decide


-- Two distinct points sharing a heavy row cannot occur together on a triple row.
private lemma separateRows (base : Base M) {p q : Fin 19} (ne : p ≠ q)
    (meet : ¬ Disjoint (D p) (D q)) {a b : Fin 37}
    (hp : T M a (.inl p) = true) (hq : T M b (.inl q) = true) : a ≠ b := by
  intro h
  subst b
  apply meet
  apply disjoint_left.mpr
  intro t ht ht'
  have heavy := base.2.2.2.2.2.2.2.1
  have bad := join_eq base (fun h => ne (Sum.inl.inj h)) hp hq
    ((heavy t p).trans (decide_eq_true ht)) ((heavy t q).trans (decide_eq_true ht'))
  cases bad

private abbrev LocalOK (u v w i k j : Fin 19) : Prop :=
  2 ≤ u.val ∧ u.val < 8 ∧ 2 ≤ v.val ∧ v.val < 8 ∧ 2 ≤ w.val ∧ w.val < 8 ∧
  u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ 11 ≤ i.val ∧ 11 ≤ k.val ∧ 11 ≤ j.val ∧
  i ≠ j ∧ k ≠ j ∧ (D u).card = 2 ∧ ¬ Disjoint (D v) (D w) ∧
  Disjoint (D u) (D 8) ∧ Disjoint (D u) (D 9) ∧ Disjoint (D u) (D 10) ∧
  Disjoint (D u) (D j)

-- There are five triple rows through u. The rows for its two core partners
-- and for the three markers account for all five. The join with j cannot
-- be either of the partner rows, so it has to use a marker.
set_option maxHeartbeats 1200000 in
private lemma forceMarker (base : Base M) (leaf : Leaf M) (u v w i k j : Fin 19)
    (h : LocalOK u v w i k j) (hv : Triple M u v i) (hw : Triple M u w k) :
    Need M j u := by
  obtain ⟨u₁,u₂,v₁,v₂,w₁,w₂,uv,uw,vw,hi,hk,hj,ij,kj,du,dvw,d8,d9,d10,dj⟩ := h
  have cu : Core u := ⟨u₁,u₂⟩
  have cv : Core v := ⟨v₁,v₂⟩
  have cw : Core w := ⟨w₁,w₂⟩
  obtain ⟨a,au,av,ai⟩ := hv
  obtain ⟨b,bu,bw,bk⟩ := hw
  obtain ⟨_,_,_,_,_,x,xu,x8,_⟩ := third_point base (by omega) d8
  obtain ⟨_,_,_,_,_,y,yu,y9,_⟩ := third_point base (by omega) d9
  obtain ⟨_,_,_,_,_,z,zu,z10,_⟩ := third_point base (by omega) d10
  have ab := separateRows base vw dvw av bw
  have xy := separateRows base (p := 8) (q := 9) (by decide) (by decide) x8 y9
  have xz := separateRows base (p := 8) (q := 10) (by decide) (by decide) x8 z10
  have yz := separateRows base (p := 9) (q := 10) (by decide) (by decide) y9 z10
  have away {t : Fin 37} {p : Fin 19} (hp : 8 ≤ p.val ∧ p.val < 11)
      (tu : T M t (.inl u) = true) (tp : T M t (.inl p) = true) : t ≠ a ∧ t ≠ b := by
    constructor
    · intro he
      subst t
      exact noPair leaf hp cu cv uv tp tu av
    · intro he
      subst t
      exact noPair leaf hp cu cw uw tp tu bw
  obtain ⟨xa,xb⟩ := away (p := 8) (by decide) xu x8
  obtain ⟨ya,yb⟩ := away (p := 9) (by decide) yu y9
  obtain ⟨za,zb⟩ := away (p := 10) (by decide) zu z10
  have full : ({x,y,z,a,b} : Finset (Fin 37)) =
      univ.filter (fun t : Fin 37 => T M t (.inl u) = true) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht|ht|ht|ht|ht
      · exact ht.symm ▸ xu
      · exact ht.symm ▸ yu
      · exact ht.symm ▸ zu
      · exact ht.symm ▸ au
      · exact ht.symm ▸ bu
    · have sz := base.2.2.2.2.2.1 u
      rw [du] at sz
      have five : ({x,y,z,a,b} : Finset (Fin 37)).card = 5 := by
        simp [xy,xz,xa,xb,yz,ya,yb,za,zb,ab]
      rw [five]
      omega
  obtain ⟨_,_,_,_,_,t,tu,tj,_⟩ := third_point base (by omega) dj
  have ht : t ∈ ({x,y,z,a,b} : Finset (Fin 37)) := by
    rw [full]
    exact mem_filter.mpr ⟨mem_univ _,tu⟩
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with he|he|he|he|he <;> subst t
  · exact ⟨8,by decide,by decide,x,xu,tj,x8⟩
  · exact ⟨9,by decide,by decide,y,yu,tj,y9⟩
  · exact ⟨10,by decide,by decide,z,zu,tj,z10⟩
  · exact (ij (thirdUnique base (i := i) (j := j) uv (by omega) (by omega)
      (by omega) (by omega) ⟨a,au,av,ai⟩ ⟨a,au,av,tj⟩)).elim
  · exact (kj (thirdUnique base (i := k) (j := j) uw (by omega) (by omega)
      (by omega) (by omega) ⟨b,bu,bw,bk⟩ ⟨b,bu,bw,tj⟩)).elim


-- The row joining a singleton-support point to an interior marker cannot serve
-- two distinct core points.
private lemma marker_ne (base : Base M) (leaf : Leaf M) {j u v p q : Fin 19}
    (hj : 11 ≤ j.val) (hu : Core u) (hv : Core v) (hne : u ≠ v)
    (hp : 8 ≤ p.val ∧ p.val < 11) (hup : Triple M u j p) (hvq : Triple M v j q) :
    p ≠ q := by
  intro eq
  subst q
  obtain ⟨b, bu, bj, bp⟩ := hup
  obtain ⟨c, cv, cj, cp⟩ := hvq
  have hjp : j ≠ p := by omega
  have heq := join_eq base (fun h => hjp (Sum.inl.inj h)) bj bp cj cp
  have hbc : b = c := Sum.inl.inj (Sum.inr.inj heq)
  subst c
  exact noPair leaf hp hu hv hne bp bu cv

set_option maxHeartbeats 1200000 in
private lemma four (base : Base M) (leaf : Leaf M) (j a b c d : Fin 19)
    (ok : 11 ≤ j.val ∧ Core a ∧ Core b ∧ Core c ∧ Core d ∧ a < b ∧ b < c ∧ c < d)
    (ha : Need M j a) (hb : Need M j b) (hc : Need M j c) (hd : Need M j d) : False := by
  obtain ⟨hj, ca, cb, cc, cd, ab, bc, c_lt_d⟩ := ok
  obtain ⟨p, pl, ph, hp⟩ := ha
  obtain ⟨q, ql, qh, hq⟩ := hb
  obtain ⟨r, rl, rh, hr⟩ := hc
  obtain ⟨s, sl, sh, hs⟩ := hd
  have pq := marker_ne base leaf hj ca cb ab.ne ⟨pl, ph⟩ hp hq
  have pr := marker_ne base leaf hj ca cc (ab.trans bc).ne ⟨pl, ph⟩ hp hr
  have ps := marker_ne base leaf hj ca cd ((ab.trans bc).trans c_lt_d).ne ⟨pl, ph⟩ hp hs
  have qr := marker_ne base leaf hj cb cc bc.ne ⟨ql, qh⟩ hq hr
  have qs := marker_ne base leaf hj cb cd (bc.trans c_lt_d).ne ⟨ql, qh⟩ hq hs
  have rs := marker_ne base leaf hj cc cd c_lt_d.ne ⟨rl, rh⟩ hr hs
  omega

end InteriorMarkers

open InteriorMarkers

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2.H3 := by
  change ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ Triple M 2 7 13 ∧ Triple M 5 6 11 ∧
    Triple M 4 7 12 ∧ ((Triple M 3 6 13 ∧ (Triple M 3 4 15 ∨ Triple M 3 4 16)) ∨ (Triple M 3 6 14 ∧ Triple M 3 4 15))
  rintro ⟨M, base, leaf, _, h27, h56, h47, rest⟩
  have h25 := fixed25 leaf
  rcases rest with ⟨h36,h34 | h34⟩ | ⟨h36,h34⟩
  · exact four base leaf 14 2 3 6 7 (by decide)
      (forceMarker base leaf 2 5 7 15 13 14 (by decide) h25 h27)
      (forceMarker base leaf 3 6 4 13 15 14 (by decide) h36 h34)
      (forceMarker base leaf 6 5 3 11 13 14 (by decide) (tripleSwap h56) (tripleSwap h36))
      (forceMarker base leaf 7 2 4 13 12 14 (by decide) (tripleSwap h27) (tripleSwap h47))
  · exact four base leaf 14 2 3 6 7 (by decide)
      (forceMarker base leaf 2 5 7 15 13 14 (by decide) h25 h27)
      (forceMarker base leaf 3 6 4 13 16 14 (by decide) h36 h34)
      (forceMarker base leaf 6 5 3 11 13 14 (by decide) (tripleSwap h56) (tripleSwap h36))
      (forceMarker base leaf 7 2 4 13 12 14 (by decide) (tripleSwap h27) (tripleSwap h47))
  · exact four base leaf 16 2 3 4 5 (by decide)
      (forceMarker base leaf 2 5 7 15 13 16 (by decide) h25 h27)
      (forceMarker base leaf 3 6 4 14 15 16 (by decide) h36 h34)
      (forceMarker base leaf 4 7 3 12 15 16 (by decide) h47 (tripleSwap h34))
      (forceMarker base leaf 5 2 6 15 11 16 (by decide) (tripleSwap h25) h56)
