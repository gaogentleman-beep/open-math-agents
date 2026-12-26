import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1

-- Step opg-simultaneous-partition-of-hypergraphs.R2.H2.R1.H1.R1.H1
-- Credit: @gaogentleman-beep
-- SPDX-License-Identifier: Apache-2.0

/-!
# Nine vertices and four parallel classes

Use a selection of affine planes on the same nine vertices. Each
coloring is encoded in base three. For every plane used, a verified
mask test checks exact coverage of all ordered off-diagonal pairs.

If no three classes receive the same Boolean label, every plane splits
two against two. Its labels then have even parity and the first three
cannot all agree. The certificate below uses these two constraints to
derive a contradiction. All finite checks run in the kernel.
-/

/-- The least significant ternary digit is vertex zero. -/
def nineColor (x : ℕ) (i : Fin 9) : Fin 3 := ⟨x / 3^i.val % 3, by omega⟩

/-- Store f 0 through f (n-1) in the low n bits. -/
def nineBits (f : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => s ||| (if f k then 2^k else 0)) n

private lemma nineBits_get (f : ℕ → Bool) (n i : ℕ) :
    (nineBits f n).testBit i = if i < n then f i else false := by
  induction n with
  | zero => simp [nineBits]
  | succ n ih =>
    change (nineBits f n ||| (if f n then 2^n else 0)).testBit i = _
    rw [Nat.testBit_or, ih]
    by_cases h : n = i
    · subst n
      cases f i <;> simp
    · have hlt : i < n + 1 ↔ i < n := by omega
      cases f n <;> simp [h, hlt]

/-- Bit 9*i+j represents the ordered pair (i,j), with the diagonal omitted. -/
def nineMono (x : ℕ) : ℕ :=
  nineBits (fun k => (k / 9 != k % 9) &&
    (x / 3^(k / 9) % 3 == x / 3^(k % 9) % 3)) 81

/-- The four masks cover all off-diagonal pairs, with no overlap. -/
def nineValid (a b c d : ℕ) : Bool :=
  (((a ||| b) ||| (c ||| d)) == nineBits (fun k => k / 9 != k % 9) 81) &&
  ((((a &&& b) ||| (c &&& d)) ||| ((a ||| b) &&& (c ||| d))) == 0)

private lemma nineOneHot : ∀ a b c d : Bool,
    ((a || b) || (c || d)) = true →
    (((a && b) || (c && d)) || ((a || b) && (c || d))) = false →
    ∃! i : Fin 4, (![a,b,c,d] : Fin 4 → Bool) i = true := by
  unfold ExistsUnique
  decide

lemma nineValid_spec (a b c d : ℕ)
    (ok : nineValid (nineMono a) (nineMono b) (nineMono c) (nineMono d) = true) :
    ∀ x y : Fin 9, x ≠ y →
      ∃! i : Fin 4, (![nineColor a, nineColor b, nineColor c, nineColor d] : Fin 4 → Fin 9 → Fin 3) i x =
        (![nineColor a, nineColor b, nineColor c, nineColor d] : Fin 4 → Fin 9 → Fin 3) i y := by
  intro x y h
  let k := 9*x.val + y.val
  have hk : k < 81 := by omega
  have hd : k / 9 = x.val := by omega
  have hm : k % 9 = y.val := by omega
  have hxy : x.val ≠ y.val := fun e => h (Fin.ext e)
  simp only [nineValid, Bool.and_eq_true, beq_iff_eq] at ok
  have cover := congrArg (fun z : ℕ => z.testBit k) ok.1
  have disj := congrArg (fun z : ℕ => z.testBit k) ok.2
  have full : (nineBits (fun j => j / 9 != j % 9) 81).testBit k = true := by
    simp [nineBits_get, hk, hd, hm, hxy]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, full] at cover disj
  obtain ⟨i, hi, hu⟩ := nineOneHot _ _ _ _ cover disj
  have mono (u : ℕ) : (nineMono u).testBit k = true ↔ nineColor u x = nineColor u y := by
    simp [nineMono, nineBits_get, hk, hd, hm, hxy, nineColor, Fin.ext_iff]
  have spec : ∀ j : Fin 4,
      (![(nineMono a).testBit k, (nineMono b).testBit k, (nineMono c).testBit k,
        (nineMono d).testBit k] : Fin 4 → Bool) j = true ↔
        (![nineColor a, nineColor b, nineColor c, nineColor d] : Fin 4 → Fin 9 → Fin 3) j x =
        (![nineColor a, nineColor b, nineColor c, nineColor d] : Fin 4 → Fin 9 → Fin 3) j y := by
    simp [Fin.forall_fin_succ, mono]
  exact ⟨i, (spec i).1 hi, fun j hj => hu j ((spec j).2 hj)⟩

namespace NineXor

-- Bit zero denotes the affine constant.  Bits 1 through 512 refer to
-- Boolean variables.  A row is interpreted only by these 513 bits.
private def dot (x : ℕ → Bool) (w : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => dot x w n ^^ (w.testBit n && x n)

private lemma dot_xor (x : ℕ → Bool) (u v n : ℕ) :
    dot x (u ^^^ v) n = (dot x u n ^^ dot x v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, dot, dot, Nat.testBit_xor, ih]
    exact (by decide : ∀ a b c d e : Bool, ((a ^^ b) ^^ ((c ^^ d) && e)) =
      ((a ^^ (c && e)) ^^ (b ^^ (d && e)))) _ _ _ _ _

private lemma dot_bit (x : ℕ → Bool) (i n : ℕ) :
    dot x (1 <<< i) n = if i < n then x i else false := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih]
    have h : ((1 : ℕ) <<< i).testBit n = decide (i = n) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    rw [h]
    rcases lt_trichotomy i n with l | rfl | l
    · simp [l, l.ne, Nat.lt_succ_of_lt l]
    · simp
    · simp [not_lt.mpr l.le, l.ne', show ¬ i < n+1 by omega]

private def ev (f : ℕ → Bool) (w : ℕ) : Bool :=
  dot (fun n => if n = 0 then true else f (n-1)) w 513

private lemma ev_add (f : ℕ → Bool) (u v : ℕ) :
    ev f (u ^^^ v) = (ev f u ^^ ev f v) := dot_xor _ _ _ _

private lemma ev_zero (f : ℕ → Bool) : ev f 0 = false := by
  have h := ev_add f 0 0
  simpa using h

private lemma ev_one (f : ℕ → Bool) : ev f 1 = true := by
  unfold ev
  rw [show (1 : ℕ) = 1 <<< 0 from rfl, dot_bit]
  rfl

-- Each record encodes a plane as four consecutive 9-bit indices.
-- A pivot index in the higher bits is a hint only.
private def idx (p k : ℕ) : ℕ := (p >>> (9*k)) % 512


-- The ternary labels are stored in 15-bit slots, vertex zero first.
private def code (i : ℕ) : ℕ :=
  (0x92d65d6c2adb5a926fb1fdc9c7a1217cf2afd60f290892cbf0ac6431b5f17b36e31c7bdc79770ce635588bab9b74e308243a0ca7954d2c8056969c6b59be7c5c76ca8295aba8c6649dba9564b6879d954be3d7ebb299dd9bc52178d304c6464b507793e4046116c7f1863aa2e6197af8b2c0ab91da68969b412220acc109b8164e708fdd5390e92a5adfbd735b0997f0e7ced0b4c69b71831755cc3b7c589b2e5d5b7fba4d3103184522e8d957692648ca45991d5f5ebed6065a0258bf2f984859984b53fac654bfe906582932385264ac6116aac81d537cb577a170efe1e8c0a17de24b6c976a1ff8ee621863e0b12f70863145bacad0385570a1cbc8b033168720e425cb0f329827d0649a85915ce319962bdba7786e261ecadec1c159163c8658db89160423895d0b8fe793061e256b1c1af43865a0e584c6b33846e8a6107cb6949e658ecc85ac858c1661a470090d15a4f1ab5276be7396432d44829bdf51e1ef2c580dbaad3d5713acba494d357130c5dadd88192b86f865f21ca31737b091653f9d675bb65fad6a587777b42611566685a37aef176dd8096652016d46471596958772ed3d894a1c98f7704de42ea127715ea80d0bda8bf406f248e3efb0f96336a76544aa19f619e29ae4b8a0fd62e2dadd5a990e36546f78cff7c3832b3242b61c4c58d38b316c5936bf81818a87e49e292a56432e0c6467b0ab6fd31d84586b6ed7116caed5409617 >>> (15*i)) % 32768

private def valid (p : ℕ) : Bool :=
  nineValid (nineMono (code (idx p 0))) (nineMono (code (idx p 1)))
    (nineMono (code (idx p 2))) (nineMono (code (idx p 3)))

-- A symbol is the binary linear form for one of the 280 marks, in a
-- 31-variable basis.  Unlisted variables retain their original names.
private def symbol (i : ℕ) : ℕ :=
  if i < 280 then (0xa1786642d21e5114f14368d89091136eec0505be5a9076d45d7e6e1c637e215869418dda113b06aa7d11d04efcabfda22fd47e1460d01fc44206211637d1e896dafc84c60b7c20420afdaed007edbed407ea3ed81e4b701e5606a902b9d254ec6131b15219af98920af908ccbcd613e441eaf66a39edb1bc5644a888b6ab15a62144e6d27a65388072fbe6d693ea73683a177dd0d7a0e37222963ed2751b0e929f7bede6b694736ae77aa3b8f3c1cb7ac1e8bb667587c794751b18cad8a1246630c1205e3697b3864e90f450213af6c4593808da4ac4b9d40d82afde14008684c454727c637bb8d05cebf6d6e2ba1de445c46ec07587269848c456ccc387ab6cebe89d72fb6c36c6daa0eb7ed73e25a8609076cced386522eda48a38af7b4b52d701c0228b7844029a435b7684048020f37f0b54e2df6b3284031028d3094010d205adaa8b5862b6f8a1cf1ab9ea4578e77653242d4b1de0d5ead2da92649db2d7e2d2daf14f77f2864b0d80d8e3e6febc4f7df286dac568863ac688e64eb3a4cb7b43a4cd3fe538a294f3fed5ebf6fa823156b2faad4e36a5fcc39edd655a168c903bdadd7e4c0caa1b067ad2870efa83eea8ecaa0000648d34e39e8dadb54c5d7e480c597ac90008949e9653bf0104612ac8fc2bbfee1e0d00100407ee98c83e004b4403ee98cc0c959e96497ee8fc6bef19824feb307e6490f880317b9e6e13efee1c4f0e338a3e007380337e38cc3091d72e05c47e60377529fa167b0d9e2a0000002e0010001e7b038a4a908040142f903a040f903a45eb787e6c2ad6ec7c9408b24f9f107a089ede5e189ec1345cbab04c589e31445701df5a6f048ac87f7ae9446c548a4a7a00cf5a6490d04054555d94579aa0487c700b424d0008003deec51814545d941654538004eb93ca3295d6923a04004224bfce5e379aad1c380556d2179aa3081805a6a20d00000007e4e84401d0f8500134101401380ffe01dfea5a01e4e844019ece5a017a261e01ebf8ce010c1d6a01a4e86401430dc0004229c000135f1200adb54c00bede5e007e4b4c006d371600133d92000c1f6a00764b44002301100034fdea00001f6a0017900800125fa200bfde4e00ad93fc00ad816c009156d200bfce5e00ef37d600a4816c0090f0700091d6d000a5a54c00ef35560034f39a003c638c007e638c006f371e001b7f12001480000005a6a20042b6aa0024810800746004007e60040050ef18006f3616003156b2002f1e1e00115692000f100a000710080007c0780007801c0005a54c0004810c0004cf18000556d0000240c80002234000015690000124000000f0700000ef18000070300000690800003020000028080000169000000e140000061000000340000000c80000006480000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002000000010000000080000000400000002 >>> (32*i)) % 4294967296 else 1 <<< (i+1)

private def bit (p k : ℕ) : ℕ := symbol (idx p k)

-- The three lower indices in each rule supply the other directions of
-- a plane.  Their parity determines the new direction.
private def rule (i : ℕ) : ℕ :=
  i + (((0x80119085783a941107511916f127703e2511500393f1004c0a1a3e3b43422888680a1031714216e2c84098db0812a0610da1dc11264f1ec11609d82044270450c08d08481184da257f9fcbaff382f1fe2148899f29a0fbe506357cb5cc8f92a9b9f250403e5ea71073d462df7a81d48f542809e01135bc1704d4b3c05cf01c2d4a6f03d019d8ba443b094db76124ec477613188e21eb19c495303893e67713001ee2179f5c4563cb88a2747126c6ee24b979c4d914861b28927b65063c6c9515ed900289b28b13364b6aa6c89542d92e9dc54d2589451cd234b48d61f691d45ad2381c9a42e202a1a495640e53ec8279e59010640d51447642088cc84e32102582bb20385d64261907a251d00ebf2b2497e0441afd1c605fa00c4bf17a4d7eb218afc24185f96912bf4d8fd76083c2ece4bb1411576994facc78745980d66114511d667c2aacd38965983890b30e2ccf4150f060721e3e93c3c713007906674e87864a70f0243c6151078d0a44f0784c8f0f07c3c4650878ba6c0c8c54c224d9cd3a190795146732023144764f98c889f4a27832014f090ee2a4627046894e151287d4a2086c9407a1c7a943d10128184a07092794a004b69436244628a48890d691398f91c63421bcb68e0ca38160d461f0b88c3da182e8a0a06d141d33224de6443970368743194e62340a10a81b4207454820ca087c80121c0de8010910367f0c990fa243e9d43a7218074e2383b0741e1d370843a653b874146c379d02e230c1d4b67139998e6700d1c8926f0c0b0321c269b8461c15070da5b0d9ac801a0d86434170c998304c340d00c682c12cca2e159942a06318d87a6316028c6492605c60080b9609617138ac2e5f2d9140e2b2e934a25916140b2281d1645c442c89cac46181583e382b0ec640a290e45a521f04ca42e201484e510313c4c38251141e4a260fc064c038f098241d8802c430f8587c1315058822f0b0502c321d0584245198d888100a8206e431e8948441148d88037140fc6a151e8cc723d118ec24101e0e80c37098a42a251c05408141b8504636098005800090d4182a1a0343e33110b46405158c41a2318030521102844580d10040181010834480f0603c1205070a0440e138344c03068940e0c0202c180a010880c0b110280208018240a08038140c02028100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (27*i)) % 134217728) <<< 9)

private def well (i : ℕ) : Bool :=
  let p := rule i
  (symbol i == 1 <<< (i+1)) ||
    (valid p && idx p 0 == i && decide (idx p 1 < i) && decide (idx p 2 < i) &&
      decide (idx p 3 < i) && symbol i == symbol (idx p 1) ^^^ symbol (idx p 2) ^^^ symbol (idx p 3))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma well_all : (List.range 280).all well = true := by decide +kernel

private def Law (f : ℕ → Bool) : Prop :=
  ∀ p, valid p = true →
    (f (idx p 0) ^^ f (idx p 1) ^^ f (idx p 2) ^^ f (idx p 3)) = false ∧
      ((f (idx p 0) ^^ f (idx p 1)) || (f (idx p 0) ^^ f (idx p 2))) = true

private lemma ev_symbol (f : ℕ → Bool) (law : Law f) (i : ℕ) (hi : i < 512) :
    ev f (symbol i) = f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have unit : ev f (1 <<< (i+1)) = f i := by
      unfold ev
      rw [dot_bit, if_pos (by omega)]
      simp
    by_cases small : i < 280
    · have h := List.all_eq_true.mp well_all i (List.mem_range.mpr small)
      simp only [well, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨⟨⟨⟨hv, he⟩, h1⟩, h2⟩, h3⟩, heq⟩
      · rw [h]; exact unit
      have eq := (law _ hv).1
      rw [he] at eq
      rw [heq, ev_add, ev_add, ih _ h1 (h1.trans hi), ih _ h2 (h2.trans hi), ih _ h3 (h3.trans hi)]
      exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ c ^^ d) = false →
        (b ^^ c ^^ d) = a) _ _ _ _ eq
    · simpa only [symbol, if_neg small] using unit

private lemma ev_bit (f : ℕ → Bool) (law : Law f) (p k : ℕ) :
    ev f (bit p k) = f (idx p k) :=
  ev_symbol f law _ (Nat.mod_lt _ (by decide))

private def eqRow (p : ℕ) := bit p 0 ^^^ bit p 1 ^^^ bit p 2 ^^^ bit p 3
private def firstPair (p : ℕ) := bit p 0 ^^^ bit p 1
private def secondPair (p : ℕ) := bit p 0 ^^^ bit p 2
private def pivot (p : ℕ) : ℕ := 1 <<< (p >>> 36)

private def Laws (valid : ℕ → Bool) (f : ℕ → Bool) : Prop :=
  ∀ p, valid p = true →
    ev f (eqRow p) = false ∧ (ev f (firstPair p) || ev f (secondPair p)) = true

-- A substitution is sound whenever the row added has value zero.
-- Its trigger bit can be arbitrary, including a redundant one.
private abbrev Tape := List (ℕ × ℕ)

private def sound (f : ℕ → Bool) (s : Tape) := ∀ r ∈ s, ev f r.2 = false

private lemma add_sound {f : ℕ → Bool} {s : Tape} (h : sound f s) (k w : ℕ)
    (hw : ev f w = false) : sound f ((k, w) :: s) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hw
  · exact h a ha

private def reduceRow : Tape → ℕ → ℕ
  | [], w => w
  | (k, u) :: s, w =>
    let r := reduceRow s w
    if r &&& k == 0 then r else r ^^^ u

private lemma reduceRow_sound (f : ℕ → Bool) (s : Tape) (w : ℕ) (h : sound f s) :
    ev f (reduceRow s w) = ev f w := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨k, u⟩
    have hu : ev f u = false := h (k, u) (by simp)
    have hi := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [reduceRow]
    split
    · exact hi
    · rw [ev_add, hu, hi, Bool.xor_false]

private def setup (valid : ℕ → Bool) : List ℕ → Tape
  | [] => []
  | p :: ps =>
    let s := setup valid ps
    (pivot p, reduceRow s (if valid p then eqRow p else 0)) :: s

private lemma setup_sound (valid : ℕ → Bool) (f : ℕ → Bool) (h : Laws valid f) (ps : List ℕ) :
    sound f (setup valid ps) := by
  induction ps with
  | nil => simp [setup, sound]
  | cons p ps ih =>
    rw [setup]
    apply add_sound ih
    rw [reduceRow_sound _ _ _ ih]
    split
    · exact (h p ‹_›).1
    · exact ev_zero _

-- The first two pair differences cannot both vanish.  When either
-- vanishes or the two are equal, their bitwise union evaluates to one.
private def forceRow (valid : ℕ → Bool) (s : Tape) (p : ℕ) : ℕ :=
  let a := reduceRow s (firstPair p)
  let b := reduceRow s (secondPair p)
  if valid p && (a == 0 || b == 0 || a == b) then a ||| b else 1

private lemma forceRow_sound (valid : ℕ → Bool) (f : ℕ → Bool) (h : Laws valid f)
    (s : Tape) (hs : sound f s) (p : ℕ) : ev f (forceRow valid s p) = true := by
  unfold forceRow
  dsimp only
  split
  · rename_i he
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
    have hp : (ev f (reduceRow s (firstPair p)) || ev f (reduceRow s (secondPair p))) = true := by
      rw [reduceRow_sound _ _ _ hs, reduceRow_sound _ _ _ hs]
      exact (h p he.1).2
    rcases he.2 with (ha | hb) | heq
    · simpa [ha, ev_zero] using hp
    · simpa [hb, ev_zero] using hp
    · simpa [heq] using hp
  · exact ev_one _

private inductive Tree where
  | stop (p : ℕ)
  | move (p : ℕ) (next : Tree)
  | fork (i w : ℕ) (left right : Tree)

private def verify (valid : ℕ → Bool) : Tree → Tape → Bool
  | .stop p, s => forceRow valid s p == 0
  | .move p t, s => verify valid t ((pivot p, forceRow valid s p ^^^ 1) :: s)
  | .fork i w l r, s =>
      verify valid l ((1 <<< i, w) :: s) && verify valid r ((1 <<< i, w ^^^ 1) :: s)

private lemma verify_sound (valid : ℕ → Bool) (f : ℕ → Bool) (h : Laws valid f)
    (t : Tree) (s : Tape) (hs : sound f s) (ok : verify valid t s = true) : False := by
  induction t generalizing s with
  | stop p =>
    have hp := forceRow_sound valid f h s hs p
    rw [verify, beq_iff_eq] at ok
    rw [ok, ev_zero] at hp
    contradiction
  | move p t ih =>
    rw [verify] at ok
    refine ih _ (add_sound hs _ _ ?_) ok
    rw [ev_add, ev_one, forceRow_sound valid f h s hs p]
    rfl
  | fork i w l r il ir =>
    rw [verify, Bool.and_eq_true] at ok
    cases hw : ev f w with
    | false => exact il _ (add_sound hs _ _ hw) ok.1
    | true =>
      refine ir _ (add_sound hs _ _ ?_) ok.2
      rw [ev_add, ev_one, hw]
      rfl

-- Each number is [pivot | index 3 | index 2 | index 1 | index 0].
-- The indices occupy 9 bits each.  Setup processes the list from the right.
set_option maxRecDepth 4096 in
private def rows : List ℕ :=
  [1993472612460, 2163204261996, 2080283314284, 1879639366764]

-- A fork checks both values of one affine form.  Moves use one plane
-- to deduce a value, and a stop requires an actual contradiction.
set_option maxRecDepth 4096 in
private def derivation : Tree :=
  .fork 25 48903896
    (.move 1948358843500 (.fork 26 83893784
      (.move 1581272631415 (.move 1377003969757 (.stop 18941876907)))
      (.fork 23 9524883
        (.move 1407290017900 (.move 1237668928683 (.fork 17 200713
          (.move 1536711491180 (.move 835842344556 (.move 724394910891 (.move 208777119905 (.fork 6 69
            (.move 1668517070850 (.stop 19199761419))
            (.move 1461433539074 (.stop 18261287947)))))))
          (.fork 3 13
            (.move 895016621687 (.move 1316859510903 (.move 858612646109 (.fork 6 68
              (.move 1461433539074 (.move 774210602657 (.stop 33964012546)))
              (.move 481709015042 (.stop 26221756560))))))
            (.fork 12 4101
              (.move 689813457057 (.stop 4617012906))
              (.fork 6 69
                (.move 1461433539074 (.move 1520973945858 (.move 1668467203083 (.move 930327136267 (.move 770836339856 (.move 1317128210576 (.move 509548042753 (.fork 10 1556
                  (.move 347648381036 (.stop 30523839596))
                  (.fork 14 16400
                    (.move 297348654829 (.move 1108172471533 (.move 652456598253 (.stop 20686150325))))
                    (.fork 15 32773
                      (.move 568739620391 (.move 362568772278 (.move 1104087378478 (.move 294133696274 (.move 621854917284 (.stop 17231299775))))))
                      (.move 566718752351 (.move 289809130107 (.move 1114431891109 (.move 367803302495 (.stop 2583284406)))))))))))))))
                (.move 481709015042 (.move 1474170732652 (.stop 28455868637)))))))))
        (.fork 18 294913
          (.move 1376994073207 (.move 208772865245 (.fork 21 2765717
            (.move 1105337374884 (.move 582703910564 (.stop 18989579314)))
            (.fork 16 87698
              (.move 512098058348 (.move 412924647532 (.move 1521015961771 (.move 1315368736939 (.move 1033353309258 (.move 346147548716 (.move 989516016752 (.fork 9 768
                (.move 582703910564 (.move 168488703009 (.stop 7803251745)))
                (.move 583106061023 (.fork 24 16777219
                  (.move 905606146156 (.move 827995991660 (.move 785096919713 (.move 1170849794209 (.move 689793475754 (.move 156638714891 (.stop 14922095760)))))))
                  (.move 775146456695 (.move 908281785975 (.move 847087212577 (.move 1174008545375 (.fork 10 1027
                    (.move 299760909932 (.stop 30627961585))
                    (.move 276541331063 (.stop 30494266609)))))))))))))))))
              (.move 1336692829303 (.move 1542448879735 (.move 421462318082 (.stop 30665979905))))))))
          (.fork 24 16777280
            (.move 1524081436780 (.move 827995991660 (.move 775146456695 (.move 225358191627 (.fork 6 69
              (.move 1461405370017 (.move 705893779564 (.stop 14934680577)))
              (.move 1187480733698 (.move 1473632851052 (.stop 28484621482))))))))
            (.fork 3 13
              (.move 1454556664541 (.move 930461265629 (.move 861582674603 (.fork 6 69
                (.move 1403572210337 (.move 759959212705 (.move 344183909025 (.move 1542494147745 (.move 1187480733698 (.move 712077770348 (.stop 1657880746)))))))
                (.move 1329878541473 (.stop 26087608321))))))
              (.fork 12 4161
                (.move 775114005515 (.stop 18931533456))
                (.fork 17 196677
                  (.move 1536711491180 (.move 895016621687 (.move 449548680865 (.move 1452254469122 (.move 793123049474 (.move 495936139425 (.move 1408368459997 (.move 689813457057 (.move 362798399146 (.move 1325819855018 (.fork 14 16914
                    (.move 1105337374884 (.move 566706357924 (.move 162281164452 (.stop 14920263333))))
                    (.fork 9 528
                      (.move 1132846196233 (.move 551378231329 (.stop 1621892617)))
                      (.fork 16 65812
                        (.move 583096204321 (.move 309287058977 (.stop 33354442402)))
                        (.move 557559065633 (.stop 33343434393)))))))))))))))
                  (.fork 14 26628
                    (.move 640928782369 (.move 550429003297 (.stop 22461663783)))
                    (.fork 11 2112
                      (.move 1542352327788 (.move 1447004008556 (.move 1338153478877 (.move 297348654829 (.move 640892286617 (.move 895140030105 (.move 1408363779745 (.stop 30665979905))))))))
                      (.fork 6 69
                        (.move 1329878541473 (.move 1385578987639 (.stop 20149797034)))
                        (.move 1520973945858 (.move 481709015042 (.move 344269536769 (.move 1452791077889 (.fork 10 1557
                          (.move 1309721055340 (.move 1385598158444 (.move 914601298039 (.move 640897604617 (.stop 36683259913)))))
                          (.move 1408353547266 (.move 1330532143618 (.fork 16 74517
                            (.move 922478558370 (.move 622546964644 (.stop 34698829886)))
                            (.move 550438199858 (.move 624301037732 (.move 286194984612 (.move 168443388068 (.move 1036569591903 (.move 899448939632 (.stop 33207730230))))))))))))))))))))))))))
    (.fork 28 360363673
      (.move 1592800913516 (.fork 26 92161369
        (.move 1526757076599 (.move 1668467203083 (.stop 18931533456)))
        (.fork 10 1556
          (.move 1523037111916 (.move 760480286209 (.fork 20 1544205
            (.move 1652629712492 (.move 1256182793847 (.move 829250733738 (.move 1472258226346 (.move 922502935671 (.move 1198754944108 (.stop 28484621482)))))))
            (.move 1653162438764 (.move 1274063205377 (.move 240137355485 (.move 1317906686978 (.move 902498655234 (.move 833802283169 (.move 1472258749559 (.stop 29149214890)))))))))))
          (.fork 22 8274765
            (.move 1652629712492 (.move 828528717932 (.move 1461808023660 (.move 1256182793847 (.move 914601298039 (.move 774210602657 (.move 490181794818 (.move 413041526903 (.stop 1613253122)))))))))
            (.fork 11 2056
              (.move 1408353547266 (.move 894966450690 (.move 1317906686978 (.move 490181794818 (.move 833802283169 (.move 1649992108151 (.move 412989538306 (.move 1461808023660 (.move 1261833584236 (.move 210775443114 (.stop 18955184139)))))))))))
              (.fork 24 17076297
                (.move 1472258226346 (.move 210775443114 (.move 1384060136106 (.move 423764513501 (.move 828678689441 (.stop 18955184139))))))
                (.move 225136647389 (.move 1325834512385 (.fork 12 4101
                  (.move 1240874666615 (.move 495936139425 (.move 1461808023660 (.move 1187480733698 (.stop 4616226987)))))
                  (.move 413041526903 (.move 1461405370017 (.move 902521759905 (.move 1405009926263 (.move 1274182401697 (.move 347648381036 (.move 1205293871274 (.fork 14 17280
                    (.move 566706357924 (.move 1125486439588 (.move 484968265380 (.stop 721771685))))
                    (.fork 16 65683
                      (.move 514390779554 (.move 171460796578 (.stop 15845301883)))
                      (.move 558406393055 (.move 634373631538 (.move 1039398627861 (.fork 4 18
                        (.move 143264700580 (.stop 20824302266))
                        (.move 149575046820 (.stop 33207730230))))))))))))))))))))))))
      (.fork 23 13885561
        (.move 1811589398124 (.move 1447160008812 (.fork 15 32770
          (.move 1511848942665 (.move 835924532319 (.move 287378245193 (.move 1188536793161 (.move 904666348188 (.stop 44169372))))))
          (.fork 22 4326041
            (.move 904666348188 (.move 835924532319 (.stop 44169372)))
            (.move 903597921998 (.fork 24 16980024
              (.move 1385598158444 (.move 855157560428 (.move 1271378740900 (.stop 34387589894))))
              (.fork 12 5761
                (.move 1393088546924 (.move 344205170796 (.move 1270172716617 (.stop 18721062094))))
                (.fork 18 458766
                  (.move 724426587809 (.move 627643852961 (.move 1309715026593 (.stop 9413355062))))
                  (.move 691810994347 (.move 509515008144 (.move 1132822146669 (.move 984539868712 (.move 639683931854 (.fork 4 20
                    (.move 413041526903 (.stop 672677890))
                    (.move 1383577008299 (.move 431258737323 (.move 1177365594256 (.move 774845777552 (.move 1331757854379 (.move 568682731743 (.move 239450563825 (.fork 2 7
                      (.move 346201922167 (.stop 1663424119))
                      (.move 364711306785 (.stop 36683259913))))))))))))))))))))))))
        (.fork 22 4372142
          (.move 1452791077889 (.move 1806870849537 (.move 767345589761 (.move 1194318712833 (.fork 19 524293
            (.move 848842204321 (.stop 9688065035))
            (.fork 15 36882
              (.move 844784575241 (.move 1125460018197 (.move 902498099221 (.move 627643852961 (.stop 10110432521)))))
              (.fork 12 4101
                (.move 902521759905 (.move 1274182401697 (.move 287378245193 (.move 631010071704 (.move 233959716988 (.fork 8 258
                  (.move 148729764959 (.stop 12231904863))
                  (.move 1109622060297 (.fork 10 1026
                    (.move 1667966453868 (.move 1403539272823 (.stop 21248100471)))
                    (.fork 5 37
                      (.move 138046740588 (.move 1652629712492 (.move 511560176748 (.stop 19249629186))))
                      (.move 412903385761 (.move 1649992108151 (.move 1376994073207 (.move 140037661866 (.stop 718347435))))))))))))))
                (.move 1255905765387 (.move 904109260299 (.move 573961732703 (.move 1123717805077 (.move 622548548175 (.fork 4 18
                  (.move 214792512723 (.stop 19478189321))
                  (.move 137459407945 (.fork 24 16778432
                    (.move 1385598158444 (.move 719732965387 (.stop 28478670992)))
                    (.fork 20 1048578
                      (.move 689799305847 (.stop 32538198027))
                      (.move 512098058348 (.move 971781541030 (.move 698134928037 (.fork 5 34
                        (.move 412924647532 (.stop 16950544036))
                        (.move 431549073015 (.stop 14922095760))))))))))))))))))))))
          (.fork 19 528384
            (.move 1810914878625 (.stop 26092589579))
            (.fork 12 4101
              (.move 1452277573793 (.move 1823938215585 (.move 225113614347 (.fork 24 17082496
                (.move 708442867831 (.move 413041526903 (.move 1267570972791 (.move 1183159692919 (.move 511701996705 (.stop 4617012906))))))
                (.move 1411589678251 (.move 1248140034167 (.move 1170829812906 (.move 895016621687 (.stop 9134489744)))))))))
              (.fork 3 13
                (.move 1455345640450 (.stop 11447653085))
                (.fork 26 85428225
                  (.move 1385598158444 (.move 1239569270945 (.move 1194472107019 (.move 930465821697 (.fork 24 18892130
                    (.move 483640875639 (.move 1474170732652 (.stop 29149738103)))
                    (.fork 7 192
                      (.move 1474170732652 (.move 430641388034 (.move 717718606956 (.move 757577668215 (.move 344322050167 (.fork 9 768
                        (.move 1132852018209 (.move 967898421412 (.stop 5789740606)))
                        (.fork 8 273
                          (.move 1132846196233 (.move 986914885284 (.stop 1621892617)))
                          (.fork 16 65540
                            (.move 967898421412 (.move 309306066596 (.stop 5820746914)))
                            (.move 988047486116 (.stop 5789740606))))))))))
                      (.fork 21 2116928
                        (.move 966144348324 (.move 647645731361 (.move 1128636988578 (.move 284586773670 (.move 143264700580 (.stop 34648724633))))))
                        (.fork 2 7
                          (.move 431517875882 (.move 717718606956 (.move 344205170796 (.move 759276514924 (.move 1053945620041 (.move 981056480807 (.stop 24204328063)))))))
                          (.fork 11 3379
                            (.move 984526166049 (.move 708308690465 (.move 630577726497 (.stop 9150444071))))
                            (.move 716353138185 (.move 655830651913 (.move 553650810988 (.move 413980284535 (.move 344183909025 (.move 1132852018209 (.stop 7786229308))))))))))))))))
                  (.fork 24 18318993
                    (.move 705893779564 (.move 759809241196 (.move 499332695713 (.fork 17 196677
                      (.move 1407290017900 (.move 374121223276 (.move 1256200210434 (.stop 2614435037))))
                      (.fork 8 375
                        (.move 1391340078756 (.move 1467951222436 (.stop 37335469733)))
                        (.move 1389309798053 (.move 1447712069797 (.move 1049510940255 (.move 309269204575 (.stop 18320762037))))))))))
                    (.fork 21 3465237
                      (.move 922511568393 (.move 724550128649 (.move 1386000782502 (.move 1187709293833 (.move 1267585299209 (.move 993242747943 (.move 1034309440786 (.move 768058393841 (.move 512098058348 (.move 648999130220 (.move 374620154999 (.stop 9710404873))))))))))))
                      (.fork 18 370343
                        (.move 1383022270626 (.move 1176837581333 (.move 1039426233555 (.move 768146148959 (.move 562016654547 (.move 993095445623 (.move 637676306090 (.move 1117836155394 (.move 423768222890 (.stop 18288002712))))))))))
                        (.fork 17 198966
                          (.move 1407724103177 (.stop 37365261419))
                          (.fork 20 1132181
                            (.move 1132866070178 (.stop 8218810475))
                            (.move 1102061792812 (.move 1064808227455 (.fork 8 404
                              (.move 922502935671 (.move 786937015415 (.move 655538057386 (.stop 28454288549))))
                              (.move 637676306090 (.move 971743275690 (.move 914567482539 (.move 490735016107 (.move 776992988837 (.move 698130432735 (.move 430641388034 (.stop 36920712348)))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma checked : verify valid derivation (setup valid rows) = true := by
  decide +kernel

-- A Boolean quadruple with no three equal entries has exactly two of
-- each kind.  In particular the parity and first-three tests both hold.
private lemma splitVote : ∀ a b c d : Bool,
    (¬ ∃ t : Bool, 3 ≤ ((Finset.univ : Finset (Fin 4)).filter fun i =>
      (![a, b, c, d] : Fin 4 → Bool) i = t).card) →
    (a ^^ b ^^ c ^^ d) = false ∧ ((a ^^ b) || (a ^^ c)) = true := by
  decide

end NineXor

open NineXor in
lemma nine_cert : ∀ g : (Fin 9 → Fin 3) → Bool,
    ∃ c : Fin 4 → Fin 9 → Fin 3,
      (∀ x y : Fin 9, x ≠ y → ∃! i, c i x = c i y) ∧
      ∃ b, 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i => g (c i) = b)).card := by
  intro g
  by_contra hn
  let f (i : ℕ) := g (nineColor (code i))
  have raw : Law f := by
    intro p ok
    apply splitVote
    rintro ⟨t, ht⟩
    let c : Fin 4 → Fin 9 → Fin 3 :=
      ![nineColor (code (idx p 0)), nineColor (code (idx p 1)),
        nineColor (code (idx p 2)), nineColor (code (idx p 3))]
    have ec : ∀ i : Fin 4, g (c i) = (![f (idx p 0), f (idx p 1),
        f (idx p 2), f (idx p 3)] : Fin 4 → Bool) i := by
      simp [Fin.forall_fin_succ, c, f]
    apply hn
    refine ⟨c, nineValid_spec _ _ _ _ ok, t, ?_⟩
    simp only [ec]
    exact ht
  have law : Laws valid f := by
    intro p ok
    simp only [eqRow, firstPair, secondPair, ev_add, ev_bit f raw]
    exact raw p ok
  exact verify_sound valid f law derivation _ (setup_sound valid f law rows) checked

theorem OMA.solution : OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1_H1_R1.H1 := by
  exact nine_cert
