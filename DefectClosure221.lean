import Corner.Main
import Corner.Clearance

/-!
# Defect-type (time-shift) closure theorem and the 221-black candidate

Generated 2026-12-23 by gen_defect.py from DefectClosure297.lean
(general closure theorem, sections 1-5, reused verbatim; candidate
section re-instantiated). Formalization on top of Gundersen's Lean development
(`lean-repro/repo/lean`, tag v1.0.1, Lean/Mathlib v4.19.0), whose build was
reproduced locally with only the standard axioms
(propext / Classical.choice / Quot.sound).

Coordinates: `Corner.pose`/`Corner.colors` use the paper coordinates of
Appendix A (reference start `origin = ((-8,40),(0,1))`, north).  The
221-black candidate of `v57-h221.json` is given in the same paper
coordinates.  Provenance (attribution): H221 is a half-plane splice
(x + y <= -12 side from the K230 seed reconstructed from Kawaguchi's
public Wolfram Community post; the other side from Quintet's Q231 seed).
It is NOT a fully original configuration; see search-v56.md/search-v57.md.
Start `(7,-15)` facing north, i.e. physical position `(15,-55)`
in `Challenge.lean` coordinates.  Its black set is encoded below as the
bit mask `mask221` in the `Corner.Bits` window `[-50,50]^2`
(`idx (x,y) = (y+50)*101 + (x+50)`); the same encoding of the 741 reference
board reproduces `Corner.initialMask` exactly (checked externally), and
`cand221_card` proves in Lean that the encoded board has 221 black cells.

Contents:
1. `runFrom`: trajectories from an arbitrary initial state (Challenge's
   `run` only starts at `(0,0)` north, which does not fit the candidate).
2. `couple`: two trajectories with equal pose and a defect set that is
   never read stay coupled forever (pose, defect and turn sequence).
3. `closure_couple`: the general closure criterion for an arbitrary
   partner map `g` and read-set family `V` with `g (V (m+1)) ⊆ V m`.
   The time shift is the freedom `tStar ≠ tauStar`; Euclidean conjugation
   enters by instantiating `V`/`g` with conjugates (see `fTrans`).
4. Seed specialization using Gundersen's `comparison`
   (`T (k+1) z = T k (f z)`, i.e. Lemma 2) and `covers`/`walk`.
5. The 221 candidate: finite checks by `decide +kernel` in the style of
   `Corner.Bits`/`Corner.DotTest` (no `native_decide`, no extra axioms):
   simulation for 20114 steps to exact synchronization at `origin`,
   closure of the defect inside an explicit mask `Smask221`, and
   `Smask221` disjoint from the lap-0 read positions.
-/

namespace DefectClosure
open Corner Ant Bits

/-! ## 1. Trajectories from an arbitrary initial state -/

/-- Trajectory of an arbitrary initial state; `run B₀ t` is the special
case `runFrom ⟨B₀, (0,0), 0⟩ t`. -/
def runFrom (s : State) (t : Nat) : State := step^[t] s

theorem runFrom_zero (s : State) : runFrom s 0 = s := rfl

theorem runFrom_succ (s : State) (t : Nat) :
    runFrom s (t + 1) = step (runFrom s t) :=
  Function.iterate_succ_apply' step t s

theorem runFrom_succ' (s : State) (t : Nat) :
    runFrom s (t + 1) = runFrom (step s) t :=
  Function.iterate_succ_apply step t s

theorem run_eq_runFrom (B₀ : Finset Cell) (t : Nat) :
    run B₀ t = runFrom ⟨B₀, (0, 0), 0⟩ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom_succ]; exact congrArg step ih

/-- Board difference of two states, in paper coordinates. -/
def defect (a b : State) : Set Cell := {z | colors a z ≠ colors b z}

/-! ## 2. The coupling lemma (time shift is `tStar ≠ tauStar`) -/

/-- If two trajectories have the same pose at times `tStar`/`tauStar`
(no relation between the two times is required) and the reference
trajectory never reads a defect cell afterwards, then poses, defect and
turn letters agree forever after the shift. -/
theorem couple {s0 r0 : State} {tStar tauStar : Nat}
    (hpose : pose (runFrom s0 tStar) = pose (runFrom r0 tauStar))
    (hmiss : ∀ s, (pose (runFrom r0 (tauStar + s))).1 ∉
      defect (runFrom s0 tStar) (runFrom r0 tauStar)) :
    ∀ s, pose (runFrom s0 (tStar + s)) = pose (runFrom r0 (tauStar + s)) ∧
      defect (runFrom s0 (tStar + s)) (runFrom r0 (tauStar + s)) =
        defect (runFrom s0 tStar) (runFrom r0 tauStar) ∧
      turn (runFrom s0 (tStar + s)) = turn (runFrom r0 (tauStar + s)) := by
  have inv : ∀ s, pose (runFrom s0 (tStar + s)) =
        pose (runFrom r0 (tauStar + s)) ∧
      defect (runFrom s0 (tStar + s)) (runFrom r0 (tauStar + s)) =
        defect (runFrom s0 tStar) (runFrom r0 tauStar) := by
    intro s
    induction s with
    | zero => exact ⟨by simpa using hpose, by simp⟩
    | succ s ih =>
      obtain ⟨hp, hd⟩ := ih
      have hz : (pose (runFrom r0 (tauStar + s))).1 ∉
          defect (runFrom s0 (tStar + s)) (runFrom r0 (tauStar + s)) := by
        rw [hd]; exact hmiss s
      have hcol : colors (runFrom s0 (tStar + s))
            (pose (runFrom s0 (tStar + s))).1 =
          colors (runFrom r0 (tauStar + s))
            (pose (runFrom r0 (tauStar + s))).1 := by
        rw [hp]
        exact Classical.byContradiction fun hne => hz hne
      obtain ⟨-, hpose1, hcol1⟩ := one_step (runFrom s0 (tStar + s)) hcol
      obtain ⟨-, hpose2, hcol2⟩ := one_step (runFrom r0 (tauStar + s))
        (b := colors (runFrom r0 (tauStar + s))
          (pose (runFrom r0 (tauStar + s))).1) rfl
      have e1 : tStar + (s + 1) = (tStar + s) + 1 := by omega
      have e2 : tauStar + (s + 1) = (tauStar + s) + 1 := by omega
      constructor
      · rw [e1, e2, runFrom_succ, runFrom_succ, hpose1, hpose2, hp]
      · rw [e1, e2, runFrom_succ, runFrom_succ, ← hd]
        ext q
        have hzz : (pose (runFrom s0 (tStar + s))).1 =
            (pose (runFrom r0 (tauStar + s))).1 := congrArg Prod.fst hp
        simp only [defect, Set.mem_setOf_eq, hcol1, hcol2, Corner.flip, hzz]
        split <;> cases h1 : colors (runFrom s0 (tStar + s)) q <;>
          cases h2 : colors (runFrom r0 (tauStar + s)) q <;> simp [h1, h2]
  intro s
  obtain ⟨hp, hd⟩ := inv s
  refine ⟨hp, hd, ?_⟩
  have hz : (pose (runFrom r0 (tauStar + s))).1 ∉
      defect (runFrom s0 (tStar + s)) (runFrom r0 (tauStar + s)) := by
    rw [hd]; exact hmiss s
  have hcol : colors (runFrom s0 (tStar + s))
        (pose (runFrom s0 (tStar + s))).1 =
      colors (runFrom r0 (tauStar + s))
        (pose (runFrom r0 (tauStar + s))).1 := by
    rw [hp]
    exact Classical.byContradiction fun hne => hz hne
  obtain ⟨ht1, -, -⟩ := one_step (runFrom s0 (tStar + s)) hcol
  obtain ⟨ht2, -, -⟩ := one_step (runFrom r0 (tauStar + s))
    (b := colors (runFrom r0 (tauStar + s))
      (pose (runFrom r0 (tauStar + s))).1) rfl
  rw [ht1, ht2]

/-! ## 3. General closure criterion -/

/-- Iterating the partner inclusion `g (V (m+1)) ⊆ V m`. -/
theorem partner_iterate {V : Nat → Set Cell} {g : Cell → Cell}
    (hpartner : ∀ m z, z ∈ V (m + 1) → g z ∈ V m) :
    ∀ i k z, z ∈ V (k + i) → g^[i] z ∈ V k
  | 0, k, z, h => by simpa using h
  | i + 1, k, z, h => by
    have h1 : g z ∈ V (k + i) := hpartner (k + i) z (by
      rwa [show k + (i + 1) = (k + i) + 1 from by omega] at h)
    have h2 := partner_iterate hpartner i k (g z) h1
    rwa [Function.iterate_succ_apply]

/-- **General defect closure theorem (shift + conjugation ready).**
The reference trajectory is arbitrary (`r0`), the read sets `V m` and
partner map `g` are arbitrary subject to the partner inclusion, the
candidate synchronizes in pose at `tStar` with the reference at
`tauStar` (time shift allowed), every future reference read cell lies in
some `V m` with `m ≥ k`, and the `g`-closure of the defect avoids `V k`.
Then the candidate follows the reference forever after the shift. -/
theorem closure_couple {s0 r0 : State} {tStar tauStar k : Nat}
    {V : Nat → Set Cell} {g : Cell → Cell}
    (hpartner : ∀ m z, z ∈ V (m + 1) → g z ∈ V m)
    (hpose : pose (runFrom s0 tStar) = pose (runFrom r0 tauStar))
    (hlap : ∀ s, ∃ m, k ≤ m ∧ (pose (runFrom r0 (tauStar + s))).1 ∈ V m)
    (hclose : ∀ z, (∃ d, d ∈ defect (runFrom s0 tStar) (runFrom r0 tauStar) ∧
      ∃ i, z = g^[i] d) → z ∉ V k) :
    ∀ s, pose (runFrom s0 (tStar + s)) = pose (runFrom r0 (tauStar + s)) ∧
      defect (runFrom s0 (tStar + s)) (runFrom r0 (tauStar + s)) =
        defect (runFrom s0 tStar) (runFrom r0 tauStar) ∧
      turn (runFrom s0 (tStar + s)) = turn (runFrom r0 (tauStar + s)) := by
  apply couple hpose
  intro s hzdef
  obtain ⟨m, hkm, hmem⟩ := hlap s
  obtain ⟨i, hi⟩ : ∃ i, m = k + i := ⟨m - k, by omega⟩
  rw [hi] at hmem
  have hiter := partner_iterate hpartner i k _ hmem
  exact hclose _ ⟨_, hzdef, i, rfl⟩ hiter

/-! ## 4. Seed specialization (Gundersen's Lemma 2 = `comparison`) -/

/-- Cells read during lap `k` of the reference spiral. -/
def readSet (k : Nat) : Set Cell := {z | T k z ≠ []}

/-- Partner inclusion, from `Corner.comparison : T (k+1) z = T k (f z)`. -/
theorem readSet_partner (m : Nat) (z : Cell) (h : z ∈ readSet (m + 1)) :
    f z ∈ readSet m := by
  unfold readSet at *
  simp only [Set.mem_setOf_eq] at *
  rwa [comparison] at h

/-- The position occupied at step `j` of a word is read during that word. -/
theorem history_ne_nil_of_take : ∀ (w : Word) (p : Pose) (j : Nat),
    j < w.length → history (stop p (w.take j)).1 p w ≠ []
  | [], _, _, h => by simp at h
  | b :: w, p, 0, _ => by simp [history, stop]
  | b :: w, p, j + 1, h => by
    have hlen : j < w.length := by
      simp only [List.length_cons] at h; omega
    have ih := history_ne_nil_of_take w (advance p b) j hlen
    simp only [List.take_succ_cons, stop] at ih ⊢
    rw [history]
    split
    · simp
    · exact ih

/-- Every future reference read cell at time `≥ clock k` lies in the
read set of some lap `m ≥ k` (using `covers`, `tick`, `walk`). -/
theorem lap_coverage {k tau : Nat} (h : clock k ≤ tau) :
    ∀ s, ∃ m, k ≤ m ∧ (pose (run seed (tau + s))).1 ∈ readSet m := by
  intro s
  obtain ⟨m, j, hj, hlen⟩ := covers (tau + s)
  refine ⟨m, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 : m + 1 ≤ k := hlt
    have hmono : clock (m + 1) ≤ clock k :=
      Nat.mul_le_mul h1 (by unfold clock at *; omega)
    have htick := tick m
    omega
  · rw [hj, (walk m j hlen).1]
    unfold readSet T
    simp only [Set.mem_setOf_eq]
    exact history_ne_nil_of_take (lap m) (entry Quarter.nw m) j hlen

/-- **Time-shift defect closure theorem for the 741 reference spiral.**
Synchronize in pose with the reference at any `tauStar ≥ clock k`
(the candidate time `tStar` is unrestricted, so the shift
`Δ = tStar - tauStar` may have either sign); if the `f`-closure of the
board defect avoids the lap-`k` read set, the candidate's pose and turn
sequence coincide with the reference forever after the shift. -/
theorem defect_closure_seed {s0 : State} {tStar tauStar k : Nat}
    (hpose : pose (runFrom s0 tStar) = pose (run seed tauStar))
    (htau : clock k ≤ tauStar)
    (hclose : ∀ z, (∃ d, d ∈ defect (runFrom s0 tStar) (run seed tauStar) ∧
      ∃ i, z = f^[i] d) → z ∉ readSet k) :
    ∀ s, pose (runFrom s0 (tStar + s)) = pose (run seed (tauStar + s)) ∧
      turn (runFrom s0 (tStar + s)) = turn (run seed (tauStar + s)) := by
  simp only [run_eq_runFrom] at hpose hclose ⊢
  have hlap : ∀ s, ∃ m, k ≤ m ∧
      (pose (runFrom ⟨seed, (0, 0), 0⟩ (tauStar + s))).1 ∈ readSet m := by
    intro s
    obtain ⟨m, hm, hmem⟩ := lap_coverage htau s
    exact ⟨m, hm, by rwa [run_eq_runFrom] at hmem⟩
  have h := closure_couple (V := readSet) (g := f) readSet_partner
    hpose hlap hclose
  exact fun s => ⟨(h s).1, (h s).2.2⟩

/-! ### Euclidean conjugation interface

For a translation by `v`, instantiate `closure_couple` with
`V m = plus v '' readSet m` and the conjugated partner map `fTrans v`;
the partner inclusion is `readSetTrans_partner` below.  What remains to
supply for a concrete translated candidate is the identification of the
translated reference trajectory (`r0`, its poses and `hlap`), i.e. a
state-level translation lemma
`step (translateState v s) = translateState v (step s)` together with
`pose`/`colors`/`turn` compatibility; `Corner.advance_slide`,
`stop_slide` and `history_slide` (and `stop_rotate`/`history_rotate`
for quarter turns) are the word-level ingredients already available.
Mirror conjugation is impossible: it exchanges left and right turns. -/

/-- Partner map conjugated by translation `v`. -/
def fTrans (v z : Cell) : Cell := plus v (f (minus v z))

theorem fTrans_plus (v z : Cell) : fTrans v (plus v z) = plus v (f z) := by
  have h : minus v (plus v z) = z :=
    Prod.ext (by simp [minus, plus]) (by simp [minus, plus])
  rw [fTrans, h]

theorem readSetTrans_partner (v : Cell) (m : Nat) (z : Cell)
    (h : z ∈ plus v '' readSet (m + 1)) :
    fTrans v z ∈ plus v '' readSet m := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨f w, readSet_partner m w hw, (fTrans_plus v w).symm⟩

/-! ## 5. Finite simulation in the Bits window -/

/-- Pose/mask simulation without recording the turn word
(a variant of `Corner.Bits.simulate` returning the final pose). -/
def simPM : Nat → Pose → Nat → Option (Pose × Nat)
  | 0, p, m => some (p, m)
  | n + 1, p, m =>
    if inside p.1 then simPM n (advance p (bit m p.1)) (toggle m p.1)
    else none

/-- Soundness of `simPM` against the actual ant on the whole lattice. -/
theorem simPM_sound {n : Nat} {p p' : Pose} {m m' : Nat}
    (h : simPM n p m = some (p', m')) {s : State}
    (hp : pose s = p) (hc : colors s = bit m) :
    pose (runFrom s n) = p' ∧ colors (runFrom s n) = bit m' := by
  induction n generalizing p m s with
  | zero =>
    simp only [simPM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hp, hc⟩
  | succ n ih =>
    rw [simPM] at h
    split at h
    · rename_i hinside
      have hcol : colors s (pose s).1 = bit m p.1 := by rw [hp, hc]
      obtain ⟨-, hpose1, hcol1⟩ := one_step s hcol
      rw [hp] at hpose1
      have hcolors1 : colors (step s) = bit (toggle m p.1) := by
        rw [hcol1, hc, hp, toggle_bit m hinside]
      rw [runFrom_succ']
      exact ih h hpose1 hcolors1
    · contradiction

/-! ## 6. The 221-black candidate -/

/-- Black set of `v57-h221.json` as a Bits mask
(paper coordinates, start `(7,-15)` north). -/
def mask221 : Nat := 0x300000000000000000000000024c000000000000000000000124100000000000000000000408910000000000000000003000420000000000000000000300050c4400000000000000002c00488270000000000000000008015090000000000000000004020180400000000000000000480a00008000000000000000000770000000000000000000000081000840000000000000000100201000800000000000000004200000040000000000000000000c000020000000000000000000008000000000000000000001000000200000000000000000000000004000000000000000008000000200000000000000001400000000000000000000000000000002000000000000000000000000040000000000000000200000040000000000000000020000005400000000000000001000000004000000000000000016000000c800000000000000010000000220000000000000000000000089000000000000000000000004880000000000000002a000002000000000000000002d0000003c000000000000000158000000100000000000000004880000a300000000000000001980000028000000000000000010000002800000000000000000800000800000000000000000280000000000000000000000001000008900000000000000001080000054000000000000000002000021100000000000000000008019428000000000000000006011020800000000000000000010100a00000000000000002000200098000000000000000040c0001180000000000000000584248000000000000000000001407800000000000000000000820d000000000000000000000f201c0000000000000000000032483000000000000000000000009000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Board mask of the candidate at synchronization time 20114. -/
def r221 : Nat := 0x33000000000000000000000003e4c0000000003000000000002c4930000000030000000000035112400000002d00000000002ecc47000000012c00000000033113e80000000553333333302dcc00000000000b7fffffffeb2911f800000002d8ccccccccaecc3e8000000028c0000000033d18080000000102400000003eac7080000000049200000008b81864000000000824000000769c707000000002c920000008da986380000000289a400000772c7008000000010c92000008dd1860400000000489a40000773b70070000000008c92002c0dd30603800000002c89a401f77d1b00080000000288c92017a819a6004000000010c89a40da2b73c00700000000488c92032d52c90038000000008c89fa06adf94400800000002c88ca00b4b75e20040000000288c880c7d2e7d1007000000010c88c11e59c60280380000000488c891b5eedda800800000002cc88c56f59a3a000400000003888cafa103daf000700000001fcc89fc2a2bca8003800000004f88ccab4a2639000800000001c74880bfd03188004000000004d38c31c73305c007000000001dc5081421697ac038000000004d40c49e5663cc008000000001ddb0e40059bff0040000000004d209e00668178070000000001dbb42000202b80380000000007b23f0001c29600800000000033bb4c001c2fc0040000000003bb2240000a0c0070000000001d3aea000282400380000000005bb7e4001ccc0008000000000213abe0004bcf00400000000039b87100019290070000000001c13bcc000089b03800000000041bbbd00000890080000000002013c7400018bb04000000000381bbea00018b9070000000001c013e20000b9bb38000000000401e270000acb9080000000002003e58000539bb40000000003800354003e83b970000000001c0168603e5989bb8000000000400fb902034fbb98000000000200c36c21f7809bc0000000003803b49c79215bb70000000001c03d02294f1b0964000000000401ecc8544691b7700000000020069899df14b0564000000003806cda57c6891477000000001c00d00995174b3964000000004000425740bc925c7000000002000739990ff4b23e400000003800e057681689267f00000001c0010999c0004b22380000000400c8576200009266800000002001c99dc00004b2240000000380c2576200000926100000001c01c99dc000004b228000000040c3176200000092680000000201c69dc0000004820000000038c32b62000000092400000001c1c72dc0000000481000000004c303a200000000628000000021c6afe666666663680000000203179fffffffffda000000002f866e99999999995400000003f1129800000000069000000000067680000000001680000002f911980000000000180000001c466e80000000000180000000491158000000000000000000019246800000000000000000000064f80000000000000000000000198000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Explicit finite set containing the `f`-closure of the defect
(`|S| = 1920`, `|D| = 1196`); verified closed under `f` below. -/
def Smask221 : Nat := 0x40000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000006000000000000080000000000180800000000000040000000060070000000000482000000089808600000000008240000007600700000000000c920000008d8086000000000089a40000077207000000000000c92000008dd0860000000000489a40000773b70000000000008c92002c0dd38600000000000c89a401f77fbf00000000000008c92017eddba6000000000000c89a40df7fffc00000000000008c92037fdbef0000000000000c89fe0fffffc400000000000008cb20b7ffff20000000000000c89fe7ffffd5000000000000008cb3efffff280000000000000c89ff7fffdf8000000000000008cf7fffffa800000000000000cafff7ffff80000000000000009ff7ffffa8000000000000800cefffffff900000000000000009ffffffb88000000000000900cfffffffdc00000000000018109fffffbfac000000000000900cfffffffcc00000000000019b0fffffbfff0000000000000920dffffffdf80000000000001bb4ffffbfff80000000000001b23ffffffffe00000000000003bb4fffffffc00000000000003b23fffffffe000000000000013bfeffffffc00000000000001bb7fffffffe0000000000000013bfefffffcf00000000000001bb7ffffffe90000000000000013bffffffffb00000000000001bbfffffffb90000000000000013ffffffffbb00000000000001bffffffffb90000000000000013ffffffb9bb00000000000001effdfffffb9000000000000003fffff7fb9bb00000000000000ffdfffffbb900000000000001ffffff7b89b80000000000000ffdffffdfbb80000000000000fffffff7b09b00000000000003fcfeffe95bb00000000000003fdffdff5b0920000000000001ecfa7dfe91b300000000000006dff9dff4b0120000000000006cfa5fdfc91030000000000000d7f9ddff4b0120000000000000ea57c1fc900000000000000007f99d0ff4b002000000000000ea576816890000000000000001c99dc0004b00000000000000ca576200009000000000000001c99dc00004b0000000000000c2576200000900000000000001c99dc000004b000000000000c2176200000090000000000001c09dc0000004800000000000c2036200000008000000000001c00dc0000000400000000000c2032200000000000000000001c00c0000000000000000000002030000000000000000000000000c000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- The candidate as a `Challenge.State`: paper start `(7,-15)` is
physical `(15,-55)`, heading north. -/
def cand221 : State :=
  ⟨(sites mask221).toFinset.image physical, (15, -55), 0⟩

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

/-- Finite check: the encoded board has 221 cells. -/
theorem len221_check : (sites mask221).length = 221 := by decide +kernel

/-- Finite check: 20114 steps from `(7,-15)` north reach `origin`
with board mask `r221`.  The trajectory stays in `[-50,50]^2`
(observed bounds `x ∈ [-38,39]`, `y ∈ [-39,46]`), so the existing
Bits window suffices; `simPM` returning `some` certifies this. -/
theorem sim221_check :
    simPM 20114 ((7, -15), (0, 1)) mask221 = some (origin, r221) := by
  decide +kernel

/-- Finite checks: `Smask221` is `f`-closed, contains the defect
`sites (r221 ^^^ initialMask)`, and has 1920 cells. -/
theorem S221_check :
    (sites Smask221).all (fun z => bit Smask221 (f z)) = true ∧
    (sites (r221 ^^^ initialMask)).all (fun z => bit Smask221 z) = true ∧
    (sites Smask221).length = 1920 := by decide +kernel

/-- Finite check: no lap-0 read position lies in `Smask221`
(same pattern as `Corner.no_hit` for the dots). -/
theorem nohit221_check :
    allAt (fun q => !(bit Smask221 q)) origin firstData = true := by
  decide +kernel

theorem cand221_card : cand221.black.card = 221 := by
  unfold cand221
  rw [Finset.card_image_of_injective _ physical_inj,
    List.toFinset_card_of_nodup (sites_distinct mask221), len221_check]

theorem cand221_pose : pose cand221 = ((7, -15), (0, 1)) := rfl

theorem cand221_colors : colors cand221 = bit mask221 := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [colors, cand221, decide_eq_true_eq, Finset.mem_image,
    List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, heq⟩
    have : q = z := physical_inj heq
    subst this
    exact (sites_spec mask221 q).mp hq
  · intro hz
    exact ⟨z, (sites_spec mask221 z).mpr hz, rfl⟩

theorem cand221_sync :
    pose (runFrom cand221 20114) = origin ∧
    colors (runFrom cand221 20114) = bit r221 :=
  simPM_sound sim221_check cand221_pose cand221_colors

theorem bit_xor_ne {a b : Nat} {z : Cell} :
    bit (a ^^^ b) z = true ↔ bit a z ≠ bit b z := by
  unfold bit
  cases h : inside z <;> simp only [Bool.false_and, Bool.true_and,
    Nat.testBit_xor] <;>
    cases a.testBit (idx z) <;> cases b.testBit (idx z) <;> simp

/-- Every `f`-iterate of a defect cell lies in `Smask221`. -/
theorem defect221_iterate_mem (d : Cell)
    (hd : d ∈ defect (runFrom cand221 20114) (run seed 0)) :
    ∀ i, bit Smask221 (f^[i] d) = true := by
  have hd' : bit r221 d ≠ bit initialMask d := by
    have h := hd
    unfold defect at h
    simp only [Set.mem_setOf_eq, cand221_sync.2, input_color] at h
    exact h
  intro i
  induction i with
  | zero =>
    have hmem : d ∈ sites (r221 ^^^ initialMask) :=
      (sites_spec _ d).mpr (bit_xor_ne.mpr hd')
    exact List.all_eq_true.mp S221_check.2.1 d hmem
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hmem : f^[i] d ∈ sites Smask221 := (sites_spec Smask221 _).mpr ih
    exact List.all_eq_true.mp S221_check.1 _ hmem

/-- The defect closure avoids the lap-0 read set. -/
theorem cand221_closure :
    ∀ z, (∃ d, d ∈ defect (runFrom cand221 20114) (run seed 0) ∧
      ∃ i, z = f^[i] d) → z ∉ readSet 0 := by
  rintro z ⟨d, hd, i, rfl⟩ hz
  have hbit := defect221_iterate_mem d hd i
  unfold readSet T at hz
  simp only [Set.mem_setOf_eq, reconstructed,
    show entry Quarter.nw 0 = origin from rfl] at hz
  have h := checked nohit221_check _ hz
  simp [hbit] at h

/-- **221-black candidate theorem.**  From paper start `(7,-15)` north,
after 20114 steps the candidate has exactly the reference pose, and
thereafter its pose and turn sequence coincide with the 741 reference
spiral forever.  In particular it builds the expanding square spiral
and its turn sequence is not eventually periodic (next theorem). -/
theorem cand221_future :
    ∀ s, pose (runFrom cand221 (20114 + s)) = pose (run seed s) ∧
      turn (runFrom cand221 (20114 + s)) = turn (run seed s) := by
  have h := defect_closure_seed (s0 := cand221) (tStar := 20114)
    (tauStar := 0) (k := 0)
    (by rw [cand221_sync.1, initial_pose]) (by decide) cand221_closure
  exact fun s => by simpa using h s

/-- Lap starts of the candidate are the reference lap starts
(expanding spiral, displaced by `(-2k, 2k)` per lap in paper pose). -/
theorem cand221_lap_start (k : Nat) :
    pose (runFrom cand221 (20114 + clock k)) = entry Quarter.nw k := by
  rw [(cand221_future (clock k)).1]
  exact (follows k).start

/-- The candidate's turn sequence disagrees with every period
arbitrarily late (inherited from `Ant.theorem1`). -/
theorem cand221_aperiodic :
    ∀ T P : Nat, 0 < P → ∃ t ≥ T,
      turn (runFrom cand221 t) ≠ turn (runFrom cand221 (t + P)) := by
  intro T P hP
  obtain ⟨s, hs, hne⟩ := theorem1.2.2.2 T P hP
  refine ⟨20114 + s, by omega, ?_⟩
  rw [(cand221_future s).2,
    show 20114 + s + P = 20114 + (s + P) from by omega,
    (cand221_future (s + P)).2]
  exact hne

#print axioms couple
#print axioms closure_couple
#print axioms defect_closure_seed
#print axioms cand221_card
#print axioms cand221_future
#print axioms cand221_lap_start
#print axioms cand221_aperiodic

end DefectClosure
