import Corner.Main

/-!
# Translation invariance: closing the last formal gap for the 231 candidate

`DefectClosure231.lean` proves, for a candidate state starting at physical
position `(15,-55)` facing north, that its turn sequence is not eventually
periodic (`cand231_aperiodic`, via `Ant.theorem1`).
`Ant.HighwayConjecture`, however, quantifies over initial black sets with
the ant starting at `(0,0)` facing north.

This file proves the missing link in Lean: translating the whole board
(black set and ant position) by any vector commutes with `Ant.step` and
preserves the turn letter and the black-cell count.  Hence any north-facing
state `s` yields an initial black set `B'` with `B'.card = s.black.card`
whose `Ant.run B'` turn sequence equals the turn sequence of `s` at every
time.  Applied to `cand231`, this gives a 231-cell initial black set, ant
at the origin facing north, whose turn sequence is not eventually periodic
-- i.e. a counterexample in the exact form of `Ant.HighwayConjecture`,
with no hypotheses beyond the already-proved `Ant.theorem1` chain.
-/

namespace Translation231
open Ant

/-- Componentwise addition on cells. -/
def addC (a b : Cell) : Cell := (a.1 + b.1, a.2 + b.2)

theorem addC_inj {v a b : Cell} (h : addC a v = addC b v) : a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [addC] at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- Translate a state by `v`: black set and position shift, heading fixed. -/
def shift (v : Cell) (s : State) : State :=
  ⟨s.black.image (fun q => addC q v), addC s.pos v, s.heading⟩

theorem mem_shift_black (v : Cell) (s : State) (q : Cell) :
    addC q v ∈ (shift v s).black ↔ q ∈ s.black := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    have : x = q := addC_inj h
    rwa [this] at hx
  · intro h
    exact ⟨q, h, rfl⟩

theorem pos_mem_shift (v : Cell) (s : State) :
    (shift v s).pos ∈ (shift v s).black ↔ s.pos ∈ s.black :=
  mem_shift_black v s s.pos

theorem turn_shift (v : Cell) (s : State) :
    turn (shift v s) = turn s := by
  unfold turn
  by_cases h : s.pos ∈ s.black
  · rw [if_pos ((pos_mem_shift v s).mpr h), if_pos h]
  · rw [if_neg (fun hm => h ((pos_mem_shift v s).mp hm)), if_neg h]

theorem card_shift (v : Cell) (s : State) :
    (shift v s).black.card = s.black.card := by
  unfold shift
  apply Finset.card_image_of_injective
  intro a b h
  exact addC_inj h

/-- One Langton step commutes with translation. -/
theorem step_shift (v : Cell) (s : State) :
    step (shift v s) = shift v (step s) := by
  unfold step shift
  by_cases h : s.pos ∈ s.black
  · have hm : addC s.pos v ∈ s.black.image (fun q => addC q v) :=
      (mem_shift_black v s s.pos).mpr h
    rw [if_pos hm, if_pos h, if_pos hm, if_pos h]
    simp only [State.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · -- erase commutes with injective image
      ext q
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, x, hx, rfl⟩
        refine ⟨x, ⟨?_, hx⟩, rfl⟩
        intro hxeq
        apply hne
        rw [hxeq]
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        refine ⟨?_, x, hx, rfl⟩
        intro heq
        apply hne
        exact addC_inj heq
    · simp only [addC, Prod.mk.injEq]
      omega
  · have hm : addC s.pos v ∉ s.black.image (fun q => addC q v) :=
      fun hm => h ((mem_shift_black v s s.pos).mp hm)
    rw [if_neg hm, if_neg h, if_neg hm, if_neg h]
    simp only [State.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · ext q
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨s.pos, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
      · rintro ⟨x, (rfl | hx), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, rfl⟩
    · simp only [addC, Prod.mk.injEq]
      omega

/-- Trajectory from an arbitrary state (same as `DefectClosure.runFrom`). -/
def traj (s : State) : Nat → State
  | 0 => s
  | t + 1 => step (traj s t)

theorem traj_shift (v : Cell) (s : State) (t : Nat) :
    traj (shift v s) t = shift v (traj s t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [traj, ih, step_shift]

theorem run_eq_traj (B₀ : Finset Cell) (t : Nat) :
    run B₀ t = traj ⟨B₀, (0, 0), 0⟩ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, traj, ih]

/-- **Origin-start form.**  Every north-facing state `s` is, up to
translation, an origin-start initial black set with the same number of
black cells and the identical turn sequence at all times. -/
theorem exists_origin_start (s : State) (hhead : s.heading = 0) :
    ∃ B' : Finset Cell, B'.card = s.black.card ∧
      ∀ t, turn (run B' t) = turn (traj s t) := by
  refine ⟨(shift (-s.pos.1, -s.pos.2) s).black, card_shift _ _, fun t => ?_⟩
  have hstate : (⟨(shift (-s.pos.1, -s.pos.2) s).black, (0, 0), 0⟩ : State)
      = shift (-s.pos.1, -s.pos.2) s := by
    unfold shift
    congr 1
    · simp only [addC, Prod.mk.injEq]
      omega
    · exact hhead.symm
  rw [run_eq_traj, hstate, traj_shift, turn_shift]

/-- Consequently, non-eventual-periodicity of any north-facing state's
turn sequence yields a counterexample initial black set of the same size
in the exact form quantified over by `Ant.HighwayConjecture`. -/
theorem counterexample_of_aperiodic (s : State) (hhead : s.heading = 0)
    (haper : ∀ T P : Nat, 0 < P → ∃ t ≥ T,
      turn (traj s t) ≠ turn (traj s (t + P))) :
    ∃ B' : Finset Cell, B'.card = s.black.card ∧
      ∀ T P : Nat, 0 < P → ∃ t ≥ T,
        turn (run B' t) ≠ turn (run B' (t + P)) := by
  obtain ⟨B', hcard, hturn⟩ := exists_origin_start s hhead
  refine ⟨B', hcard, fun T P hP => ?_⟩
  obtain ⟨t, ht, hne⟩ := haper T P hP
  exact ⟨t, ht, by rw [hturn t, hturn (t + P)]; exact hne⟩

#print axioms step_shift
#print axioms exists_origin_start
#print axioms counterexample_of_aperiodic

end Translation231
