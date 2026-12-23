import DefectClosure221
import Translation231

/-!
# Origin-start application for the 221 candidate

This file applies the translation-invariance link
(`Translation231.counterexample_of_aperiodic`) to
`DefectClosure.cand221_aperiodic`, yielding an initial black set of
exactly 221 cells, with the ant starting at the origin facing north
(the exact quantification form of `Ant.HighwayConjecture`), whose turn
sequence is not eventually periodic.  It also records that this board
refutes every onset/phase of the 104-word highway tail, via
`Corner.fails_of_mismatch`.
-/

namespace Origin221
open Ant

/-- `Translation231.traj` and `DefectClosure.runFrom` are the same
trajectory (both are `step^[t] s`, by induction). -/
theorem traj_eq_runFrom (s : State) (t : Nat) :
    Translation231.traj s t = DefectClosure.runFrom s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Translation231.traj, ih, DefectClosure.runFrom_succ]

/-- **221 origin-start counterexample.**  There is an initial black set
of exactly 221 cells such that, starting at `(0,0)` facing north
(`Ant.run`), the turn sequence disagrees with every positive period
arbitrarily late. -/
theorem exists_221_origin_aperiodic :
    ∃ B' : Finset Cell, B'.card = 221 ∧
      ∀ T P : Nat, 0 < P → ∃ t ≥ T,
        turn (run B' t) ≠ turn (run B' (t + P)) := by
  obtain ⟨B', hcard, haper⟩ :=
    Translation231.counterexample_of_aperiodic DefectClosure.cand221 rfl
      (fun T P hP => by
        obtain ⟨t, ht, hne⟩ := DefectClosure.cand221_aperiodic T P hP
        exact ⟨t, ht, by rwa [traj_eq_runFrom, traj_eq_runFrom]⟩)
  exact ⟨B', by rw [hcard]; exact DefectClosure.cand221_card, haper⟩

/-- The same board refutes every proposed highway onset `T` and phase
`r` for the fixed 104-letter word `Ant.w`. -/
theorem exists_221_origin_not_highway :
    ∃ B' : Finset Cell, B'.card = 221 ∧
      ∀ T r : Nat, ∃ j : Nat,
        w[(r + j) % 104]? ≠ some (turn (run B' (T + j))) := by
  obtain ⟨B', hcard, haper⟩ := exists_221_origin_aperiodic
  exact ⟨B', hcard, fun T r =>
    Corner.fails_of_mismatch (B₀ := B')
      (fun T => haper T 104 (by decide)) T r⟩

#print axioms traj_eq_runFrom
#print axioms exists_221_origin_aperiodic
#print axioms exists_221_origin_not_highway

end Origin221
