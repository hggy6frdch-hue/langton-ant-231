# A 231-Cell Seed for the Expanding Spiral of Langton's Ant

**Maren Ellwood** (pen name)

## Abstract

We present a 231-black-cell initial configuration for the classical
two-colour Langton's ant. From `(7, -15)` facing north, the ant reaches the
reference pose of the known expanding square spiral after 21,310 steps.
A finite defect-closure certificate then shows that the subsequent pose and
turn sequence agree with the reference spiral. The reference theorem and
the visit-list identity used below are proved external Lean theorems,
not assumptions; the result is class B within the formal system, with
that dependence noted and third-party review outstanding. The configuration and the
finite certificate are formalized in Lean 4. The formalization contains no
`sorry` and reports only standard axioms. We do not claim global minimality.

## 1. Background

Langton's ant moves on a square lattice whose cells are white or black. On a
white cell the ant turns right; on a black cell it turns left. It flips the
colour of the cell and moves forward. A long-standing question asked whether
every finite initial configuration eventually produces the period-104
highway. An expanding square spiral with a turn sequence that is not
eventually periodic has been reported [1]; this note uses that spiral as
the reference trajectory.

The present note records a 231-cell seed for the same reference spiral,
obtained by local search beginning from a published seed [2].

## 2. Result

Coordinates are paper coordinates, with `x` increasing east and `y`
increasing north. The initial black cells are listed in `cells_231.json` and
`cells_231.txt`. The ant starts at `(7, -15)` facing north.

![Figure 1. Initial configuration: 231 black cells, ant at (7, -15) facing north.](figures/fig1-initial-configuration.svg)

![Figure 2. Board at synchronization, step 21,310.](figures/fig2-synchronization-board.svg)

![Figure 3. Spiral growth: synchronization and 10,000, 30,000, and 60,000 steps later, on a common scale.](figures/fig3-spiral-growth.svg)

**Theorem (class B within the formal system).** The development imports
two proved external Lean theorems:

- **P1**, the reference theorem for the 741-cell spiral, including its lap
  structure and non-eventual-periodicity of the turn sequence; and
- **P2**, the visit-list identity `T (k + 1) z = T k (f z)` for every lap
  `k` and cell `z`, where `f` is the partner map of the reference
  construction.

P1 and P2 are not assumptions or axioms in this development. After
21,310 steps, the 231-cell configuration has the reference pose,
and for every later time its pose and turn sequence equal those of the
reference spiral shifted by 21,310 steps. In particular, its turn
sequence is not eventually periodic.

The annotation matters: the reference work is a preprint, definition
correspondence was checked within the team, and independent third-party
review remains outstanding.

## 3. Closure certificate

Let `D` be the symmetric difference between the candidate board at
synchronization and the reference board at lap 0. Here `|D| = 1,278`. Let
`S` be the closure of `D` under iterates of the partner map `f`; the explicit
certificate has `|S| = 1,999`. The certificate checks that `S` is disjoint
from the lap-0 read set.

The coupling argument is elementary. Two trajectories with the same pose
remain coupled as long as the reference trajectory does not read a defect
cell. The partner-map identity transfers read positions between laps, so
disjointness at lap 0 implies that no defect cell is read at any later lap.
Hence the defect is never read, the poses remain equal, and the turn letters
agree forever.

This also explains the search criterion: a local modification is useful only
if the modified seed still synchronizes and its defect closure still avoids
the read set.

## 4. Search lineage

The configuration was reached by repeated local modifications beginning from
a published seed [2]. Moves included deletions, compensating additions,
exchanges, and equal-size plateau moves. A move was retained only when exact
synchronization and the closure test continued to pass.

This lineage is a finite-search record. It does not prove that no seed with
230 or fewer black cells exists. Searches that did not find such a seed are
observations within their stated ranges. The lower bound proved so far is
the `k >= 2` result described in Section 6.

## 5. Lean formalization

`Langton231.lean` formalizes the coupling lemma, the general closure
criterion, the specialization to the reference spiral, and the finite checks
for the 231-cell board. Finite checks use kernel decision procedures rather
than `native_decide`. The file contains no `sorry` or `admit`, and
`#print axioms` reports only subsets of `propext`, `Classical.choice`, and
`Quot.sound` for the main theorems.

The file imports `Corner.Main` and `Corner.Clearance` from the reference
Lean development. Verification therefore requires that upstream artifact,
Lean 4.19.0, and Mathlib 4.19.0. The upstream modules are not redistributed in
this package.

## 6. Related lower bound

In a separate Lean development, every initial configuration with at most
one black cell has been proved to eventually enter the highway, both in
the formal `EventuallyHighway` sense and in the turn-word form of the
highway conjecture. Thus a non-highway seed requires at least two black
cells (`k >= 2`); this lower bound is unconditional (class B). The proof
type-checks with no `sorry` and reports only standard axioms. Definition
correspondence requires independent audit. This result does not prove
minimality for the 231-cell construction.

## 7. Limitations

1. The result depends on proved external Lean theorems P1 and P2;
   third-party review is outstanding.
2. The reference preprint has not completed peer review.
3. Definition correspondence between the formalization and the mathematical
   statement requires independent audit.
4. Global minimality is not claimed.
5. Nonexistence of a seed with at most 230 black cells is not claimed.
6. No priority claim is made.

## 8. Archived copy

An archived copy of the repository page is held by the Internet Archive's
Wayback Machine, saved at 2026-12-22 07:26:30 UTC:
https://web.archive.org/web/20261222072630/https://github.com/hggy6frdch-hue/langton-ant-231
This is a third-party web-archive record of the save date and time, showing
that the page was archived then. It is not a cryptographic timestamp, which
would instead show that data with a specific hash value existed by a given
time, and on its own it does not prove that the archive contains the full
manuscript contents or establish priority.

## 9. AI assistance

AI systems assisted with computational search, formalization, verification,
and drafting. The author is responsible for the claims and limitations.

## References

1. B. Gundersen, "Langton's ant need not build a highway," Hexagon
   2612.04270, 2026. Preprint.
2. R. Morihara, expanding-spiral seeds, Hexagon 2612.04807, 2026.
   Preprint.
