# A 231-Cell Seed for Langton's Ant Expanding Spiral

Author: Maren Ellwood (pen name)

## Summary

This repository presents a finite initial configuration with 231 black cells
for the classical two-colour Langton's ant. Starting at `(7, -15)` facing
north in the coordinate convention described below, the configuration reaches
the reference pose of the expanding square spiral after 21,310 steps. From
that point onward, its pose and turn sequence agree with the 741-cell
reference spiral. The turn sequence is therefore not eventually periodic,
subject to the premises stated below.

This is a conditional formal result, not a claim of global minimality. No
claim is made that 231 is the smallest possible seed, and no priority or
"first" claim is made.

## Status and premises

The Lean development type-checks with no `sorry`, no `admit`, and no
`native_decide`. The reported axioms are subsets of `propext`,
`Classical.choice`, and `Quot.sound`.

The result depends on two premises inherited from the reference formalization:

- **P1:** the reference theorem for the 741-cell configuration: it generates
  the expanding square spiral, with the stated lap structure and a
  non-eventually-periodic turn sequence.
- **P2:** the visit-list identity `T (k + 1) z = T k (f z)` for all laps `k`
  and cells `z`, in equality form.

The reference work is a preprint and has not completed peer review. An
independent audit of the exact correspondence between the formal definitions
and the mathematical statement remains necessary. For that reason, the
231-cell result is described here as conditional on P1 and P2.

## Relation to prior configurations

Published reference points known at the time of preparation include a
741-cell configuration, 385-cell and 487-cell configurations, and a
236-cell configuration reported in a community post with verification code
but without peer review or a Lean formalization. The present 231-cell
configuration is five cells smaller than that 236-cell report.

The 231-cell configuration was obtained by a separate local-search lineage
beginning from the published 385-cell configuration and proceeding through a
sequence of closure-preserving local modifications. It was not derived from
the 236-cell configuration. The two lineages share the same reference spiral
and the same starting pose, so they are independent as search lineages, not
independent of the common reference construction.

## Files

- `cells_231.json`: the 231 black-cell coordinates and starting pose.
- `cells_231.txt`: one `x y` coordinate pair per line.
- `Langton231.lean`: the Lean 4 formalization.
- `paper.md` and `paper.tex`: a short paper describing the result and limits.
- `make_commitment.py`: an offline helper that reads a secret from standard
  input and prints only its SHA-256 and SHA-512 digests.
- `figures/fig1-initial-configuration.svg`: the 231-cell initial
  configuration and starting pose.
- `figures/fig2-synchronization-board.svg`: the board at synchronization
  (step 21,310).
- `figures/fig3-spiral-growth.svg`: board snapshots at synchronization and
  10,000, 30,000, and 60,000 steps later, on a common scale.

## Figures

![Initial configuration: 231 black cells](figures/fig1-initial-configuration.svg)

![Board at synchronization (step 21,310)](figures/fig2-synchronization-board.svg)

![Spiral growth after synchronization](figures/fig3-spiral-growth.svg)

SHA-256 of `cells_231.json` as packaged:
`2e4a80b3d3a3d169b2cf25752ba143af4231922d3794a1b7dfea201606a47b32`

## Coordinates and rule

Coordinates use the paper convention of the reference construction: `x`
increases east and `y` increases north. The ant starts at `(7, -15)` facing
north. On a white cell it turns right, on a black cell it turns left; it then
flips the cell colour and moves one step forward.

The finite certificate data are:

- synchronization time: 21,310 steps;
- defect size at synchronization: 1,278 cells;
- defect-closure size: 1,999 cells;
- intersection of the closure with the lap-0 read set: empty.

## Lean verification

`Langton231.lean` imports `Corner.Main` and `Corner.Clearance` from the
reference Lean development associated with the 741-cell construction. Those
upstream modules are not redistributed here. To verify:

1. Obtain the reference Lean artifact linked from the 741-cell paper.
2. Use Lean 4.19.0 and Mathlib 4.19.0.
3. Build the upstream `Corner` library.
4. Put the upstream build library and the Mathlib build library on
   `LEAN_PATH`.
5. Run:

```sh
lean -s262144 --trust=0 -DautoImplicit=false Langton231.lean
```

The file ends with `#print axioms` commands for the main theorems. A
successful run should report only subsets of the three standard axioms named
above. Kernel checking of the finite certificates may take several minutes.

## Method in brief

The search used a finite closure criterion. After synchronization with the
reference pose, the symmetric difference between the candidate board and the
reference board is the defect. If every iterate of every defect cell under
the partner map avoids the lap-0 read set, the defect is never read and the
candidate follows the reference spiral forever. Local modifications were
accepted only when synchronization and this closure condition continued to
hold. The final configuration was then encoded and checked in Lean.

## Limitations

- Global minimality is not proved.
- Nonexistence of a seed with 230 or fewer black cells is not proved.
- The reference preprint and the definition correspondence still require
  independent review.
- Search results below 231 are finite-search observations only and are not
  used as a lower-bound proof.

## AI assistance

AI systems assisted with search, formalization, verification, and drafting.
The author is responsible for the claims, limitations, and release decision.

## Authorship commitment

The commitment hashes have not yet been inserted. Before release, the owner
must generate the secret offline and replace both placeholders with digests
produced by `make_commitment.py`. The secret itself must never be committed.

Cryptographic Authorship Proof (SHA-256): PLACEHOLDER_NOT_YET_INSERTED
Cryptographic Authorship Proof (SHA-512): PLACEHOLDER_NOT_YET_INSERTED
