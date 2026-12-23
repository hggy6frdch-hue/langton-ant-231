# A 231-Cell Seed for Langton's Ant Expanding Spiral

Author: Maren Ellwood (pen name)

## Summary

This repository presents a finite initial configuration with 231 black cells
for the classical two-colour Langton's ant. Starting at `(7, -15)` facing
north in the coordinate convention described below, the configuration reaches
the reference pose of the expanding square spiral after 21,310 steps. From
that point onward, its pose and turn sequence agree with the 741-cell
reference spiral. The turn sequence is therefore not eventually periodic,
as stated below.

This is a formal result within the formal system, with dependence on
external Lean theorems noted below. Global minimality is not claimed, and
no priority claim is made.

## Status and premises

The Lean development type-checks with no `sorry`, no `admit`, and no
`native_decide`. The reported axioms are subsets of `propext`,
`Classical.choice`, and `Quot.sound`.

The result imports two proved external Lean theorems from the reference
formalization (they are not assumptions or axioms in this development):

- **P1:** the reference theorem for the 741-cell configuration: it generates
  the expanding square spiral, with the stated lap structure and a
  non-eventually-periodic turn sequence.
- **P2:** the visit-list identity `T (k + 1) z = T k (f z)` for all laps `k`
  and cells `z`, in equality form.

The reference work is a preprint and has not completed peer review. An
independent audit of the exact correspondence between the formal definitions
and the mathematical statement remains necessary. For that reason, the
231-cell result is class B within the formal system, with the external
Lean theorem dependence noted, definition correspondence checked within
the team, and third-party review still outstanding.

## Provenance

The 231-cell configuration was obtained by local search, beginning from a
published seed for the same reference spiral [2] and proceeding through a
sequence of closure-preserving local modifications. The reference spiral
itself is taken from [1].

[1] B. Gundersen, "Langton's ant need not build a highway," Hexagon
2612.04270, 2026. Preprint.

[2] R. Morihara, expanding-spiral seeds, Hexagon 2612.04807, 2026.
Preprint.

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

## Related lower-bound result

In a separate Lean development, we have proved that every initial
configuration with at most one black cell eventually enters the highway,
both in the formal `EventuallyHighway` sense and in the turn-word form of
the highway conjecture. Equivalently, a non-highway seed requires at
least two black cells (`k >= 2`); this lower bound is unconditional
(class B). The proof type-checks with no `sorry` and reports only the
standard axioms. It is not included in `Langton231.lean`. An independent
audit of the formal definitions remains necessary. This lower bound does not prove
minimality for the 231-cell construction.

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

## Archived copy

An archived copy of this repository page is held by the Internet Archive's
Wayback Machine, saved at 2026-12-22 07:26:30 UTC:

https://web.archive.org/web/20261222072630/https://github.com/hggy6frdch-hue/langton-ant-231

This is a third-party web-archive record of the save date and time: it shows
that the repository page was archived at that time. It is not a cryptographic
timestamp, which would instead show that data with a specific hash value
existed by a given time. On its own, this record does not prove that the
archive contains the full contents of the manuscript, nor does it establish
priority.

## Authorship commitment

No authorship-commitment hashes have been inserted in this release, and no
such commitment should be inferred from this repository. The owner may add
SHA-256 and SHA-512 digests, generated offline with `make_commitment.py`
from a secret that is never committed, in a later commit.

## Update 2026-12-23: a 221-cell seed (H221), Lean-verified

A smaller seed with **221 black cells** was constructed by a half-plane
splice and is added in this update. Starting at `(7, -15)` facing north, it
reaches the reference pose `(-8, 40)` facing north of the expanding square
spiral after 20,114 steps, with 1,937 black cells on the board at
synchronization. At synchronization the defect against the 741-cell
reference board has |D| = 1,196 cells and its f-closure has |S| = 1,920
cells, avoiding the lap-0 read set.

**Lean verification:** `DefectClosure221.lean` and `Origin221.lean`
(with `Translation231.lean`) type-check with exit 0 (`--trust=0`,
Lean/Mathlib v4.19.0), with no `sorry`, no `admit`, and no
`native_decide`; all reported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`. They prove the 221-cell count,
synchronization at step 20,114, permanent agreement of pose and turn
sequence with the reference spiral thereafter, non-eventual-periodicity,
and the origin-start form: an initial black set of exactly 221 cells with
the ant at the origin facing north whose turn sequence is not eventually
periodic and refutes every onset/phase of the 104-word highway tail.
As with the 231-cell result, this is class B within the formal system:
it imports proved external Lean theorems (P1, P2) from Gundersen's
development [1], definition correspondence is team-checked, and
third-party review is outstanding. Upstream `Corner` modules are not
redistributed here; verification follows the same procedure as above.

**Provenance and attribution (important):** H221 is **not a fully
original configuration**. It is a half-plane splice of two earlier seeds:
the `x + y <= -12` side (67 of the 221 cells) comes from the 230-cell seed
reconstructed from Kawaguchi's public Wolfram Community post (232-cell
image plus the published remove-2/add-1 exchanges), and the
`x + y > -12` side (154 cells) comes from Quintet's own 231-cell seed
Q231 above (published 2026-12-22 in this repository). The splice
construction and the resulting 221-cell configuration are the new
contribution reported here; the ingredient seeds are attributed as above.

Global minimality, world-first status, and priority are **not** claimed.
Nonexistence of a seed with 220 or fewer black cells is not proved;
finite exchange-neighbourhood search around H221 found no seed below 221
in the searched range, which is not a lower-bound proof.

Files added: `cells_221.json` (SHA-256
`822a3e62082f284e4c20268c9a3333cc1db4275df7dd88511c27a34b37d37b7a`),
`cells_221.txt`, `verify_221.py` (independent finite check:
`python3 verify_221.py`), `DefectClosure221.lean`, `Origin221.lean`,
`Translation231.lean`, and
`figures/fig1-initial-configuration-221.svg` (red cells are the
K230-splice side, black cells the Q231 side).

![Initial configuration: 221 black cells](figures/fig1-initial-configuration-221.svg)

**Timestamp:** an OpenTimestamps proof over
`timestamps-221/manifest-221-final-2026-12-23.md` (manifest SHA-256
`e6960a9dca47b65cfaba212b4ba4dca346091cd46fb1e052fa4fd803b306199f`,
listing the SHA-256 hashes of the 221 files above) was stamped on
2026-12-23; the proof is included base64-encoded as
`timestamps-221/manifest-221-final-2026-12-23.md.ots.b64.txt`
(decode with `base64 -d`). At stamping time the Bitcoin anchoring was
pending calendar confirmation; run `ots upgrade` and `ots verify` on the
decoded proof to complete verification. The timestamp shows the listed
hashes existed by the anchoring time; it does not by itself prove
priority, authorship, or discovery time.

## Update 2026-12-23: a 220-cell seed (H220), Lean-verified

A smaller seed with **220 black cells** was constructed by a
curved-boundary splice and is added in this update. Starting at
`(7, -15)` facing north, it reaches the reference pose `(-8, 40)` facing
north of the expanding square spiral after 19,594 steps, with 1,872 black
cells on the board at synchronization. At synchronization the defect
against the 741-cell reference board has |D| = 1,131 cells and its
f-closure has |S| = 1,862 cells, avoiding the lap-0 read set.

**Lean verification:** `DefectClosure220.lean` type-checks with exit 0
(`--trust=0`, Lean/Mathlib v4.19.0), with no `sorry`, no `admit`, and no
`native_decide`; all reported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`. It proves the 220-cell count,
synchronization at step 19,594, permanent agreement of pose and turn
sequence with the reference spiral thereafter, and
non-eventual-periodicity. As with the 231- and 221-cell results, this is
class B within the formal system: it imports proved external Lean
theorems (P1, P2) from Gundersen's development [1], definition
correspondence is team-checked, and third-party review is outstanding.
The origin-start form has not yet been formalized for H220. Upstream
`Corner` modules are not redistributed here; verification follows the
same procedure as above.

**Provenance and attribution (important):** H220 is **not a fully
original configuration**. It is a curved-boundary splice
(`128*(x+y) - (x-y)^2 <= 1031` side from the H221 lineage above, opposite
side from the 232-cell seed K232) of earlier seeds. K232 and the
230-cell seed K230 behind H221 were reconstructed from Kawaguchi's
public Wolfram Community post (232-cell image plus the published
remove-2/add-1 exchanges); Q231 behind H221 is Quintet's own 231-cell
seed above (published 2026-12-22 in this repository). The splice
construction and the resulting 220-cell configuration are the new
contribution reported here; the ingredient seeds are attributed as above.

Global minimality, world-first status, and priority are **not** claimed.
Nonexistence of a seed with 219 or fewer black cells is not proved;
finite search around the 220 family found no seed below 220 in the
searched range, which is not a lower-bound proof.

Files added: `cells_220.json` (SHA-256
`1cc11168e1f60adfe72092f980dec6c532148d2ca68f6f51fcc02777550c0b67`),
`cells_220.txt`, `verify_220.py` (independent finite check:
`python3 verify_220.py`), `DefectClosure220.lean`, and
`figures/fig1-initial-configuration-220.svg` (red cells are the
K232-splice side, black cells the H221-lineage side).

![Initial configuration: 220 black cells](figures/fig1-initial-configuration-220.svg)

**Timestamp:** an OpenTimestamps proof over
`timestamps-220/manifest-220-final-2026-12-23.md` (manifest SHA-256
`bcc9fa45df43353209cb9076428de4dea7fdde95b5be490c837dae1630a39f76`,
listing the SHA-256 hashes of the 220 files above) was stamped on
2026-12-23; the proof is included base64-encoded as
`timestamps-220/manifest-220-final-2026-12-23.md.ots.b64.txt`
(decode with `base64 -d`). At stamping time the Bitcoin anchoring was
pending calendar confirmation; run `ots upgrade` and `ots verify` on the
decoded proof to complete verification. The timestamp shows the listed
hashes existed by the anchoring time; it does not by itself prove
priority, authorship, or discovery time.
