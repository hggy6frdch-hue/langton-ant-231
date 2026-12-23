#!/usr/bin/env python3
"""Independent finite verification of the H221 seed (class C).

Simulates classical two-colour Langton's ant from cells_221.json,
start (7,-15) facing north (white: right, black: left, flip, move).
Checks: 221 distinct cells; first arrival at reference pose
(-8,40) north at step 20114 with 1937 black cells; subsequent lap
starts P_n = (-8-2n, 40+2n) north with lap lengths 2488+128n
for n = 0..12 (finite observation only; permanence is the Lean
defect-closure certificate, not this script).
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, "cells_221.json")))
black = {tuple(c) for c in d["cells"]}
assert len(black) == 221, len(black)
x, y, h = 7, -15, 0  # h: 0=N,1=E,2=S,3=W
dirs = [(0, 1), (1, 0), (0, -1), (-1, 0)]
targets = {(-8 - 2 * n, 40 + 2 * n): n for n in range(14)}
hits = {}
t = 0
while len(hits) < 14 and t < 200000:
    if h == 0 and (x, y) in targets and targets[(x, y)] not in hits:
        hits[targets[(x, y)]] = (t, len(black))
    if (x, y) in black:
        h = (h - 1) % 4
        black.discard((x, y))
    else:
        h = (h + 1) % 4
        black.add((x, y))
    x += dirs[h][0]
    y += dirs[h][1]
    t += 1

assert hits[0] == (20114, 1937), hits[0]
laps = [hits[n + 1][0] - hits[n][0] for n in range(13)]
assert laps == [2488 + 128 * n for n in range(13)], laps
print("PASS cells=221 sync_t=20114 sync_black=1937 laps=", laps)
