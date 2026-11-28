# [How the 27-state redstone machine works · 中文](DESIGN.md)

[Downloads and quick start](README.en.md) · [54 transitions](../q5-27/transitions.txt) · [Mathematical construction and proof](../q5-27/proof.md)

## Follow the first step

The machine starts in state 1 with the head at address 0 and a blank tape. The first state sign reads `0 > 1   L   11`. After the lever is switched on, the stone for address 0 changes from the zero lane to the one lane, the head moves one logical cell left, and the controller enters state 11. The second step reads zero at address −1, writes one, and moves left into state 12.

| At the dock | State | Head address | Addresses holding a one | Logical tape length |
| --- | ---: | ---: | --- | ---: |
| Initially | 1 | 0 | None | 41 |
| After trip 1 | 11 | −1 | 0 | 43 |
| After trip 2 | 12 | −2 | −1, 0 | 45 |

In this repository, $q(5)$ denotes the first order at which the first row of an ordinary binary Laver table has period 32. On an abstract, two-way infinite tape this machine halts exactly when $q(5)$ exists. At halt it leaves $2^{q(5)}+3$ ones. Each step can add at most one new one, giving a lower bound on the runtime from a blank tape. The Minecraft world lets you watch finite prefixes of that computation. [Proof](../q5-27/proof.md)

## How the dock selects a rule

Take the dark glass walkway south from spawn and climb the ladder at `(249, 57, 266)`. The walkways on Y=69, 77 and 85 serve states 1–9, 10–18 and 19–27 respectively. Each deck has nine signs. The first rule on a sign handles a zero and the second handles a one.

Five copper bulbs store the current state minus one in binary. They share Y=68 and Z=262.

| X | 203 | 205 | 207 | 209 | 211 | 213 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Meaning | 1 | 2 | 4 | 8 | 16 | Halt |

On the dock's timing pulse, the rule board selects a row using the five state bits and the returning read bit. Three outputs say whether to flip the symbol, move right, and halt. The other five select which state bulbs to toggle. For the transition from state 1 to state 11, the register must change from 0 to 10, so only the bulbs with weights 2 and 8 toggle. Target state 0 sets a separate halt lamp.

## One round trip reads, writes and extends the tape

The dock retains the state and the read bit brought home on the previous trip. The shuttle departs with the write and movement instructions plus cobblestone for the tape. The outbound pass applies the write at the head, and an end stop sends the train home. On its return pass it samples the updated head position and carries that bit to the dock for the next step. Several piston assemblies travel in synchrony. The tape and head can wait in place without a redstone line back to the controller.

Look down at Y=60. A stone at Z=229 encodes zero, and a stone at Z=231 encodes one. The feeder holds the westernmost blank while the shuttle is parked. Each sweep moves the existing tape one block east, cell by cell, and supplies a new blank at each logical end. The dots below are the new blanks. The letters track the same five old cells.

```text
Before      A B C D E
After       · A B C D E ·     east →
```

After $n$ trips, logical address $a$ lies at physical $X=260+n+a$. The represented addresses run from $-20-n$ to $20+n$. A logical move left therefore leaves the head in the same physical column. A logical move right advances it two physical columns. The one written on the first trip can be found at `(261, 60, 231)`. Since the head moves at most one cell per step, it retains at least the initial 20-cell margin at either end.

Each step takes a single round trip, but that trip grows longer as the tape expands. Riding the boat keeps nearby chunks loaded. When the dock unloads in the distance, its bulbs and parked components retain their states until the shuttle returns. The game world's border limits the actual distance available.

## Using the schematic

Load the schematic with Litematica in a Java 26.3 creative world. Paste the whole build in its original orientation with entities enabled. The tested placement translates the machine without rotation or mirroring. Pick open air and leave the east side free for future tape growth. The initial bounding box including the signs and lettering is **136 × 79 × 164 blocks** (X, Y, Z). It contains **19,218 non-air blocks, 31 double-sided signs and one boat**. With the schematic origin at `(166, 50, 164)`, the coordinates in this guide apply directly. For other placements, add the same offset to every coordinate.

## Build from source

Run these commands in the `busy-beaver/minecraft` directory of this repository. The build requires Python 3.10 or later and `nbtlib`. Once the dependency is installed, the generator writes both formats offline and needs no game installation.

```sh
python -m pip install -r generator/requirements.txt
python generator/build.py
python generator/verify.py
```

The output goes to `.build/`. To use a different directory, run `python generator/build.py --output my-build`, followed by `python generator/verify.py my-build`. To check the files included in this repository, run `python generator/verify.py downloads`.

| Part | Source |
| --- | --- |
| State decoder, output torches, rule signs and initial tape | [model.py](generator/model.py) reads the [transition table in this repository](../q5-27/transitions.txt) |
| Parked pistons, feeders, chassis and fixed wiring | [parked-layout.txt](generator/parked-layout.txt), giving inclusive X, Y and Z ranges for each block state |
| Block lettering for the title, URL and nine modules | [lettering.py](generator/lettering.py) |
| Save and schematic encoding, spawn and void terrain | [formats.py](generator/formats.py) · [World settings](generator/level.snbt) · [Terrain settings](generator/world-gen.snbt) |

The fixed buses are routed for this particular 27-state program. Changing the program calls for checking that each bus reaches its new torch positions. The verifier decodes the two files independently and compares block states, locations, both faces of all signs and the boat position.

## What was tested

| Test | Observed result |
| --- | --- |
| Rule board | All 54 state/read inputs were applied in game. The write, direction, halt and state outputs matched in every case. |
| Complete machine | This layout ran for 300 continuous physical round trips in vanilla Java 26.3, with the entire tape checked after each return. Step 300 had state 7, head −6, and 19 ones. |
| Longer program check | The physical rule board with bounded test memory reached state 7, head −24, and 55 ones at step 2,630. This test exercised the rule board. |
| Files built from this directory | The creative save reopened and completed two trips, reaching states 11 and 12. Litematica 0.29.1 loaded the schematic, compared it cell by cell with the original, and pasted it at an offset. The relocated machine completed its first trip in 1,232 game ticks, reached state 11, and passed the 43-cell tape check. |
