"""The parked redstone machine, in the public save's world coordinates."""

from dataclasses import dataclass
from itertools import product
from pathlib import Path
import re

from lettering import exhibit_blocks


HERE = Path(__file__).resolve().parent
TABLE = HERE.parents[1] / 'q5-27' / 'transitions.txt'


@dataclass(frozen=True)
class Rule:
    write: int
    move: str
    target: int


def read_rules():
    rules = []
    for line in TABLE.read_text(encoding='utf-8').splitlines():
        if not line.strip():
            continue
        state, zero, one = line.split()
        if int(state) != len(rules) + 1:
            raise ValueError(f'Unexpected state in {line!r}')
        pair = []
        for token in (zero, one):
            match = re.fullmatch(r'([01])([←→])(\d+)', token)
            if not match or int(match[3]) > 27:
                raise ValueError(f'Invalid transition {token!r}')
            pair.append(Rule(int(match[1]), 'L' if match[2] == '←' else 'R', int(match[3])))
        rules.append(pair)
    if len(rules) != 27:
        raise ValueError('Expected 27 states on this board')
    return rules


def axis_span(text):
    ends = [int(value) for value in text.split('..')]
    if len(ends) > 2 or ends[-1] < ends[0]:
        raise ValueError(f'Invalid inclusive coordinate range {text!r}')
    return range(ends[0], ends[-1] + 1)


def load_frame():
    blocks = {}
    state = None
    for line in (HERE / 'parked-layout.txt').read_text(encoding='utf-8').splitlines():
        if not line or line.startswith('#'):
            continue
        if not line.startswith(' '):
            state = line
            continue
        fields = line.split()
        if state is None or len(fields) != 3:
            raise ValueError(f'Invalid layout entry {line!r}')
        for pos in product(*(axis_span(field) for field in fields)):
            if pos in blocks:
                raise ValueError(f'Overlapping frame at {pos}')
            blocks[pos] = state
    return blocks


def program_board(rules):
    taps = {}
    signs = {(232, 57, 249): ['Laver Table q(5)', 'N: Board the boat',
                              'S: Rule decks', 'Lever: Run / Stop']}
    for index, pair in enumerate(rules):
        deck, slot = divmod(index, 9)
        y = 69 + 8 * deck
        z = 269 + 4 * slot
        label = [f'State {index + 1}']
        for bit, rule in enumerate(pair):
            # Registers store state minus one. A copper bulb toggles on an edge.
            delta = index ^ (rule.target - 1) if rule.target else 0
            outputs = [rule.write != bit, rule.move == 'R', rule.target == 0]
            outputs.extend(bool(delta & (1 << n)) for n in range(4, -1, -1))
            if any(outputs):
                # Each populated row checks Q0..Q4, the read bit and the dock strobe.
                # At rest the positive rails are low and their inverses are high.
                inputs = [bool(index & (1 << n)) for n in range(5)] + [bool(bit), True]
                for rail, positive in enumerate(inputs):
                    x = 244 - 4 * rail - (0 if positive else 2)
                    lit = 'true' if positive else 'false'
                    taps[x, y + 2, z + 2 * bit - 1] = f'redstone_wall_torch[facing=west,lit={lit}]'
            for column, enabled in enumerate(outputs):
                if enabled:
                    taps[217 - 2 * column, y, z + 2 * bit] = 'redstone_wall_torch[facing=south,lit=false]'
            label.append(f'{bit} > {rule.write}   {rule.move}   {rule.target or "HALT"}')
        signs[247, y + 1, z] = [*label, '']
        if slot == 0:
            signs[247, y + 1, 266] = [f'Deck {deck + 1}  |  {index + 1}-{index + 9}',
                                       'Read > Write', 'L / R = move', 'Last = next state']
    return taps, signs


def build_model():
    blocks = load_frame()
    taps, signs = program_board(read_rules())
    # The feeder holds the westernmost blank at rest. The other 40 are already on lane zero.
    tape = {(x, 60, 229): 'cobblestone' for x in range(241, 281)}
    for group in (taps, tape, exhibit_blocks()):
        if not blocks.keys().isdisjoint(group):
            raise ValueError('Generated blocks intersect the fixed layout')
        blocks.update(group)
    actual_signs = {p for p, material in blocks.items() if material.startswith('dark_oak_sign[')}
    if signs.keys() != actual_signs:
        raise ValueError('Sign text and sign positions differ')
    return blocks, signs
