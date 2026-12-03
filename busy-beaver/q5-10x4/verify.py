"""Independent checks of the four-symbol ten-state table, using only the standard library."""
import json
import re
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
info = json.loads((HERE / "roles.json").read_text())
role = info["roles"]
physical = {int(i): v for i, v in info["physical_colors"].items()}
logical = {v: i for i, v in physical.items()}
table = {}
for line in (HERE / "transitions.txt").read_text().splitlines():
    number, *cells = line.split()
    assert len(cells) == 4
    row = {}
    for char, instruction in enumerate(cells):
        write, direction, target = re.fullmatch(r"([0-3])([LR])(\d+)", instruction).groups()
        row[logical[char]] = (logical[int(write)], 1 if direction == "R" else -1, int(target))
    table[int(number)] = row
assert set(table) == set(range(1, 11))
assert all(t in range(11) for row in table.values() for _, _, t in row.values())

def sparse(word, start=0):
    return {start + i: v for i, v in enumerate(word) if v}

def move(state, head, tape):
    ink, direction, dest = table[state][tape.get(head, 0)]
    if ink:
        tape[head] = ink
    else:
        tape.pop(head, None)
    return dest, head + direction

def at(state, head, tape, targets, bound):
    for step in range(bound + 1):
        for dest, pos, content in targets:
            if (state, head) == (dest, pos) and tape == content:
                return step
        if not state:
            break
        state, head = move(state, head, tape)
    raise AssertionError(("missed configuration", bound, state, head, len(tape)))

def check_logical_edges():
    count = 0
    for name, row in info["logical"].items():
        for char, edge in enumerate(row):
            if edge == ".":
                continue
            b = int(edge[0])
            d = 1 if edge[1] == "R" else -1
            assert table[role[name]][char] == (b, d, role[edge[2:]])
            count += 1
    return count

def local_trace(name, head, word):
    state = role[name]
    tape = sparse(word)
    trace = []
    for _ in range(65):
        key = (state, head, tuple(tape.get(j, 0) for j in range(4)))
        if key in trace:
            break
        trace.append(key)
        if not 0 <= head < 4 or not state:
            break
        state, head = move(state, head, tape)
    return trace

def local_join(raw, valid):
    starts = local_trace("take", 0, raw)
    for j, x in enumerate(starts):
        for name, h, w in valid:
            ref = local_trace(name, h, w)
            if x in ref:
                return (j, x, name, h, w, ref.index(x))
    raise AssertionError(("missing local join", raw))

def check_ports():
    # Logical colours: 3 active, 1 waiting, 2 delimiter; 0 is blank.
    joined = [("begin", j, (3,) * j + (1,) * (4 - j)) for j in range(5)]
    split = [("begin", j, (3,) * j + (1,) * (2 - j) + (0, 1)) for j in range(3)]
    split += [("seed", 2, (3, 3, 3, 1)), ("leftsource", 1, (3, 3, 3, 1))]
    numeric = [("next", 1, (1, 1, 1, 1)), ("row", 0, (2, 1, 1, 1))]
    return [
        local_join((0, 1, 1, 2), joined),
        local_join((0, 1, 2, 1), split),
        local_join((0, 1, 1, 1), numeric),
    ]

def check_copier():
    checks = 0
    for s, mid, u, seed, boundary in product(range(7), range(6), range(4), range(2), (0, 2)):
        if s == 0 and boundary == 0:
            continue
        # An extra argument after the bank detects unintended changes to the suffix.
        tail = (2, 1, 1, 2, 1)
        word = (3,) * s + (3 if seed else 1,) + (1,) * mid + (boundary,) + (1,) * u + tail
        expected = (3,) * (s + seed) + (0,) + (1,) * (mid + 1) + (2,) + (1,) * (s + u) + tail
        dest = sparse(expected, -1 - s - seed)
        name, head = ("seed", s) if seed else ("take", s - 1)
        at(role[name], head, sparse(word), [(role["take"], -1, dest)], 5000)
        checks += 1
    return checks

def small_table(width):
    # Positive representatives; width denotes zero. Build independent forward rows.
    rows = {width: list(range(1, width + 1))}
    for a in range(width - 1, 0, -1):
        val = a + 1
        period = [val]
        while val < width:
            line = rows[val]
            val = line[a % len(line)]
            assert val > period[-1]
            period.append(val)
        assert len(period) & (len(period) - 1) == 0
        rows[a] = period
    return rows

def check_arithmetic():
    W = 32
    rows = small_table(W)
    total = [0, 0]
    for p, q, bank in product(range(1, 11), range(2, 15), (5, 10)):
        C = 1 << (q - 2).bit_length()
        line = rows[W - p]
        value = W - line[(C - q) % len(line)]
        w = (3,) * p + (1,) + (1,) * (q - 1) + (2,) + (1,) * bank
        s, h, tape = role["next"], p + 1, sparse(w)
        end = p + q + 1 + bank
        for n in range(220000):
            if not s:
                assert value and end - max(tape) == 0
                tailmark = (1 << bank.bit_length()) - bank
                wanted = (3,) * value + (1,) + (3,) * (tailmark - 1) + (2,) * (bank - tailmark + 1) + (1,)
                assert tape == sparse(wanted, end - len(wanted) + 1)
                total[1] += 1
                break
            if s == role["row"] and h == end and tape == sparse((3,) * bank, end - bank):
                assert value == 0
                total[0] += 1
                break
            s, h = move(s, h, tape)
        else:
            raise AssertionError(("small arithmetic budget", p, q))
    return total

def check_blank():
    cold = [(role["begin"], 0, {-1: 3, 1: 1})]
    assert at(1, 0, {}, cold, 4) == 4
    state, head, tape = 1, 0, {}
    hits = []
    for n in range(6000):
        N = (16, 32)[len(hits)]
        p, q, bank = N - 5, N - 7, N - 6
        if state == role["take"] and tape.get(head, 0) == 0:
            expected = (3,) * p + (0,) + (1,) * (q - 1) + (2,) + (1,) * bank
            if tape == sparse(expected, head - p):
                hits.append((N, n))
                if len(hits) == 2:
                    assert hits == [(16, 676), (32, 5265)], hits
                    return hits
        assert state
        state, head = move(state, head, tape)
    raise AssertionError(("cold run", hits))

if __name__ == "__main__":
    print("Logical edges", check_logical_edges())
    print("Local contacts", check_ports())
    print("Copy tapes", check_copier())
    print("Zero / positive products", check_arithmetic())
    print("Trials reached from blank", check_blank())
