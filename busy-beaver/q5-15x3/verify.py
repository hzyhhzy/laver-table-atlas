"""Check the fifteen-state ternary machine against its local certificate."""
import json
import re
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_table(cert):
    k, n = cert["alphabet"], cert["working_states"]
    rows = {}
    for line in (HERE / cert["table"]).read_text(encoding="utf-8").splitlines():
        label, *tokens = line.split()
        state = int(label)
        assert 1 <= state <= n and state not in rows and len(tokens) == k
        row = []
        for token in tokens:
            match = re.fullmatch(r"([0-3])([LR])(\d+)", token)
            assert match, token
            ink, turn, target = match.groups()
            assert int(ink) < k and 0 <= int(target) <= n
            assert int(target) or token == "1R0"
            row.append((int(ink), 1 if turn == "R" else -1, int(target)))
        rows[state] = row
    assert set(rows) == set(range(1, n + 1))
    return rows


class Machine:
    def __init__(self, table, state=1, head=0, tape=None):
        self.table, self.state, self.head = table, state, head
        self.tape, self.steps = dict(tape or {}), 0

    def step(self):
        b, d, self.state = self.table[self.state][self.tape.get(self.head, 0)]
        if b:
            self.tape[self.head] = b
        else:
            self.tape.pop(self.head, None)
        self.head += d
        self.steps += 1

    def until(self, target, cap):
        for _ in range(cap):
            if target(self) or not self.state:
                break
            self.step()
        assert target(self), (self.state, self.head, self.steps)


def block(start, n, ink):
    return {i: ink for i in range(start, start + n)} if ink else {}


def literal(word):
    return {i: int(v) for i, v in enumerate(word) if v != "0"}


def kernel(c, t, logical=None):
    """Verify every literal transition used in the unrestricted-length sweeps."""
    s = c["roles"]
    w, sep = c["word"], c["separator"]
    a, mid, cut, al, sl, tr, cr = c["copy"]
    z = c["counter"]
    b, m, f, g, e = (z[x] for x in ("background", "marker", "fresh", "guard", "extra"))
    tail = z["scheme"] == "tail"

    def check(src, ink, out, direction, dst):
        assert t[s[src]][ink] == (out, direction, 0 if dst == "halt" else s[dst]), (src, ink)
        if logical is not None:
            logical.setdefault(src, {})[ink] = ({out}, direction, dst)

    cold = Machine(t)
    if c["alphabet"] == 3:
        for _ in range(5):
            cold.step()
        assert (cold.state, cold.head, cold.tape) == (s["begin"], 3, block(-1, 4, a))
    else:
        for _ in range(3):
            cold.step()
        assert (cold.state, cold.head, cold.tape) == (s["take"], -3, {-2: mid, -1: w, 0: sep})
    check("row", 0, w, -1, "trim")
    check("trim", a, mid, -1, "take")
    check("begin", 0, mid, -1, "take")
    for v in ({w} if c["alphabet"] == 3 else {a, w}):
        check("begin", v, a, 1, "begin")
    check("seed", a, cut, -1, "left")
    check("take", a, tr, 1, "middle")
    for v in {w, mid}:
        check("middle", v, cr, 1, "middle")
    for v in (0, sep):
        check("middle", v, w, -1, "cutend")
    check("cutend", cr, sep, -1, "left")
    for ink, out in ((cr, mid), (tr, cut), (a, sl)):
        check("left", ink, out, -1, "left")
    check("left", 0, 0, -1, "append")
    check("append", a, al, -1, "append")
    check("append", 0, a, 1, "right")
    if "rightsource" in s:
        check("right", al, a, 1, "right")
        check("right", 0, 0, 1, "rightsource")
        check("rightsource", sl, a, 1, "rightsource")
        check("rightsource", cut, mid, -1, "take")
    else:
        for v in {al, sl}:
            check("right", v, a, 1, "right")
        check("right", 0, 0, 1, "right")
        check("right", cut, mid, -1, "take")
    for v in (0, sep):
        check("pop", v, 0, 1, "pop")
    check("pop", w, a, 1, "row")
    check("row", w, a, 1, "row")
    if tail:
        check("row", sep, g, 1, "next")
    else:
        check("row", sep, e, 1, "first")
        check("first", w, g, 1, "next")
    for v in {w, mid}:
        check("next", v, f, -1, "seek")
    check("next", 0, 1, 1, "halt")
    check("next", sep, sep, -1, "finish" if tail else "last")
    if tail:
        check("finish", b, sep, -1, "last")
    check("seek", b, b, -1, "seek")
    check("seek", m, b, 1, "back")
    check("seek", g, g, 1, "reset")
    for src, color in (("back", b), ("reset", m)):
        check(src, b, color, 1, src)
        check(src, f, b if tail else color, 1, "next")
    # Both admissible inks are wiped by the rightward pop sweep.
    erased = ([("last", m, "wipe"), ("last", g, "kill"), ("wipe", m, "wipe"), ("wipe", g, "kill")]
              if tail else [("last", m, "erasemark"), ("last", g, "eraseextra"),
                            ("erasemark", m, "erasemark"), ("erasemark", g, "eraseextra"),
                            ("eraseextra", e, "kill")])
    for src, ink, dst in erased + [("kill", a, "kill")]:
        out, d, target = t[s[src]][ink]
        assert out in (0, sep) and (d, target) == (-1, s[dst])
        if logical is not None:
            logical.setdefault(src, {})[ink] = ({0, sep}, -1, dst)
    check("kill", 0, 0, 1, "pop")
    check("last", b, w if tail else sep, -1, "restore")
    for v in {b, m}:
        check("restore", v, w, -1, "restore")
    check("restore", g, w, -1, "seed" if tail else "unextra")
    if not tail:
        check("unextra", e, w, -1, "seed")
    assert a == 1 and len({b, m, g}) == 3 and f != b and w == mid


def incompatible_modes(modes, alphabet):
    """Check a lower bound *for these specified single-step modes* without a solver."""
    witnesses = {
        3: "pop row trim seed take middle left append right next reset finish last kill restore",
        4: "trim seek reset last eraseextra restore unextra seed begin take left right",
    }
    forbidden = set()
    pairs = list(combinations(sorted(modes), 2))
    while True:
        new = set()
        for a, b in pairs:
            if (a, b) in forbidden:
                continue
            for ink in modes[a].keys() & modes[b].keys():
                inks1, d1, dst1 = modes[a][ink]
                inks2, d2, dst2 = modes[b][ink]
                conflict = (not (inks1 & inks2) or d1 != d2 or (dst1 == "halt") != (dst2 == "halt")
                            or tuple(sorted((dst1, dst2))) in forbidden)
                if conflict:
                    new.add((a, b))
                    break
        if not new:
            break
        forbidden.update(new)
    witness = sorted(witnesses[alphabet].split())
    assert len(set(witness)) == len(witness)
    assert all(pair in forbidden for pair in combinations(witness, 2))
    return len(witness)


class RecordedRow(list):
    def __init__(self, contents):
        super().__init__(contents)
        self.used = set()

    def __getitem__(self, symbol):
        self.used.add(symbol)
        return super().__getitem__(symbol)


def can_identify(rows, first, second):
    """The least equivalence on old states forced by identifying first and second."""
    parent = list(range(len(rows) + 1))

    def leader(state):
        while parent[state] != state:
            state = parent[state]
        return state

    pending = [(first, second)]
    while pending:
        left, right = map(leader, pending.pop())
        if left == right:
            continue
        members = [s for s in rows if leader(s) in (left, right)]
        parent[right] = left
        for symbol in range(len(rows[first])):
            transitions = [rows[s][symbol] for s in members if symbol in rows[s].used]
            if not transitions:
                continue
            ink, direction, dst = transitions[0]
            for new_ink, turn, new_dst in transitions[1:]:
                if (ink, direction) != (new_ink, turn) or bool(dst) != bool(new_dst):
                    return False
                if dst and new_dst:
                    pending.append((dst, new_dst))
    return True


def windows(c, tab):
    lengths = []
    for item in c["windows"]:
        m = Machine(tab, c["roles"]["take"], 0, literal(item["input"]))
        for _ in range(item["steps"]):
            assert 0 <= m.head < len(item["input"]) and m.state
            m.step()
        assert (m.state, m.head, m.tape) == (item["exit"], item["head"], literal(item["output"]))
        lengths.append(m.steps)
    return lengths


def copies(c, tab):
    a, mid, cut = c["copy"][:3]
    w, sep, roles = c["word"], c["separator"], c["roles"]
    count = 0
    for size, length, old, preload, boundary in product(range(13), range(6), (0, 1, 4), (0, 1), (0, sep)):
        far = size + length + old + 2
        tail = {far: sep, far + 1: w, far + 3: a}
        tape = block(0, size, a) | block(size + 1, length, w) | block(size + length + 2, old, w) | tail
        if boundary:
            tape[size + length + 1] = boundary
        if preload:
            tape[size] = cut
            m = Machine(tab, roles["left"], size - 1, tape)
        else:
            tape.update({i: w for i in range(0, size, 1 if c["alphabet"] == 3 else 2)})
            m = Machine(tab, roles["begin"], 0, tape)
        want = block(-1 - size - preload, size + preload, a) | block(0, length + 1, mid)
        want.update(block(length + 2, size + old, w) | tail)
        if size or boundary:
            want[length + 1] = sep
        m.until(lambda v: v.state == roles["take"] and v.head == -1 and v.tape == want, 15_000)
        setup = 2 * size + 4 if preload else size + 1
        assert m.steps == setup + size * (2 * size + 2 * length + 7 + 2 * preload)
        count += 1
    return count


def counted(c, start, size):
    z = c["counter"]
    h = (1 << size.bit_length()) - size
    if z["scheme"] == "tail":
        return (block(start - 1, 1, z["guard"]) | block(start, h - 1, z["marker"])
                | block(start + h - 1, size - h + 1, z["background"]))
    return (block(start - 1, 1, z["extra"]) | block(start, 1, z["guard"])
            | block(start + 1, h - 1, z["marker"]) | block(start + h, size - h, z["background"]))


def counter(c, tab, width=258):
    roles, w, sep = c["roles"], c["word"], c["separator"]
    m = Machine(tab, roles["row"], -1, {-1: sep} | block(0, width, w))
    for n in range(1, width + 1):
        m.until(lambda v: v.state == roles["next"] and v.head == n, 2*n + 10)
        assert m.tape == counted(c, 0, n) | block(n, width - n, w), n
    return width


def boundary_updates(c, tab):
    # Start at a proven encoding close to a much larger dyadic rollover.
    w, sep, state = c["word"], c["separator"], c["roles"]["next"]
    lengths = [(1 << exponent) + delta for exponent in range(9, 15) for delta in (-1, 0, 1)]
    for n in lengths:
        m = Machine(tab, state, n, counted(c, 0, n) | {n: w, n + 1: sep})
        m.until(lambda v: v.state == state and v.head == n + 1, 2 * n + 10)
        assert m.tape == counted(c, 0, n + 1) | {n + 1: sep}
    return len(lengths)


def finite_table(width):
    rows = [[0] * (width + 1) for _ in range(width + 1)]
    rows[width] = list(range(width + 1))
    for left in range(width - 1, 0, -1):
        row = rows[left]
        row[1] = left + 1
        for right in range(2, width + 1):
            row[right] = rows[row[right - 1]][left + 1]
    return rows


def product_value(rows, p, q):
    if not p:
        return q - 1
    width = len(rows) - 1
    ceiling = 1 << (q - 2).bit_length()
    return width - rows[width - p][(ceiling - q) % width + 1]


def verify_return(c, machine, x, bank, d):
    if x:
        machine.until(lambda v: not v.state, 350_000)
        assert machine.head == bank + d + 1
        assert machine.tape == block(bank - 1 - x, x, 1) | counted(c, bank, d) | {bank + d: 1}
    else:
        want = block(bank, d, 1)
        machine.until(lambda v: v.state == c["roles"]["row"] and v.head == bank + d and v.tape == want, 350_000)


def products(c, tab):
    w, sep, roles = c["word"], c["separator"], c["roles"]
    rows, totals = finite_table(32), [0, 0]
    for p in range(11):
        for q in range(2 if p else 1, 19):
            x = product_value(rows, p, q)
            start = p + q + 1
            operands = block(0, p, w) | {p: sep} | block(p + 1, q - 1, w) | {start - 1: sep}
            for d in (5, 8, 13):
                m = Machine(tab, roles["row" if p else "pop"], 0, operands | block(start, d, w))
                verify_return(c, m, x, start, d)
                totals[bool(x)] += 1
    return totals


def stacks(c, tab):
    # Start *inside* a recursion, with several live arguments still to be popped.
    w, sep, roles = c["word"], c["separator"], c["roles"]
    rows, totals = finite_table(64), [0, 0]
    for p in range(12):
        for q in range(2, 10):
            args = [q, 2 + (p + q) % 8, 2 + (3*p + q) % 9, 2 + (p + 2*q) % 10]
            if p % 3 == 0:
                args.append(13)
            end, x = p, p
            tape = block(0, p, w)
            for value in args:
                tape[end] = sep
                tape.update(block(end + 1, value - 1, w))
                end += value
                x = product_value(rows, x, value)
            tape[end] = sep
            bank, d = end + 1, 9 + (p + q) % 7
            machine = Machine(tab, roles["row" if p else "pop"], 0, tape | block(bank, d, w))
            verify_return(c, machine, x, bank, d)
            totals[bool(x)] += 1
    return totals


def trials(c, tab):
    w, sep, roles = c["word"], c["separator"], c["roles"]
    m = Machine(tab)
    times = []
    for n in (12, 24, 48):
        p, q = n - 5, n - 7
        def root(v):
            if v.state != roles["next"]:
                return False
            start = v.head - 4
            want = block(start - p - 1, p, 1) | counted(c, start, 4) | block(start + 4, q - 5, w)
            return v.tape == want | {start + q - 1: sep} | block(start + q, p, w)
        m.until(root, 350_000)
        times.append(m.steps)
    assert times == [290, 2553, 14552], times
    small = Machine(tab, roles["begin"], 0, block(0, 3, w) | {4: w})
    small.until(lambda v: not v.state, 250_000)
    counts = [sum(v == i for v in small.tape.values()) for i in range(1, c["alphabet"])]
    assert small.steps == 116478 and counts == [20, 1]
    return times, small.steps, counts


if __name__ == "__main__":
    cert = json.loads((HERE / "certificate.json").read_text(encoding="utf-8"))
    assert (cert["alphabet"], cert["working_states"]) == (3, 15)
    table = {state: RecordedRow(row) for state, row in load_table(cert).items()}
    modes = {}
    kernel(cert, table, modes)
    lower = incompatible_modes(modes, cert["alphabet"])
    assert lower == cert["working_states"]
    local = windows(cert, table)
    proof_reads = {s: r.used.copy() for s, r in table.items()}
    print(cert["table"], "kernel OK", "windows", local, "copies", copies(cert, table),
          "counter", counter(cert, table), "dyadic updates", boundary_updates(cert, table),
          "products", products(cert, table), "stacks", stacks(cert, table),
          "trials", trials(cert, table))
    assert all(r.used == proof_reads[s] for s, r in table.items())
    pairs = list(combinations(table, 2))
    assert all(not can_identify(table, a, b) for a, b in pairs)
    print("Literal instructions used by proof:", sum(map(len, proof_reads.values())),
          "conflicting working-state identifications:", len(pairs), "incompatible core modes:", lower)
