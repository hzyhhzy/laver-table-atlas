"""Independent finite checks of the delivered numeric machine. Standard library only."""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read():
    data = json.loads((HERE / "roles.json").read_text(encoding="utf-8"))
    table = {}
    for index, line in enumerate((HERE / "transitions.txt").read_text().splitlines(), 1):
        number, *fields = line.split()
        assert int(number) == index and len(fields) == 2
        row = []
        for instruction in fields:
            bit, move, dest = re.fullmatch(r"([01])([LR])(\d+)", instruction).groups()
            row.append((int(bit), 1 if move == "R" else -1, int(dest)))
        table[index] = row
    assert all(t in table or t == 0 for row in table.values() for _, _, t in row)
    assert len(table) == 26 and data["geometry"][7] == 16
    names = data["states"]
    assert names["boot"] == 1 and names["HALT"] == 0
    for state, row in data["rules"].items():
        for bit, edge in enumerate(row):
            if edge != ".":
                assert table[names[state]][bit] == (
                    int(edge[0]), 1 if edge[1] == "R" else -1, names[edge[2:]])
    return table, names, data


def forward(width):
    rows = {width: [width, *range(1, width + 1)]}
    for a in range(width - 1, 0, -1):
        row = [width, a + 1]
        while len(row) <= width:
            row.append(rows[row[-1]][a + 1])
        rows[a] = row
    return rows


class Tape:
    def __init__(self, table, state=1, position=0, ones=()):
        self.table, self.state, self.pos = table, state, position
        self.ones, self.steps = set(ones), 0

    def step(self):
        bit, move, target = self.table[self.state][int(self.pos in self.ones)]
        if bit:
            self.ones.add(self.pos)
        else:
            self.ones.discard(self.pos)
        self.pos += move
        self.state = target
        self.steps += 1

    def until(self, predicate, cap=800000):
        for _ in range(cap + 1):
            if predicate(self):
                return
            if not self.state or abs(self.pos) > 4000 or _ == cap:
                break
            self.step()
        raise AssertionError(("checkpoint", self.steps, self.state, self.pos))


def wordbits(word, start=0):
    return {start + i for i, x in enumerate(word) if x}


def copy_interfaces(table, ns, data):
    a, b, u, v, A, B, C, col, cut, k, gap, tail, w, width = data["geometry"]
    style, bg, temp, mark, ct, al, delay = data["counter"]
    m = 1 - bg

    # Explore only within a literal window. Equality at its boundary also fixes
    # every cell outside, which has remained untouched on both paths.
    def trajectory(s, h, word, specification=False):
        trace = set()
        for _ in range(100):
            item = s, h, word
            if item in trace:
                break
            trace.add(item)
            if not (0 <= h < width) or s in (0, "HALT"):
                break
            if specification:
                edge = data["rules"][s][word[h]]
                if edge == ".":
                    break
                digit, move, s = int(edge[0]), 1 if edge[1] == "R" else -1, edge[2:]
            else:
                digit, move, s = table[s][word[h]]
            word = word[:h] + (digit,) + word[h+1:]
            h += move
        if specification:
            return {(ns[s], h, w) for s, h, w in trace}
        return trace

    def check(word, starts, entry="take", head=0):
        path = trajectory(ns[entry], head, word)
        assert any(path & trajectory(s, h, w, True) for s, h, w in starts), word

    for L, joining in ((a, True), (b, False)):
        word = tuple(int(x not in (0, L + 2) and not (delay and x == 1)) for x in range(width))
        goal = tuple(int(joining or x != cut) for x in range(width))
        seeded = B if joining else C
        last = width if joining else cut
        s = "seed" if seeded else "copy"
        starts = [(s, h, goal) for h in range(-1, last + int(not seeded))]
        if not joining and seeded and ct == 1:
            starts.append(("central", cut, goal))
        check(word, starts)

    numeric_cases = 0
    for sep in range(min(5, width), width + 1):
        word = tuple(int(x not in (0, sep) and not (delay and x == 1)) for x in range(width))
        starts = []
        for t in range(0 if style else 1, min(width, sep)):
            goal = list(word)
            goal[0], goal[1] = m, 1
            h = (1 << t.bit_length()) - t if t else 1
            for j in range(1, t + 1):
                if style:
                    goal[j] = m if j < h else bg
                else:
                    goal[j] = m if j == h else bg
            starts.append(("scan", t + 1, tuple(goal)))
        check(word, starts)
        numeric_cases += 1
    extra = 0
    if data["rules"].get("dec", [None])[0] == ".":
        assert data["rules"]["row"][0] == "1Rdec"
        for state, length, first_head in (("boot", w, 0), ("dec", gap-1, -1)):
            filled = (1,)*length + tuple(tail)
            assert len(filled) <= width
            filled += (0,)*(width-len(filled))
            starts = [("seed" if A else "copy", h, filled)
                      for h in range(first_head, length+int(not A))]
            check((0,)*width, starts, state)
            extra += 1
    elif "pre0" in data["rules"]:
        start, skip = "dec", 0
        while data["rules"][start][0] != ".":
            following = "pre" + str(skip)
            assert data["rules"][start][0] == "1R" + following
            skip += 1
            start = following
        assert ns["boot"] == ns["pre0" if C else "dec"] and gap-1 == w+C and skip >= C
        length = w+C-skip
        filled = (1,)*length + tuple(tail)
        assert 0 <= length and len(filled) <= width
        filled += (0,)*(width-len(filled))
        starts = [("seed" if A else "copy", h, filled)
                  for h in range(-int(skip > C), length+int(not A))]
        check((0,)*width, starts, start)
        extra += 1
    if data["rules"]["bottom"][1] == ".":
        from itertools import product
        verified = False
        for front in range(width-3):
            try:
                for prefix in product((0, 1), repeat=front):
                    for rest in product((0, 1), repeat=width-4-front):
                        for previous in (0, 1):
                            for last in ((bg,) if style else (0, 1)):
                                before = prefix + (previous,last,mark,1) + rest
                                after = prefix + (previous,0 if style else last,0,1) + rest
                                check(before, [("class" if style else "finish", front+int(not style), after)],
                                      "bottom", front+3)
            except AssertionError:
                continue
            verified = True
            break
        assert verified, "stack-return interface"
        extra += 1
    return 2 + numeric_cases, extra


def raw_copies(table, ns, data):
    delay = data["counter"][-1]
    count = 0
    for source in range(11):
        for middle in range(6):
            for tail in range(3):
                for e in (0, 1):
                    suffix = [0, 1, 1, 0, 1]
                    word = [1]*source + [0] + [1]*middle + [0] + [1]*tail + suffix
                    machine = Tape(table, ns["seed" if e else "copy"], source-1 if e else 0, wordbits(word))
                    machine.until(lambda t: t.state == ns["take"] and t.pos == -1 and t.pos not in t.ones, 10000)
                    final = [1]*(source+e) + [0] + [1]*(middle+1) + [0] + [1]*(source+tail) + suffix
                    expected = wordbits(final, -source-e-1)
                    if delay:
                        expected.discard(0)
                    assert machine.ones == expected, (source, middle, tail, e)
                    count += 1
    return count


def products(table, ns, data):
    style, bg, temp, mark, ct, al, delay = data["counter"]
    rows = forward(32)
    zeros = positive = 0
    for p in range(10):
        for q in range(2 if p else 1, 19):
            x = q-1 if not p else 32 - rows[32-p][(1 << (q-2).bit_length()) + 1 - q]
            for D in (4, 7, 10):
                first = p+q+2
                ones = set(range(p)) | set(range(p+1,p+q+1)) | set(range(first,first+D))
                m = Tape(table, ns["A"], 0, ones)
                if x:
                    m.until(lambda t: t.state == 0)
                    assert m.pos == first + D + 2
                    expected = set(range(first-1-x, first-1))
                    if bg or not style:
                        expected.add(first-1)
                    if not bg:
                        expected.add(first)
                    last = D-1
                    h = (1 << last.bit_length())-last
                    for j in range(1, D):
                        in_marker = j < h if style else j == h
                        if (1-bg if in_marker else bg):
                            expected.add(first+j)
                    if mark:
                        expected.add(first+D)
                    assert m.ones == expected, (p, q, D, x, m.ones, expected)
                    positive += 1
                else:
                    m.until(lambda t: t.state == ns["row"] and t.pos == first + D)
                    assert m.ones == set(range(first+1,first+D))
                    zeros += 1
    return zeros, positive


def rounds(table, ns, data):
    a,b,u,v,A,B,C,col,d,k,gap,tail,w,width = data["geometry"]
    delay = data["counter"][-1]
    m = Tape(table)
    observed = []

    def root(t, W):
        p, q, D = W-17, W-col+1, W-16-C
        h = t.pos
        if t.state != ns["take"] or h in t.ones or len(t.ones) != p+q+D-delay:
            return False
        exp = set(range(h-p-1, h)) | set(range(h+1,h+q)) | set(range(h+q+1,h+q+1+D))
        if delay:
            exp.discard(h+1)
        return t.ones == exp

    for W in (32, 64):
        m.until(lambda t: root(t, W), 900000)
        observed.append(m.steps)
    assert observed == [1757, 17359], observed
    restart_samples = []
    for W in (32, 64, 96, 128):
        D = W-16-C
        m = Tape(table, ns["A"], 0, range(D-1))
        m.until(lambda t: root(t, 2*W), 2200000)
        restart_samples.append(m.steps)
    return observed, restart_samples


def main():
    table, ns, data = read()
    print("working states:", len(table), "copy-return and other local cases:", copy_interfaces(table, ns, data))
    print("complete raw-copy tapes:", raw_copies(table, ns, data))
    print("numerical zero and positive results:", products(table, ns, data))
    print("blank and isolated restart checkpoints:", rounds(table, ns, data))
    print("row 17 first periods:", [forward(W)[17].index(W, 1) for W in (32, 64, 128, 256)])
    for W in (64, 128, 256, 512):
        x = W//2
        D = W - 16 - data["geometry"][6]
        m = Tape(table, ns["A"], 0, set(range(x)) | set(range(x+1,x+D+1)))
        m.until(lambda t: t.state == 0)
        exact = 3 * W // 2 - 32
        assert len(m.ones) == exact, (W, len(m.ones), exact)
    print("terminal output formulas: checked at four injected widths")


if __name__ == "__main__":
    main()
