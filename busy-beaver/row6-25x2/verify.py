"""Replay the numeric table and compare it with forward finite Laver tables."""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_table():
    table = {}
    for number, line in enumerate((HERE / "transitions.txt").read_text().splitlines(), 1):
        s, *codes = line.split()
        assert int(s) == number and len(codes) == 2
        actions = []
        for code in codes:
            bit, move, dest = re.fullmatch(r"([01])([LR])(\d+)", code).groups()
            actions.append((int(bit), 1 if move == "R" else -1, int(dest)))
        table[number] = actions
    assert len(table) == 25 and all(t in table or not t for row in table.values() for _, _, t in row)
    return table


class Tape:
    def __init__(self, table, state=1, h=0, ones=()):
        self.table, self.s, self.h = table, state, h
        self.ones, self.n = set(ones), 0

    def step(self):
        b, d, self.s = self.table[self.s][int(self.h in self.ones)]
        if b:
            self.ones.add(self.h)
        else:
            self.ones.discard(self.h)
        self.h += d
        self.n += 1

    def until(self, test, cap):
        limit = self.n + cap
        while self.n < limit and self.s and not test(self):
            assert abs(self.h) <= 5000
            self.step()
        assert test(self), (self.s, self.h, self.n)


def forward(W):
    table = {W: [W, *range(1, W+1)]}
    for a in range(W-1, 0, -1):
        row = [W, a+1]
        while len(row) <= W:
            row.append(table[row[-1]][a+1])
        table[a] = row
    return table


def bits(*lengths, at=0):
    cells = set()
    for n in lengths:
        assert n >= 0
        cells.update(range(at, at+n))
        at += n+1
    return cells


def expected_value(table, p, q):
    if p == 0:
        return q-1
    W = len(table)
    C = 1 << (q-2).bit_length()
    return W-table[W-p][C+1-q]


def small_products(table):
    fwd = forward(32)
    totals = [0, 0, 0]
    for p in range(10):
        for q in range(2 if p else 1, 19):
            for D in (4, 7, 10):
                x = expected_value(fwd, p, q)
                if p:
                    m = Tape(table, 5, 0, bits(p-1, q, D))
                    start = p+q+1
                else:
                    m = Tape(table, 20, 0, bits(q, D))
                    start = q+1
                if x:
                    m.until(lambda t: not t.s, 700000)
                    t = D-1
                    pos = (1 << t.bit_length())-t
                    # x-1 active cells, two guards and one mark in the dummy.
                    expect = set(range(start-x, start+1)) | {start+pos}
                    assert m.h == start+D+2 and m.ones == expect, (p,q,D,x,m.ones,expect)
                    assert len(expect) == x+2
                else:
                    m.until(lambda t: t.s == 5 and t.h == start+D, 700000)
                    assert m.ones == set(range(start+2, start+D)), (p,q,D)
                totals[min(2,x)] += 1
    return totals


def copies(table):
    checked = 0
    for s in range(12):
        for L in range(6):
            for u in range(3):
                for seed in (0, 1):
                    m = Tape(table, 14 if seed else 11, s-1 if seed else 0, bits(s,L,u,2,1))
                    m.until(lambda t: t.s == 6 and t.h == -1 and -1 not in t.ones, 12000)
                    assert m.ones == bits(s+seed,L+1,s+u,2,1,at=-s-seed-1)
                    checked += 1
    return checked


def local(table, s, h, word, steps):
    for _ in range(steps):
        assert 0 <= h < len(word) and s, (s,h,word)
        b, d, s = table[s][int(word[h])]
        word = word[:h]+str(b)+word[h+1:]
        h += d
    return s, h, word


def handoffs(table):
    # Coordinates in each six-cell window run from 0 to 5.
    cases = [
        (6, "101101", 4, (14, 3, "111111")),
        (6, "101011", 3, (16, 2, "111111")),
        (6, "101110", 7, (17, 2, "111110")),
        (6, "101111", 7, (17, 2, "111111")),
        (1, "100000", 3, (14, 0, "101000")),
    ]
    for state, word, steps, goal in cases:
        assert local(table, state, 1, word, steps) == goal
    # For the split port the unseeded copy of the recut word takes two
    # ordinary instructions to reach the same whole configuration.
    assert local(table, 11, 2, "110111", 2) == (16, 2, "111111")
    cold = Tape(table)
    for _ in range(11):
        cold.step()
    assert (cold.s, cold.h, cold.ones) == (14, 1, set(range(-2, 3)))
    return len(cases)


def counter(table):
    checks = 0
    for p in (1, 2, 8):
        for q in range(2, 65):
            # p-1 active ones, a blank separator S, then q ones.
            start = p
            m = Tape(table, 5, 0, bits(p-1, q, 3))
            for t in range(1, q):
                m.until(lambda v: v.s == 17 and v.h == start+t+1, 12000)
                marker = (1 << t.bit_length())-t
                expect = set(range(0, start+1)) | {start+marker}
                expect.update(range(start+t+1, start+q))
                expect.update(range(start+q+1, start+q+4))
                assert m.ones == expect
                checks += 1
    return checks


def stack_rewrites(table):
    cases = [0, 0]
    for p in range(1, 13):
        for q in range(2, 22):
            for u in (1, 5):
                m = Tape(table, 5, 0, bits(p-1, q, u, 3))
                if ((q-1) & (q-2)) == 0:
                    m.until(lambda v: v.s == 20, 20000)
                    assert m.ones == bits(u, 3, at=p+q+1)
                    cases[0] += 1
                else:
                    m.until(lambda v: v.s == 6 and v.h == -1, 20000)
                    assert m.ones == bits(p+1, q-1, p, u, 3, at=-p-2)
                    cases[1] += 1
    return cases


def rounds(table):
    # At a third raw-copy return the left block has p+1 cells and the
    # middle block has q-2. Its first blank is the next counted digit.
    def at_root(t, N):
        p, q, D = N-6, N-3, N-5
        if t.s != 6 or t.h in t.ones or len(t.ones) != p+q+D-1:
            return False
        return t.ones == bits(p+1,q-2,D,at=t.h-p-1)

    m = Tape(table)
    cold = []
    for N in (12, 24):
        m.until(lambda t: at_root(t, N), 900000)
        cold.append(m.n)
    assert cold == [352, 2929], cold
    warm = []
    for N in (12, 24, 36, 48, 72):
        m = Tape(table, 5, 0, range(N-7))
        m.until(lambda t: at_root(t, 2*N), 1600000)
        warm.append(m.n)
    return cold, warm


def lifts():
    checks = 0
    assert forward(8)[6][4] == 8
    for K in (8, 16, 32, 64):
        f, low = forward(4*K), forward(2*K)
        # Verify the whole two-block lift, in addition to this slow endpoint.
        for i in range(1,K+1):
            assert f[K][i] == K+i and f[K][K+i] == 3*K+i
            for j in range(1,K+1):
                z = low[i][j]
                assert f[K+i][K+j] == (K+z if z <= K else 2*K+z)
                checks += 1
        x = expected_value(f, 3*K-6, 3*K-3)
        assert (x == 0) == (low[6][4] == 2*K)
    return checks


def successful_round(table):
    # A prepared w=3 exercises the whole arithmetic-to-halt path at a
    # small cost. Genuine blank runs visit w=0,6,18,... instead.
    w = 3
    x = expected_value(forward(32), 2*w+6, 2*w+9)
    m = Tape(table, 14, w-1, bits(w, 1))
    m.until(lambda v: not v.s, 100000)
    assert x == 10 and m.n == 36211 and len(m.ones) == x+2
    return m.n, len(m.ones)


def main():
    t = read_table()
    print("Six-cell handoffs and eleven blank-start instructions:", handoffs(t))
    print("Full raw copies:", copies(t))
    print("Counter marker positions:", counter(t))
    print("Stack base cases and expansions, with preserved tails:", stack_rewrites(t))
    print("Small product outputs 0, 1 and >1:", small_products(t))
    print("Whole-tape checkpoints, blank start and zero returns:", rounds(t))
    print("Prepared successful round, steps and final ones:", successful_round(t))
    print("Forward product lift comparisons:", lifts())


if __name__ == "__main__":
    main()
