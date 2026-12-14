#!/usr/bin/env python3
"""Random scripts of kitten API calls for the kitten differential test.

usage: gen.py <seed> <sequences> [<pick-checks>]

Each sequence starts with 'new' (a fresh solver and kitten).  The styles
follow how Kissat uses kitten: definition extraction (clauses with
exceptions, repeated core shrinking), SAT sweeping (assumptions, values,
flips, failed literals, core clauses) and random incremental use.  The
drivers skip calls whose status precondition does not hold.  At the end come
'pick' lines checking the random pick on given generator states.
"""

import random
import sys

INVALID = 4294967295
MULT = 6364136223846793005
INC = 1442695040888963407
MASK = (1 << 64) - 1
MULT_INV = pow(MULT, -1, 1 << 64)


class Seq:
    def __init__(self, rng):
        self.rng = rng
        self.out = []
        self.clauses = 0

    def emit(self, *words):
        self.out.append(" ".join(str(w) for w in words))

    def clause(self, lits, cid=None, except_lit=INVALID):
        if cid is None:
            cid = self.rng.randrange(1 << 20)
        self.emit("clause", cid, except_lit, len(lits), *lits)
        self.clauses += 1


def varmap(rng, n):
    """External variable indices for internal 0..n-1 (sparse sometimes)."""
    r = rng.random()
    if r < 0.6:
        return list(range(n))
    if r < 0.9:
        return rng.sample(range(4 * n + 8), n)
    return rng.sample(range(3000), n)


def lit(vm, v, sign):
    return 2 * vm[v] + sign


def rand_clause(rng, vm, n, k):
    k = min(k, n)
    vs = rng.sample(range(n), k)
    return [lit(vm, v, rng.randrange(2)) for v in vs]


def rand_formula(s, vm, n, m, kmin=1, kmax=4):
    rng = s.rng
    for _ in range(m):
        k = rng.randint(kmin, kmax)
        s.clause(rand_clause(rng, vm, n, k))


def maybe_phases(s):
    rng = s.rng
    r = rng.random()
    if r < 0.3:
        s.emit("randomize")
    elif r < 0.4:
        s.emit("flipphases")


def limit(s):
    rng = s.rng
    r = rng.random()
    if r < 0.15:
        s.emit("limit", rng.randrange(0, 40))
    elif r < 0.3:
        s.emit("limit", rng.randrange(40, 400))
    elif r < 0.5:
        s.emit("limit", 1000000)
    elif r < 0.55:
        s.emit("limit", (1 << 64) - 1 - rng.randrange(3))
    elif r < 0.65:
        s.emit("nolimit")


def queries(s, vm, n):
    rng = s.rng
    s.emit("status")
    for _ in range(rng.randrange(4)):
        s.emit("fixed", lit(vm, rng.randrange(n), rng.randrange(2)))
    if rng.random() < 0.1:
        s.emit("fixed", 2 * (max(vm) + 1 + rng.randrange(5)))
    for _ in range(rng.randrange(3)):
        s.emit("value", lit(vm, rng.randrange(n), rng.randrange(2)))
    if rng.random() < 0.5:
        s.emit("model", max(vm) + 2)
    for _ in range(rng.randrange(4)):
        s.emit("failed", lit(vm, rng.randrange(n), rng.randrange(2)))


def flips(s, vm, n):
    rng = s.rng
    for _ in range(rng.randrange(6)):
        s.emit("flip", lit(vm, rng.randrange(n), rng.randrange(2)))
    if rng.random() < 0.5:
        s.emit("model", max(vm) + 2)


def definition_style(s):
    """As 'kissat_find_definition': exceptions, core, shrinking rounds."""
    rng = s.rng
    for _ in range(rng.randint(1, 3)):
        s.emit("clear")
        s.clauses = 0
        s.emit("track")
        n = rng.randint(3, 14)
        vm = varmap(rng, n)
        pivot = rng.randrange(n)
        others = [v for v in range(n) if v != pivot]
        clauses = []
        # A planted definition pivot = AND/OR of some others (often).
        if rng.random() < 0.7 and len(others) >= 2:
            ins = rng.sample(others, rng.randint(1, min(4, len(others))))
            signs = [rng.randrange(2) for _ in ins]
            pos = 2 * pivot
            neg = pos + 1
            # pivot -> each input literal; inputs -> pivot
            for v, sg in zip(ins, signs):
                clauses.append((1, [neg, 2 * v + sg]))
            clauses.append((0, [pos] + [2 * v + (1 - sg) for v, sg in zip(ins, signs)]))
        # Random clauses with the pivot (the environment).
        for _ in range(rng.randrange(0, 2 * n)):
            k = rng.randint(1, min(4, n - 1))
            vs = rng.sample(others, k)
            sign = rng.randrange(2)
            c = [2 * pivot + sign] + [2 * v + rng.randrange(2) for v in vs]
            rng.shuffle(c)
            clauses.append((sign, c))
        rng.shuffle(clauses)
        if rng.random() < 0.05:
            clauses.insert(0, (0, [2 * pivot]))
        for side, c in clauses:
            ext = [2 * vm[l // 2] + (l & 1) for l in c]
            exc = 2 * vm[pivot] + side if rng.random() < 0.9 else INVALID
            cid = side if rng.random() < 0.7 else rng.randrange(1 << 20)
            s.clause(ext, cid, exc)
        if rng.random() < 0.2:
            maybe_phases(s)
        s.emit("limit", rng.choice([1000000, 1000000, 200, 50]))
        s.emit("solve")
        s.emit("core")
        s.emit("coreids")
        if rng.random() < 0.3:
            s.emit("coreclauses")
        for _ in range(rng.randint(1, 4)):
            s.emit("shrink")
            s.emit("shuffle")
            s.emit("limit", rng.choice([10000000, 10000000, 500]))
            s.emit("solve")
            s.emit("core")
            s.emit("coreids")
        if rng.random() < 0.3:
            queries(s, vm, n)


def sweep_style(s):
    """As SAT sweeping: environments, assumptions, values, flips, cores."""
    rng = s.rng
    s.emit("track")
    for _ in range(rng.randint(1, 4)):
        s.emit("clear")
        s.clauses = 0
        s.emit("track")
        n = rng.randint(2, 16)
        vm = varmap(rng, n)
        rand_formula(s, vm, n, rng.randint(1, 4 * n), 1, 4)
        for _ in range(rng.randint(1, 4)):
            maybe_phases(s)
            if rng.random() < 0.3:
                s.emit("randomize")
            for _ in range(rng.randint(0, 2)):
                s.emit("assume", lit(vm, rng.randrange(n), rng.randrange(2)))
            limit(s)
            s.emit("solve")
            queries(s, vm, n)
            flips(s, vm, n)
            s.emit("core")
            if rng.random() < 0.5:
                s.emit("coreclauses")
            if rng.random() < 0.5:
                s.emit("coreids")
            if rng.random() < 0.3:
                rand_formula(s, vm, n, rng.randint(1, 3), 1, 3)
            if rng.random() < 0.2:
                s.emit("solve")
                queries(s, vm, n)


def random_style(s):
    """Random incremental use of the whole API."""
    rng = s.rng
    n = rng.randint(1, 20)
    vm = varmap(rng, n)
    tracked = False
    if rng.random() < 0.6:
        s.emit("track")
        tracked = True
    if rng.random() < 0.05:
        s.clause([])
    for _ in range(rng.randint(5, 60)):
        r = rng.random()
        if r < 0.35:
            k = rng.choice([1, 1, 2, 2, 2, 3, 3, 3, 4, 5, 6])
            c = rand_clause(rng, vm, n, k)
            if rng.random() < 0.15 and c:
                s.clause(c, None, rng.choice(c))
            else:
                s.clause(c)
        elif r < 0.45:
            s.emit("assume", lit(vm, rng.randrange(n), rng.randrange(2)))
        elif r < 0.6:
            limit(s)
            s.emit("solve")
        elif r < 0.65:
            maybe_phases(s)
        elif r < 0.68:
            s.emit("shuffle")
        elif r < 0.72:
            s.emit("core")
        elif r < 0.75:
            s.emit("coreids")
            s.emit("coreclauses")
        elif r < 0.77:
            s.emit("shrink")
        elif r < 0.85:
            queries(s, vm, n)
        elif r < 0.9:
            flips(s, vm, n)
        elif r < 0.92:
            s.emit("terminate", 1)
            s.emit("solve")
            s.emit("terminate", 0)
        elif r < 0.94:
            s.emit("ticks")
        elif r < 0.96:
            s.emit("clear")
            s.clauses = 0
            if rng.random() < 0.6:
                s.emit("track")
            if rng.random() < 0.3:
                n = rng.randint(1, 20)
                vm = varmap(rng, n)
        else:
            s.emit("solve")


def hard_style(s):
    """Random 3-SAT near the threshold with assumptions and cores."""
    rng = s.rng
    if rng.random() < 0.7:
        s.emit("track")
    n = rng.randint(15, 60)
    vm = varmap(rng, n)
    rand_formula(s, vm, n, int(n * rng.uniform(3.0, 5.0)), 3, 3)
    for _ in range(rng.randint(1, 5)):
        maybe_phases(s)
        for _ in range(rng.choice([0, 0, 1, 2, 3, 6])):
            s.emit("assume", lit(vm, rng.randrange(n), rng.randrange(2)))
        limit(s)
        s.emit("solve")
        queries(s, vm, n)
        flips(s, vm, n)
        s.emit("core")
        s.emit("coreids")
        if rng.random() < 0.3:
            s.emit("coreclauses")
        if rng.random() < 0.3:
            s.emit("shrink")
            s.emit("shuffle")
        if rng.random() < 0.4:
            rand_formula(s, vm, n, rng.randint(1, 10), 2, 3)


def sequence(rng):
    s = Seq(rng)
    s.emit("new")
    r = rng.random()
    if r < 0.3:
        definition_style(s)
    elif r < 0.6:
        sweep_style(s)
    elif r < 0.85:
        random_style(s)
    else:
        hard_style(s)
    return s.out


def state_for(tmp, low):
    """A generator state whose next 32-bit random number is 'tmp'."""
    nxt = (tmp << 32) | low
    return ((nxt - INC) * MULT_INV) & MASK


def picks(rng, count):
    out = []
    special_tmp = [0, 1, 2, (1 << 31) - 1, 1 << 31, (1 << 32) - 2, (1 << 32) - 1]
    special_delta = [1, 2, 3, 7, 1 << 21, (1 << 21) + 1, (1 << 31) - 1, 1 << 31,
                     (1 << 32) - 2, (1 << 32) - 1]
    for _ in range(count):
        r = rng.random()
        if r < 0.3:
            g = rng.randrange(1 << 64)
        else:
            tmp = rng.choice(special_tmp) if rng.random() < 0.5 else rng.randrange(1 << 32)
            g = state_for(tmp, rng.randrange(1 << 32))
        if rng.random() < 0.5:
            delta = rng.choice(special_delta)
        else:
            delta = rng.randrange(1, 1 << rng.randint(1, 32))
        l = rng.randrange((1 << 32) - delta) if rng.random() < 0.5 else 0
        if rng.random() < 0.02:
            delta = 0
        out.append(f"pick {g} {l} {l + delta}")
    return out


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2])
    npicks = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    rng = random.Random(seed)
    lines = []
    for _ in range(count):
        lines.extend(sequence(rng))
    lines.append("new")
    lines.extend(picks(rng, npicks))
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
