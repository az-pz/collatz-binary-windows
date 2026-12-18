"""Finite checks for 'Repetition and reverse paths in Collatz trajectories'.

Run with Python 3.9 or later. No packages or network access are needed.
The main conclusions use the 20-bit check in this file. The optional stronger
cycle constants use the separate 33-bit sieve in collatz_check.py.
"""

from fractions import Fraction as F
from math import comb


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def odd_step(x):
    t = 3 * x + 1
    return t // (t & -t)


def ln_interval(x):
    z = F(x - 1, x + 1)
    term = z
    value = F()
    for j in range(155):
        value += 2 * term / (2 * j + 1)
        term *= z * z
    return value, value + 2 * term / (311 * (1 - z * z))


def cycle_checks():
    # Other positive starts below this cutoff are even or 1 mod 4.
    for n in range(3, 1 << 20, 4):
        x = n
        for _ in range(512):
            x = odd_step(x)
            if x < n:
                break
        else:
            raise ArithmeticError(f"No drop found for {n}")

    a, b = ln_interval(2)
    c, d = ln_interval(3)
    lo, hi = c / b, d / a
    alpha = F(1585, 1000)
    require(F(11, 16) < a < b < F(7, 10), "log 2")
    require(F(158, 100) < lo < hi < alpha, "log ratio")
    for p, q, u, v, bits in [(1054, 665, 485, 306, 20),
                             (176251, 111202, 125743, 79335, 33)]:
        require(F(p, q) < lo and hi + F(1, 2 << bits) < F(u, v), "neighbors")
        require(u * q - p * v == 1, "adjacent fractions")

    for u, v, bits in [(24727, 15601, 30), (17087915, 10781274, 50),
                       (2777155680644301964114340, 1752190149218482586763461, 164)]:
        require(F(1, 1 << bits) < F(u, v) - hi, "lower gap")
        require(F(u, v) - lo < F(1, v * v), "upper gap")
    require(1752190149218482586763461 > 2**80, "rational cutoff")
    require(6 * (64 * 57)**5 * 100000 < 2**80, "large-period bound")

    for width, height in [(F(2, 5), F(1, 32)), (F(37, 100), F(1, 1000))]:
        require(1 - (1 - width) * alpha > height, "repeated cycle block")
    require(182 * (1 - F(17, 10) * (alpha - 1)) > 1, "finite length")

    def cap(distance, height):
        return ((height + 1 + alpha * distance / 2)
                * (alpha**(distance + 1) - 1) / (alpha - 1))

    require(cap(6, 29) < 971 * lo and cap(6, 163) < 15601, "distance 8")
    require(cap(16, 49) < 190537 * lo and cap(16, 163) < 10**6, "distance 18")
    require(cap(16, F(2**80, 100000)) < 2**80, "large-period distance")
    print("Cycle and repetition inequalities passed.")


def signed_ancestors(max_excess):
    groups = [[] for _ in range(max_excess + 1)]

    def walk(h, e):
        groups[e].append(h)
        # Cost zero requires k=1, which decreases h except at the root.
        for k in range(1, max_excess - e + 2):
            v = (h << k) + 1
            if v % 3 == 0 and v != 3:
                walk(v // 3, e + k - 1)

    walk(1, 0)
    return groups


def union_through(stop, groups, floors, powers):
    classes = [set() for _ in range(stop + 1)]
    inv = [[pow(2, -k, powers[d]) for k in range(floors[stop] + 1)]
           for d in range(stop + 1)]

    def visit(d, p, b, excess, ancestors):
        # Leave room for at least one halving on each remaining step.
        # floors[j] - j is nondecreasing, so this also covers earlier hits.
        last = floors[stop] - excess - p - (stop - d)
        for k in range(1, last + 1):
            total = p + k
            offset = (b << k) + powers[d - 1]
            if total + excess <= floors[d]:
                for h in ancestors:
                    n = (h * inv[d][excess] + offset * inv[d][total + excess] - 1)
                    classes[d].add(n % powers[d])
            elif d < stop:
                visit(d + 1, total, offset, excess, ancestors)

    require(floors[stop] - stop < len(groups), "missing excess levels")
    for excess, ancestors in enumerate(groups):
        if ancestors:
            visit(1, 0, 0, excess, ancestors)
    mass = F()
    for d in range(1, stop + 1):
        classes[d] = {n for n in classes[d]
                      if not any(n % powers[j] in classes[j] for j in range(1, d))}
        mass += F(len(classes[d]), powers[d])
    print("New residue counts by depth:", [len(c) for c in classes[1:]])
    return mass


def choose(n, k):
    return comb(n, k) if n >= k else 0


def uncovered_tail(stop, groups, floors, powers):
    # Restrict the first inverse step to classes not covered by n = 2 mod 3.
    limit = len(floors) - 1
    max_first = floors[limit] - limit + 1
    first = [0] * (max_first + 1)
    for e, ancestors in enumerate(groups):
        for h in ancestors:
            for k in range(1, max_first - e + 1):
                if e + k > 1 and (h + pow(2, -k, 3)) % 3 != 0:
                    first[e + k] += 1
    count = [0, 0]
    tail = F()
    for d in range(2, limit + 1):
        t = floors[d]
        all_hits = sum(v * choose(t - cost, d - 1)
                       for cost, v in enumerate(first) if v)
        earlier = sum(count[j] * choose(t - floors[j], d - j)
                      for j in range(2, d) if count[j])
        require(all_hits >= earlier, "first-crossing recurrence")
        count.append(all_hits - earlier)
        if d > stop:
            tail += F(count[d], powers[d])
    return tail


def reverse_checks():
    stop, max_excess, limit = 18, 16, 420
    powers = [3**d for d in range(limit + 1)]
    floors = [v.bit_length() - 1 for v in powers]
    groups = signed_ancestors(max_excess)
    mass = union_through(stop, groups, floors, powers)
    tail = uncovered_tail(stop, groups, floors, powers)
    require(3**8 < F(29, 5)**5, "geometric majorant")
    require(F(17321, 10000)**2 > 3 and 2 * F(37321, 40000)**10 < 1,
            "binary rate")
    tail += F(1, 2**(max_excess + 1)) + 60 * F(29, 30)**(limit + 1)
    require(F(48027, 100000) < mass < F(48028, 100000), "short union")
    require(mass + tail < F(48941, 100000), "limiting fraction")
    # Decimals only for display. Both comparisons above are rational.
    print("Reverse-merge limit between %.9f and %.9f (rounded)." %
          (float(mass), float(mass + tail)))


def isolated_twos():
    # Arithmetic in the uniform bound for words starting with eight ones.
    require((F(1, 3) + F(4, 9)) / (1 - F(8, 9)) == 7, "alternating maximum")
    require(1 + 6 * F(2, 3)**8 < F(5, 4), "initial run")
    loss = F(1, 32)
    for e in range(1, 5):
        for c in range(1, 2 << e, 2):
            if 4 * c < 5 * (1 << e):
                loss += F((0, 1, 4)[c % 3], 5 * 4**e)
    require(F(1, 3) - loss == F(5, 24), "no-join fraction")
    # Check both directions of the regrouping on the eight residue classes.
    for u in range(1, 9):
        n = 4 * u - 1
        y = odd_step(n)
        if u % 2 == 0:
            require(y == 4 * (3 * u // 2) - 1, "single one")
        elif u % 8 == 7:
            require(y % 8 == 1 and odd_step(y) == 4 * ((9 * u + 1) // 8) - 1,
                    "pair one-two")
        else:
            require(y % 8 != 1 or odd_step(y) % 4 != 3, "forbidden branch")
    u = 218
    path = [u]
    while u % 2 == 0 or u % 8 == 7:
        u = 3 * u // 2 if u % 2 == 0 else (9 * u + 1) // 8
        path.append(u)
    print("Expanding branch example:", path)


def finite_examples():
    # This illustration is not part of the proof. Process smaller starts first.
    base = 1 << 17
    seen = set()
    least = {}
    for n in range(1, 2 * base, 2):
        y = n
        for _ in range(1024):
            if y in seen:
                break
            seen.add(y)
            least[y] = n
            y = odd_step(y)
        else:
            raise ArithmeticError(f"Example trajectory exceeded cap: {n}")
    for a in (1, 2, 3, 4, 5, 6, 7):
        count = first = turn = 0
        for n in range(base + (1 << (a + 1)) - 1, 2 * base, 1 << (a + 2)):
            y = 3**a * ((n + 1) >> a) - 1
            count += 1
            first += least[y] < n
            turn += least[odd_step(y)] < n
            if y % 8 == 5:
                q = (n - 1) // 2
                for _ in range(a + 1):
                    q = odd_step(q)
                require(q == odd_step(y), "first-turn identity")
        print("Initial rises, starts, smaller start by peak, by turn:", a, count, first, turn)


if __name__ == "__main__":
    cycle_checks()
    reverse_checks()
    isolated_twos()
    finite_examples()
