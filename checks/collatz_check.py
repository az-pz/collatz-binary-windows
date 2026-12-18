"""Exact finite checks for the one-bit Collatz bound. Python 3.9+, no packages.

Run: python collatz_check.py
Uses one process and arbitrary-precision integers. The middle-range sieve
visits many millions of residues. It can take several minutes.
"""

from fractions import Fraction
from math import comb
from random import Random


LOW_BITS = 20
HIGH_BITS = 33
LOW = 1 << LOW_BITS
HIGH = 1 << HIGH_BITS
LIMIT = 512
JUMP_BITS = 14


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def high_bound():
    """Check the rational bounds in the shell estimate, including its tail."""
    q = Fraction(966, 1000)
    require(4 * q**2 - 2 > 0 and (4 * q**2 - 2)**2 > 3, "q comparison")
    require(3 * Fraction(193, 192) * Fraction(199, 192)**2 < 4,
            "binomial majorant")
    total = Fraction(0)
    for d in range(HIGH_BITS - 6, 256):
        for s in range(d + 1):
            u = Fraction(1 << d, 3**(s + 1))
            if u < Fraction(193, 192):
                total += Fraction(comb(d, s), 1 << d) * (Fraction(199, 192) - u)
    tail = 2 * q**256 / (1 - q)
    require(total < Fraction(262, 100), "finite shell sum")
    require(tail < Fraction(1, 100), "infinite shell tail")
    # ln(2) > 1/2. The integral of the endpoint loss contributes
    # (HIGH_BITS - 4) / HIGH before multiplication by 3/2.
    correction = (total + tail) / 4
    correction += (Fraction(3, 2) * (HIGH_BITS - 4) + 1) / (2 * HIGH)
    require(correction < Fraction(66, 100), "high range correction")
    print("High: finite sum < 2.62, tail < 0.01, correction < 0.66 bits.", flush=True)


def low_bound():
    """Compute the total odd steps and halvings up to 1 by induction."""
    odd = [0] * (LOW // 2)
    halves = [0] * (LOW // 2)
    for n in range(3, LOW, 2):
        x, r, k = n, 0, 0
        while x >= n:
            z = 3 * x + 1
            a = (z & -z).bit_length() - 1
            x, r, k = z >> a, r + 1, k + a
            require(k <= LIMIT, f"low range: drop not found for {n}")
        r += odd[x >> 1]
        k += halves[x >> 1]
        odd[n >> 1], halves[n >> 1] = r, k
        require(1 << (3 * k) < 2 * (n * 3**r)**3, f"low correction for {n}")
    print("Low: every start below 2^20 reaches 1 with correction < 1/3 bit.", flush=True)


def jump_table():
    """T^b(x) = y + slope * (x >> b) for the row indexed by x modulo 2^b."""
    rows = []
    for x in range(1 << JUMP_BITS):
        y, slope = x, 1
        for _ in range(JUMP_BITS):
            if y & 1:
                y, slope = (3 * y + 1) >> 1, 3 * slope
            else:
                y >>= 1
        rows.append((y, slope))
    return rows


def middle_bound():
    rows = jump_table()
    mask = len(rows) - 1

    def cover(d, r, y, slope):
        # All n = r + 2^d t here have T^d(n) = y + slope*t.
        if 8 * y < 7 * r:
            return 1 << (HIGH_BITS - d)
        if d == HIGH_BITS:
            steps = d
            while 8 * y >= 7 * r and steps + JUMP_BITS <= LIMIT:
                a, b = rows[y & mask]
                y = a + b * (y >> JUMP_BITS)
                steps += JUMP_BITS
            if 8 * y >= 7 * r:
                raise ArithmeticError(f"middle range: drop not found for {r}")
            return 1
        # The two children have opposite parities because slope is odd.
        high = r + (1 << d)
        z = y + slope
        if y & 1:
            return (cover(d + 1, r, (3 * y + 1) >> 1, 3 * slope)
                    + cover(d + 1, high, z >> 1, slope))
        return (cover(d + 1, r, y >> 1, slope)
                + cover(d + 1, high, (3 * z + 1) >> 1, 3 * slope))

    # T^2(3 + 4t) = 8 + 9t. Even starts and 1 modulo 4 are elementary.
    count = cover(2, 3, 8, 9)
    require(count == HIGH // 4, "incomplete sieve")
    # ln(2) > 2/3, e.g. by the midpoint rule on [1, 2].
    cost = Fraction(LIMIT * 64, 21 * LOW) / Fraction(2, 3)
    require(cost < Fraction(3, 1000), "middle range correction")
    print(f"Middle: covered {count} starts congruent to 3 mod 4; cost < 0.003 bit.")


def suffix_test():
    """Reproduce the width comparison at the first smaller odd value."""
    widths = (3, 4, 5, 6, 8)
    hits = [0] * len(widths)
    for n in range((LOW >> 1) + 1, LOW, 2):
        x, r = n, 0
        score = [0] * len(widths)
        while x >= n:
            z = 3 * x + 1
            k = (z & -z).bit_length() - 1
            x, r = z >> k, r + 1
            for i, w in enumerate(widths):
                score[i] += min(w, k)
        rhs = (n + 2 * r - 1) * 3**(6 * r)
        for i, s in enumerate(score):
            hits[i] += ((n - 1) << (6 * s)) >= rhs
    print("At the first drop, out of 262144 odd 20-bit starts:", dict(zip(widths, hits)),
          flush=True)


def pattern_experiment():
    """Illustration only. Measure the four-bit score in three shortcut windows."""
    rng = Random(314159)
    size = 2048
    for kind, param in (("ones", 20), ("ones", 1024), ("ones", 2028),
                        ("flip probability", 0.01), ("flip probability", 0.99),
                        ("ones", size)):
        starts = 1 if param == size else 128
        odds, score = [0] * 3, [0] * 3
        for _ in range(starts):
            x = 1 | (1 << (size - 1))
            if kind == "ones":
                for i in rng.sample(range(1, size - 1), param - 2):
                    x |= 1 << i
            else:
                bit = 1
                for i in range(1, size - 1):
                    bit ^= int(rng.random() < param)
                    x |= bit << i
            for window in range(3):
                for _ in range(size):
                    if x == 1:
                        raise ArithmeticError("sample reached 1 before the last window ended")
                    if x & 1:
                        odds[window] += 1
                        score[window] += 2 - (x % 4 == 3) + (x % 8 == 5) + (x % 16 == 5)
                        x = (3 * x + 1) >> 1
                    else:
                        x >>= 1
        print(kind, param, "score / odd inputs:", list(zip(score, odds)),
              "means:", [round(a / b, 5) for a, b in zip(score, odds)], flush=True)


if __name__ == "__main__":
    high_bound()
    low_bound()
    middle_bound()
    require(Fraction(66, 100) + Fraction(3, 1000) + Fraction(1, 3) < 1,
            "total correction")
    print("All finite checks for the one-bit bound passed. This is not a Collatz proof.")
    suffix_test()
    pattern_experiment()
