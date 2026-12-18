"""Independent finite checks for the three results. Python standard library only."""

from fractions import Fraction as F


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def log_bounds(x, n):
    """Section 2.4: truncate 2 atanh((x-1)/(x+1)) and enclose its tail."""
    z = F(x - 1, x + 1)
    center = 2 * sum(z ** (2*i + 1) / (2*i + 1) for i in range(n))
    error = 2 * z ** (2*n + 1) / (1 - z*z)
    return center - error, center + error


def certificates():
    low2, high2 = log_bounds(2, 34)
    low3, high3 = log_bounds(3, 54)
    lower, upper = low3 / high2, high3 / low2
    a = F(317, 200)
    u, v = 8_573_543_875_303, 5_409_303_924_479
    check(low2 > F(2, 3) and low3 > 1, "log lower bounds")
    check(F(79, 50) < lower < upper < a, "logarithm ratio")
    check(F(1, 2**86) < F(u, v) - upper, "lower separation")
    check(F(u, v) - lower < F(1, v*v), "upper separation")
    check(v < 2**43, "logarithmic cutoff")
    threshold = 217_000_000_000
    check(lower * 137_500_000_000 > threshold, "period implication")
    print("PASS: rational log bounds, U/V separation and period arithmetic.")
    for label, d, order, ceiling, offset in (
        ("all shifts", 44, 1, 1_715_000_000, 36),
        ("half-turn", 84, 2, 683_000_000, 68),
    ):
        geometric = sum(a**i for i in range(d // order + 1))
        check(geometric < ceiling, label + ": geometric sum")
        check(1 + a*d/2 < offset, label + ": height coefficient")
        slope_factor = order * ceiling
        moderate = slope_factor * (85 + offset)
        check(moderate < threshold, label + ": moderate period")
        # For t = P/V >= 1, compare the affine functions at 1 and their slopes.
        check(slope_factor * (9 + F(143, 10)*45 + offset) < v, label + ": t=1")
        check(slope_factor * F(143, 5) < v, label + ": slope")
        print(f"PASS: {label}, D <= {d}: moderate cap {moderate:,}; large-period comparison.")
    print("Conditional on the paper's external inputs; no large-scale verification is repeated.")
    rate = F(4, 5) - a * F(251, 500)
    check(rate > 0 and 400 * rate > a, "descent exponent for m >= 400")
    print("PASS: four-fifths exponent from 500 S_m <= 251 m for m >= 400.")


def step(x):
    return (3*x + 1) // 2 if x % 2 else x // 2


def run(x, n):
    for _ in range(n):
        x = step(x)
    return x


def samples():
    # An exhaustive small instance of (1) and (2), not an asymptotic test.
    t = 12
    for i in range(t + 1):
        pairs = {(x % 2**i, run(x, i) % 2**(t-i)) for x in range(2**t)}
        check(len(pairs) == 2**t, f"record bijection at i={i}")
    for x in range(2**t):
        y, odd = x, 0
        for _ in range(t):
            odd += y % 2
            y = step(y)
        check(run(x + 7 * 2**t, t) == y + 7 * 3**odd, f"affine lift at {x}")
    print("PASS: all 4096 residues, all 13 record splits and affine lift with u=7.")
    for x in (6028, 6029):
        check(run(x, 4) == 3392 and run(x, 15) == 5, f"converging paths from {x}")
    print("PASS: 6028 and 6029 meet at 3392 after 4 steps and reach 5 after 15.")
    for m in range(1, 65):
        x = 2**(m+1) - 1
        check(run(x, m) == 2 * 3**m - 1 > x, f"all-ones exception at m={m}")
    print("PASS: all-ones exceptions at input exhaustion for 1 <= m <= 64.")


if __name__ == "__main__":
    certificates()
    samples()
