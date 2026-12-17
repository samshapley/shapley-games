"""Exact tests for the Aumann-Shapley note. Run with Python 3, no packages."""

from fractions import Fraction as F
from itertools import product

TL, TR, BL, BR = pairs = tuple(product((0, 1), repeat=2))
A, P, D = range(3)


def pay(i, x, y, p, c):
    return (x - p * y, 1 - x - c * y)[i]


def value(s, i, d, p, c, rule, nxt):
    # Discount the transient, then sum the geometric series for the cycle.
    seen, stream = {}, []
    while s not in seen:
        seen[s] = len(stream)
        x, y = rule[s]
        stream.append(pay(i, x, y, p, c))
        s = nxt(s, x, y)
    j = seen[s]
    return sum(d**k * u for k, u in enumerate(stream[:j])) + sum(
        d**k * stream[k] for k in range(j, len(stream))
    ) / (1 - d ** (len(stream) - j))


def gains(rule, nxt, a, b, p, c, menu):
    out = []
    for i, d in enumerate((a, b)):
        V = {s: value(s, i, d, p, c, rule, nxt) for s in rule}
        for s, (x, y) in rule.items():
            for z in menu if i else (0, 1):
                u, v = (x, z) if i else (z, y)
                gain = pay(i, u, v, p, c) + d * V[nxt(s, u, v)] - V[s]
                if z == (y if i else x):
                    assert gain == 0
                else:
                    out.append(gain)
    return out


def last(s, x, y):
    return x, y


def verify():
    old = {TL: TL, TR: BR, BL: BR, BR: TL}
    tally = [0, 0, 0, 0]
    sep = []
    for a, b in product((F(1, 3), F(1, 2), F(3, 4)), repeat=2):
        K = b / (1 - b)
        for p, c in product(
            (1 / a - F(1, 10), 1 / a, 1 / a + F(1, 2), 1 / a + 1, 1 / a + 2),
            (K / 2, K, 2 * K),
        ):
            tally[0] += 1
            survivors = []
            for tail in product(pairs, repeat=3):
                rule = dict(zip(pairs, (TL,) + tail))
                if max(gains(rule, last, a, b, p, c, (0, 1))) <= 0:
                    survivors.append(rule)
                tally[1] += 1
            assert bool(survivors) == (p >= 1 + 1 / a and c <= K) == (old in survivors)
            if not survivors and a * p >= 1 and c <= K:
                sep.append((a, b, p, c))
            for menu in (
                (0, 1),
                (0, F(1, 2), 1),
                (0, F(1, 3), F(2, 3)),
                (0, F(1, 2), F(3, 4), 1),
            ):
                ok = []
                for m in menu[1:]:
                    R = {A: TL, P: (0, m), D: BL}

                    def move(s, x, y, R=R):
                        if s == D or y != R[s][1]:
                            return D
                        return P if x else A

                    tests = gains(R, move, a, b, p, c, menu)
                    assert (max(tests) <= 0) == (1 / (a * p) <= m <= K / c)
                    tally[2] += 1
                    tally[3] += len(tests)
                    if max(tests) <= 0:
                        ok.append(m)
                assert bool(ok) == any(1 / (a * p) <= m <= K / c for m in menu)
    print(
        "Parameter tuples, last-pair rules tested, three-state profiles,",
        "three-state unilateral changes:",
        *tally,
    )
    print(
        "Tuples separating binary three-state and pure stationary last-pair rules:",
        len(sep),
    )
    # Exact separation at BOTH bounds and the example on p. 408.
    assert max(gains(old, last, F(1, 2), F(1, 2), 2, 1, (0, 1))) == F(1, 2)
    a = b = F(3, 4)
    K = b / (1 - b)
    m = F(14, 1000)
    assert a * 100 * m > 1 and 200 * m < K < 200
    # A behavioral last-pair witness for one boundary case. TL and TR
    # prescribe TL, BL prescribes BR, BR prescribes R against a fair row coin.
    # a=b=1/2, p=2, c=1/8. Check the two value vectors and all best replies.
    V = ({TL: 0, TR: 0, BL: -2, BR: -2}, {TL: 2, TR: 2, BL: F(11, 24), BR: F(7, 6)})
    for s, q, r in zip(pairs, (0, 0, 1, F(1, 2)), (0, 0, 1, 1)):
        for i in (0, 1):

            def aug(x, y, i=i):
                return pay(i, x, y, 2, F(1, 8)) + F(1, 2) * V[i][x, y]

            for z in (0, 1):
                val = (
                    (1 - q) * aug(0, z) + q * aug(1, z)
                    if i
                    else (1 - r) * aug(z, 0) + r * aug(z, 1)
                )
                assert val <= V[i][s]
                if (q, r)[i] != 1 - z:
                    assert val == V[i][s]
    print("Boundary, example and behavioral witness passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit(
            "Run this file without Python optimization so assertions are active."
        )
    verify()
