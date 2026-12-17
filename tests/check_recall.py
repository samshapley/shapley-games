"""Exact Bellman checks for the one-period recall supplement.

The solver reconstructs values independently from the Markov transition
matrix. All parameters, probabilities and checks use rational arithmetic.
"""

from fractions import Fraction as F
from itertools import product

TL, TR, BL, BR = cells = tuple(product((0, 1), repeat=2))


def solve(matrix, rewards):
    """Solve a square linear system by elimination."""
    n = len(rewards)
    a = [list(row) + [rhs] for row, rhs in zip(matrix, rewards)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[k], a[j] = a[j], a[k]
        pivot = a[j][j]
        a[j] = [x / pivot for x in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def distribution(q, r):
    return [(q if x else 1 - q) * (r if y else 1 - r) for x, y in cells]


def check(a, b, p, c, q, r):
    """Play TL after TL or TR, BR after BL and (q,r) after BR."""
    rules = [(F(0), F(0)), (F(0), F(0)), (F(1), F(1)), (q, r)]
    transitions = [distribution(*rule) for rule in rules]
    assert all(sum(row) == 1 and min(row) >= 0 for row in transitions)
    values, gains = [], []
    for player, discount in enumerate((a, b)):
        payoff = [(x - p * y, 1 - x - c * y)[player] for x, y in cells]
        matrix = [
            [F(i == j) - discount * prob for j, prob in enumerate(row)]
            for i, row in enumerate(transitions)
        ]
        rewards = [sum(z * v for z, v in zip(row, payoff)) for row in transitions]
        value = solve(matrix, rewards)
        values.append(value)
        for i, rule in enumerate(rules):
            options = []
            for choice in (0, 1):
                changed = list(rule)
                changed[player] = F(choice)
                law = distribution(*changed)
                deviation = sum(
                    z * (u + discount * v) for z, u, v in zip(law, payoff, value)
                )
                options.append(deviation - value[i])
            gains.append(max(options))
    return values, max(gains)


def strength(a, r):
    return (1 + a * (1 - r)) / (1 - (1 - a) * r * (1 - r))


def cost(b, q):
    return b * q * (1 - q) / (1 - b * (1 + b) * q + b * b * q * q)


def below_limit(b, c):
    gap = b - c * (1 - b) * (2 + b)
    return gap >= 0 and gap * gap >= 4 * (1 - b) * c * c


def verify():
    # Exact optimum, with unequal discount factors and both players mixing.
    a, b, p, c = F(1, 2), F(3, 4), F(20, 7), F(4, 9)
    q, r = F(2, 3), F(1, 2)
    assert strength(a, r) == a * p and cost(b, q) == c
    values, gain = check(a, b, p, c, q, r)
    assert values == [[0, 0, F(-18, 7), F(-10, 7)], [4, 4, F(8, 9), F(16, 9)]]
    assert gain == 0 and below_limit(b, c)
    assert not below_limit(b, c + F(1, 10**9))
    assert check(a, b, p, c + F(1, 10**9), q, r)[1] > 0
    assert check(a, b, p, c, F(0), F(0))[1] > 0

    # Sweep both discounts and recover rational game parameters from mixtures.
    grid = [F(i, 12) for i in range(1, 12)]
    discounts = [F(1, 9), F(1, 3), F(1, 2), F(3, 4), F(8, 9)]
    mixed, strict, pure = 0, 0, 0
    for a, b in product(discounts, repeat=2):
        for q, r in product(grid, grid + [F(1)]):
            p, c = strength(a, r) / a, cost(b, q)
            assert 1 <= a * p and below_limit(b, c) and c < b / (1 - b)
            values, gain = check(a, b, p, c, q, r)
            assert gain == 0
            assert values[0][3] == -p * r
            assert values[1][2] == c * (1 - q) / (q * (1 - b))
            mixed += 1
            strict += a * p < 1 + a
        for dp, dc in product((-1, 0, 1), repeat=2):
            p = (1 + a) / a + F(dp, 100)
            c = b / (1 - b) + F(dc, 100)
            assert (check(a, b, p, c, F(0), F(0))[1] == 0) == (dp >= 0 >= dc)
            pure += 1
    print(
        "Last-pair test profiles with mixing, below pure threshold, pure:",
        mixed,
        strict,
        pure,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit(
            "Run this file without Python optimization so assertions are active."
        )
    verify()
