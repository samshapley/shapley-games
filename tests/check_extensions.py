"""Independent exact checks for equality cases and examples in the Lean proofs."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial


def splits(weights):
    # Slot zero is the distinguished zero. Ignore only genuinely null atoms.
    active = [i for i in range(1, len(weights)) if weights[i]]
    candidates = []
    for bits in product((0, 1), repeat=len(active)):
        a = [i for i, bit in zip(active, bits) if bit]
        b = [i for i, bit in zip(active, bits) if not bit]
        left, right = (sum(weights[i] for i in s) for s in (a, b))
        candidates.append((abs(left - right), left, right, a, b))
    best = min(c[0] for c in candidates)
    return [(l, r, a, b) for d, l, r, a, b in candidates if d == best]


def flat(values, inside, outside):
    return len({values[i] for i in inside}) <= 1 and not any(values[i] for i in outside)


def sharp_pairs(weights):
    # Variance times total weight squared, computed with no divisions.
    total = sum(weights)

    def variance(x):
        return total * sum(p * v * v for p, v in zip(weights, x)) - sum(
            p * v for p, v in zip(weights, x)
        ) ** 2

    best = splits(weights)
    left, right, _, _ = best[0]
    numerator = left * right
    denominator = (total - left) * (total - right)
    assert denominator > 0
    samples = [(0, *xs) for xs in product(range(3), repeat=len(weights) - 1)]
    hits = tested = 0
    for f, g in product(samples, repeat=2):
        x, y = variance(f), variance(g)
        loss = x + y - variance([a + b for a, b in zip(f, g)])
        # Keep the sign when removing the square root.
        delta = (x + y) ** 2 * numerator - loss**2 * denominator
        assert loss < 0 or delta >= 0
        equal = loss >= 0 and delta == 0
        classified = (numerator == 0 or x == y) and any(
            flat(f, a, b) and flat(g, b, a) for _, _, a, b in best
        )
        assert equal == classified, (weights, f, g, loss)
        tested += 1
        hits += int(equal and x + y > 0)
    return tested, hits


def equality():
    laws = ((1, 3), (3, 0, 5, 0), (1, 1, 1), (3, 2, 1, 1),
            (2, 4, 1, 0), (1, 1, 1, 1, 1), (1, 1, 2, 4))
    results = [sharp_pairs(w) for w in laws]
    total, hits = map(sum, zip(*results))
    assert results[0][1] and results[2][1] and results[3][1]
    print(f"Equality test agrees on {total} weighted pairs with {hits} nonconstant equalities.")


def arrivals():
    for others in range(1, 14):
        for k in range(others + 1):
            # Integrate t^k (1-t)^(others-k) by polynomial expansion.
            value = sum(
                Q((-1)**j * comb(others - k, j), k + j + 1)
                for j in range(others - k + 1)
            )
            assert value == Q(1, (others + 1) * comb(others, k))
            assert value == Q(factorial(k) * factorial(others - k), factorial(others + 1))
    print("Arrival-time mixture gives every predecessor atom through 14 players.")


def three_players():
    def pay(order, bonus):
        result = [0, 0, 0]
        for team, amount in [((1, 2), 1 + bonus), ((2, 3), 2), ((1, 2, 3), 3)]:
            result[max(team, key=order.index) - 1] += amount
        return tuple(result)

    orders = list(permutations((1, 2, 3)))
    table = [pay(order, 0) for order in orders]
    assert table == [(0, 1, 5), (0, 6, 0), (1, 0, 5), (4, 0, 2), (0, 6, 0), (4, 2, 0)]
    assert [Q(sum(col), 6) for col in zip(*table)] == [Q(3, 2), Q(5, 2), 2]
    assert Q(table.count((0, 6, 0)), 6) == Q(1, 3)
    for i, order in enumerate(orders):
        extra = tuple(x - y for x, y in zip(pay(order, 10), table[i]))
        assert extra == ((0, 10, 0) if i in (0, 1, 4) else (10, 0, 0))
    print("All six payout vectors, the mean, the jackpot and the bonus recipients agree.")


def growth():
    for n in range(8, 257):
        low, high = (n // 8) * 2**(n-3), (2*n+5) * (2**n-1)
        assert n * 2**n <= 120 * low <= 120 * high
        assert high <= 3 * n * 2**n
    print("Both bounds on the worst payout discrepancy pass through 256 players.")


def payment_counts(game, n):
    # Count complete vectors before dropping the other players' coordinates.
    joint = Counter()
    for order in permutations(range(n)):
        mask = 0
        payout = [0] * n
        for i in order:
            nxt = mask | (1 << i)
            payout[i] = game[nxt] - game[mask]
            mask = nxt
        assert sum(payout) == game[-1]
        joint[tuple(payout)] += 1
    return joint


def resolution():
    for n in range(1, 8):
        m = (n - 1) // 2
        unit = Q(1, n * comb(n - 1, m))
        # Distinct powers separate all the increments. The middle quota
        # moves only the edges with exactly m predecessors.
        base = [16**mask - 1 for mask in range(1 << n)]
        moved = [a + (mask.bit_count() > m) for mask, a in enumerate(base)]
        joint = [payment_counts(v, n) for v in (base, moved)]
        mixture = joint[0] + joint[1]
        assert sum(mixture.values()) == 2 * factorial(n)
        for i in range(n):
            def marginal(counts):
                t = Counter()
                total = sum(counts.values())
                for x, count in counts.items():
                    t[x[i]] += Q(count, total)
                return t

            a, b = map(marginal, joint)
            midpoint = marginal(mixture)
            assert len(a) == len(b) == 1 << (n-1)
            assert set(a) != set(b)
            for table in (a, b):
                assert min(table.values()) == unit
                assert max(abs(midpoint[z] - table[z]) for z in midpoint) == unit / 2
                # Move just inside the admissible radius from the midpoint.
                near = {z: (99 * midpoint[z] + table[z]) / 100 for z in midpoint}
                assert {z for z in near if near[z] > unit / 2} == set(table)
    print("Payment probabilities recover all supports below the threshold.")
    print("A common joint mixture attains the ambiguous endpoint for 1 through 7 players.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Turn on Python assertions to run these checks.")
    equality()
    arrivals()
    three_players()
    growth()
    resolution()
