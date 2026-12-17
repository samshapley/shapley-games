"""Edge cases in the three papers on marginal contributions.

These tests use signed or rational payouts and exact arithmetic. Each check
builds the games directly from their coalition values or dividend coordinates.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb

from check_marginals import joint, partitions, same_component_invariant


def variance(profile, weights):
    assert sum(weights) == 1 and len(weights) == len(profile)
    mean = sum(p * x for p, x in zip(weights, profile))
    return sum(p * (x - mean) ** 2 for p, x in zip(weights, profile))


def uncertainty():
    # Omitting the zero condition at the empty coalition permits cancellation.
    for n in range(2, 8):
        subsets = range(1 << n)
        v = [-int(s == 0) for s in subsets]
        w = [max(s.bit_count() - 1, 0) for s in subsets]
        for a, b in product(subsets, repeat=2):
            if not a & b:
                assert v[a] + v[b] <= v[a | b]
                assert w[a] + w[b] <= w[a | b]
        for i in (1 << j for j in range(n)):
            starts = [s for s in subsets if not s & i]
            weights = [Q(1, n * comb(n - 1, s.bit_count())) for s in starts]
            f = [v[s | i] - v[s] for s in starts]
            g = [w[s | i] - w[s] for s in starts]
            assert variance(f, weights) == variance(g, weights) == Q(n - 1, n**2)
            assert all(x + y == 1 for x, y in zip(f, g))

    # A law with an impossible predecessor set and an unbalanced optimal split.
    weights = (Q(7, 10), Q(1, 5), Q(1, 10), Q(0))
    f, g = (0, 3, 0, 99), (0, 0, 4, 41)
    assert variance(f, weights) == variance(g, weights) == Q(36, 25)
    assert variance([a + b for a, b in zip(f, g)], weights) == Q(5, 6) * (
        variance(f, weights) + variance(g, weights)
    )

    # All triples of binary profiles on a small space, including overlaps.
    for weights in [(Q(1, 4),) * 4, (Q(1, 5), Q(1, 5), Q(1, 5), Q(2, 5))]:
        profiles = [(0, *xs) for xs in product((0, 1), repeat=3)]
        v = {f: variance(f, weights) for f in profiles}
        p = weights[0]
        tight = []
        for family in product(profiles, repeat=3):
            joined = tuple(map(sum, zip(*family)))
            numerator = variance(joined, weights)
            denominator = sum(v[f] for f in family)
            bound = 3 * p * denominator / (2 + p)
            assert numerator >= bound
            if numerator == bound and denominator:
                tight.append(family)
                assert joined == (0, 1, 1, 1)
        assert len(tight) == (6 if p == Q(1, 4) else 0)
    print("Cancellation, unequal masses, null outcomes and three-game equality passed.")


def noisy_cube():
    # Powers of 11 keep all nonzero four-edge sums at least 11 away from zero.
    # With eta = 1 all edge values within a direction are isolated.
    for n in range(2, 6):
        N = (1 << n) - 1
        coalitions = range(N + 1)
        v = [0] + [11**s for s in range(1, N + 1)]
        dual = [v[N] - v[s ^ N] for s in coalitions]
        bits = [1 << j for j in range(n)]
        for u in (v, dual):
            for noise in (
                [s.bit_count() for s in coalitions],
                [Q(s % 3 - 1, 2) if s else Q(0) for s in coalitions],
            ):
                w = [x + err for x, err in zip(u, noise)]
                masks = {}
                for i in bits:

                    def edges(game, i=i, coalitions=coalitions):
                        return sorted(
                            (game[s | i] - game[s], s) for s in coalitions if not s & i
                        )

                    reference = edges(v)
                    measured = edges(w)
                    match = {}
                    for (x, a), (y, b) in zip(reference, measured):
                        assert abs(x - y) <= 1
                        match[b] = a
                    masks[i] = match[0]
                    assert all(match[b] == b ^ masks[i] for b in match)
                normal = all(mask == 0 for mask in masks.values())
                assert normal or all(masks[i] == N ^ i for i in bits)
                chosen = v if normal else dual
                assert chosen == u
                assert all(abs(w[s] - chosen[s]) <= s.bit_count() for s in coalitions)
                if noise[1] == 1:
                    assert abs(w[N] - chosen[N]) == n
    print(
        "Labeled supports with noise passed in both orientations, including equality."
    )


def incompatible_splits():
    # The largest ambiguity construction uses a central level above half.
    for n in range(2, 9):
        N = (1 << n) - 1
        m = n - 1
        k = m // 2 + 1
        splits = [s for s in range(1 << m) if s.bit_count() == k]
        assert len(splits) == comb(m, k)
        assert all(a & b and a & b not in (a, b) for a, b in combinations(splits, 2))
        v = [3 * s.bit_count() + int(min(s, s ^ N) in splits) for s in range(N + 1)]
        assert len(same_component_invariant(v)[1]) == len(splits)
        for s in range(N + 1):
            for j in range(n):
                if not s & (1 << j):
                    assert v[s] < v[s | (1 << j)]

    # Adding a tiny singleton residual reconnects two previously isolated splits.
    def game(sign, delta):
        d = {3: 1, 5: sign, 1: delta}
        return [2 * s.bit_count() + d.get(min(s, 15 ^ s), 0) for s in range(16)]

    for j in (1, 4, 10):
        delta = Q(1, 2**j)
        a, b = game(1, delta), game(-1, delta)
        assert (
            len(same_component_invariant(a)[1])
            == len(same_component_invariant(b)[1])
            == 1
        )
        for candidate in (b, [b[15] - b[15 ^ s] for s in range(16)]):
            assert max(abs(x - y) for x, y in zip(a, candidate)) == 2
        for blocks in partitions(15):
            assert joint(game(1, 0), blocks) == joint(game(-1, 0), blocks)
            for sign in (1, -1):
                u, v = game(sign, 0), game(sign, delta)
                for order in permutations(blocks):
                    s = 0
                    for block in order:
                        t = s | block
                        assert abs((u[t] - u[s]) - (v[t] - v[s])) <= delta
                        s = t
    print("Extremal split systems and loss of uniform continuity passed.")


def ticket_example():
    # At eight players there is one quota pair and 32 possible thresholds.
    # The other tests hold even when the total error reaches one.
    n, R = 8, 32
    teams = range(1, 1 << n)
    q1 = [(-1) ** (s.bit_count() - 1) for s in teams]
    q2 = [
        Q(0) if s.bit_count() < 2 else (-1) ** (s.bit_count() - 2) * (s.bit_count() - 1)
        for s in teams
    ]
    marker = [256 << j for j in range(len(teams))]

    def depth(v):
        return min(sum(x != y for x, y in zip(v, quota)) for quota in (q1, q2))

    for epsilon in (Q(0), Q(1, 100), Q(1, R), Q(1, 20), Q(1)):
        mass = min(epsilon, Q(1, R))
        for quota in (q1, q2):
            v = quota[:]
            previous = set()
            for j, amount in enumerate(marker):
                v[j] = amount
                active = set(range(min(R, depth(v))))
                assert len(previous ^ active) * mass <= epsilon
                previous = active
            assert len(previous) * mass == min(1, epsilon * R)

    # On the pair game, the modification exchanges only the top two ranks.
    # On q2 it gives the top player -1. Binary markers identify the recipient
    # of every dividend. No modified allocation can therefore be an order.
    def shifted(order, game):
        x, y = order[-1], order[-2]
        payment = [0] * n
        for s, a in zip(teams, game):
            recipient = (
                y
                if s == (1 << x) + (1 << y)
                else next(i for i in reversed(order) if s & (1 << i))
            )
            payment[recipient] += a
        return payment

    pairs = [int(s.bit_count() == 2) for s in teams]
    for order in ((0, 1, 2, 3, 4, 5, 6, 7), (2, 5, 1, 7, 0, 6, 4, 3)):
        exchanged = order[:-2] + (order[-1], order[-2])
        assert shifted(order, pairs) == [exchanged.index(i) for i in range(n)]
        assert shifted(order, q2)[order[-1]] == -1
        allocation = shifted(order, marker)
        decoded = [
            next(i for i, v in enumerate(allocation) if v & bit) for bit in marker
        ]
        assert all(s & (1 << i) for s, i in zip(teams, decoded))
        assert decoded[-1] == order[-1]
        assert decoded[(1 << order[-1]) + (1 << order[-2]) - 1] == order[-2]
    print("Perturbation tickets, failed comparisons and non-order payments passed.")


def integer_bonuses():
    for n in range(2, 6):
        K = max(comb(n - 1, k) for k in range(n))
        for order in permutations(range(n)):

            def payments(t, n=n, order=order, K=K):
                result = [0] * n
                result[order[-1]] = min(K, t)
                result[order[0]] = max(0, t - K)
                return result

            for t in range(-K, 2 * K + 1):
                diff = [x - y for x, y in zip(payments(t + 1), payments(t))]
                assert sorted(diff) == [0] * (n - 1) + [1]
            assert sum(x > 0 for x in payments(K + 1)) == 2
            assert sum(payments(K + 1)) == K + 1
    print(
        "The integer counterexample passes every tested unit step and fails the batch."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are active.")
    uncertainty()
    noisy_cube()
    incompatible_splits()
    ticket_example()
    integer_bonuses()
