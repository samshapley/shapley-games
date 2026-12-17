"""Independent finite checks. Python 3.10+, standard library only.
The proof in the text is for all n. This file tests small instances exactly.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, lcm
from random import Random


def partitions(U):
    if U == 0:
        yield ()
        return
    b = U & -U
    for t in partitions(U ^ b):
        yield (b,) + t
        for i, s in enumerate(t):
            yield t[:i] + (s | b,) + t[i + 1 :]


def joint(v, blocks):
    outcomes = []
    for p in permutations(range(len(blocks))):
        vec = [0] * len(blocks)
        a = 0
        for i in p:
            b = a | blocks[i]
            vec[i] = v[b] - v[a]
            a = b
        outcomes.append(tuple(vec))
    return tuple(sorted(outcomes))


def moments(law):
    # Unnormalized first and second moments. Number of orders is fixed.
    return tuple((sum(z), sum(x * x for x in z)) for z in zip(*law))


def compact(v, experiments):
    return tuple(moments(joint(v, p)) for p in experiments if len(p) <= 3)


def split(x, N):
    return min(x, x ^ N)


def same_component_invariant(v):
    N = len(v) - 1
    a = {s: v[s] + v[s ^ N] - v[N] for s in range(1, (N + 1) // 2)}
    g = tuple(v[s] - v[N ^ s] + v[N] for s in range(N + 1))
    unseen = {s for s, x in a.items() if x}
    comps = []
    while unseen:
        root = min(unseen)
        todo = [root]
        found = {root}
        unseen.remove(root)
        while todo:
            s = todo.pop()
            # The canonical representatives all omit the highest bit.
            adj = {t for t in unseen if (s & t) in (0, s, t)}
            unseen -= adj
            found |= adj
            todo.extend(adj)
        comps.append(tuple((s, a[s] if a[root] > 0 else -a[s]) for s in sorted(found)))
    return g, tuple(comps)


def reconstruct(v):
    # Decoder uses only two-block moments and one focal raw second moment
    # per edge in a spanning forest. All outputs use a positive root per component.
    N = len(v) - 1
    V = sum(joint(v, (N,))[0])
    g = {0: F(0), N: F(V)}
    sq = {}
    for s in range(1, (N + 1) // 2):
        a, b = moments(joint(v, (s, N ^ s)))[0]
        g[s] = F(a, 2)
        g[N ^ s] = V - g[s]
        sq[s] = F(b, 2) - g[s] ** 2
    from math import isqrt

    val = {0: F(0)}
    unknown = {s for s in sq if sq[s]}
    roots = calls = 0
    while unknown:
        r = min(unknown)
        roots += 1
        val[r] = F(isqrt(sq[r].numerator), isqrt(sq[r].denominator))
        assert val[r] ** 2 == sq[r]
        unknown.remove(r)
        todo = [r]
        while todo:
            s = todo.pop()
            for t in sorted(unknown):
                if s & t not in (0, s, t):
                    continue
                A, B = next(
                    (a, b) for a, b in product((s, N ^ s), (t, N ^ t)) if not a & b
                )
                C = N ^ A ^ B
                calls += 1
                second = F(moments(joint(v, (A, B, C)))[2][1], 6)
                diff2 = (
                    3 * second
                    - 2 * (g[C] ** 2 + sq[split(C, N)])
                    - (V - g[A] - g[B]) ** 2
                )
                val[t] = (sq[t] + sq[s] - diff2) / (2 * val[s])
                assert val[t] ** 2 == sq[t]
                unknown.remove(t)
                todo.append(t)
    out = tuple(g[s] + val.get(split(s, N), 0) for s in range(N + 1))
    assert same_component_invariant(out) == same_component_invariant(v)
    return out, roots, calls


def inverse():
    N = 15
    P = tuple(partitions(N))
    assert len(P) == 15
    by_moment, by_graph, cnt = {}, {}, Counter()
    # All ternary residuals on the 7 nontrivial splits at one fixed self-dual part.
    for a in product((-1, 0, 1), repeat=7):
        v = tuple(2 * s.bit_count() + (0, *a)[split(s, N)] for s in range(N + 1))
        key = compact(v, P)
        graph = same_component_invariant(v)
        full = tuple(joint(v, p) for p in P)
        assert by_moment.setdefault(key, (graph, full)) == (graph, full)
        assert by_graph.setdefault(graph, key) == key
        cnt[graph] += 1
        out, c, q = reconstruct(v)
        assert q + c == sum(x != 0 for x in a) and c == len(graph[1])
        assert all(joint(out, p) == law for p, law in zip(P, full))
    assert all(cnt[g] == 2 ** len(g[1]) for g in cnt)
    print(
        "Ternary residual games:",
        sum(cnt.values()),
        "classes:",
        len(cnt),
        "class sizes:",
        dict(sorted(Counter(cnt.values()).items())),
    )
    rng = Random(61423)
    for _ in range(50):
        v = [0] + [rng.randint(-10, 10) for i in range(31)]
        w, _, _ = reconstruct(v)
        assert all(joint(v, p) == joint(w, p) for p in partitions(31))
    # Uniform order alone on the unmerged game does not suffice.
    q1 = [int(x.bit_count() >= 1) for x in range(16)]
    q2 = [int(x.bit_count() >= 2) for x in range(16)]
    assert joint(q1, (1, 2, 4, 8)) == joint(q2, (1, 2, 4, 8))
    assert compact(q1, P) != compact(q2, P)
    print("50 further five-player games and the voting counterexample passed.")


def balance(n):
    m = n - 1
    L = lcm(*(comb(m, k) for k in range(1, m + 1)))
    return L, F((m * L) % 2, n * L)


def sharpness():
    for n in range(2, 13):
        m = n - 1
        L, delta = balance(n)
        # Integer subset sums computed separately from the proposed formula.
        attainable = 1
        for k in range(1, n):
            d = comb(m, k)
            for _ in range(d):
                attainable |= attainable << (L // d)
        t = m * L // 2
        best = t
        while not (attainable >> best) & 1:
            best -= 1
        assert F(m * L - 2 * best, n * L) == delta
        a = F(best, n * L)
        b = F(m, n) - a
        rho2 = a * b / ((1 - a) * (1 - b))
        assert (delta != 0) == (n & (n - 1) == 0)
        print(
            "n =",
            n,
            "mass gap =",
            delta,
            "squared maximal cancellation correlation =",
            rho2,
        )

    # Directly realize arbitrary nonnegative profiles as superadditive games.
    def realize(z):
        M = max(z)
        return [
            M * (s >> 1).bit_count() ** 2 + (s & 1) * z[s >> 1]
            for s in range(2 * len(z))
        ]

    def test_game(z):
        v = realize(z)
        assert v[0] == 0
        for s in range(len(z)):
            assert v[2 * s + 1] - v[2 * s] == z[s]
        for a in range(len(v)):
            for b in range(len(v)):
                if not a & b:
                    assert v[a | b] >= v[a] + v[b]

    for n in (3, 4):
        m = n - 1
        zlist = [(0,) + x for x in product((0, 1), repeat=2**m - 1)]
        weights = [F(1, n * comb(m, s.bit_count())) for s in range(2**m)]

        def var(z, weights=weights):
            return (
                sum(w * x * x for x, w in zip(z, weights))
                - sum(w * x for x, w in zip(z, weights)) ** 2
            )

        for z in zlist:
            test_game(z)
        best = min(
            var([x + y for x, y in zip(f, g)]) / (var(f) + var(g))
            for f in zlist
            for g in zlist
            if any(f) or any(g)
        )
        assert best >= F(2, n + 1)
        assert (best == F(2, n + 1)) == (n == 3)
        print("Smallest variance ratio among binary profiles at n =", n, "is", best)
    print("The small variance tests passed.")


def bonus_tests():
    from math import factorial

    for n in (2, 3, 4):
        players = range(n)
        coal = range(1, 2**n)
        opts = [[i for i in players if s >> i & 1] for s in coal]
        ordered = {
            tuple(max(t, key=p.index) for t in opts) for p in permutations(players)
        }
        assert len(ordered) == factorial(n)

        def payout(sig, div, n=n):
            result = [0] * n
            for i, x in zip(sig, div):
                result[i] += x
            return tuple(result)

        def dividends(k, n=n, coal=coal):
            a = [0] * 2**n
            for t in coal:
                a[t] = int(t.bit_count() >= k) - sum(
                    a[s] for s in range(t) if s & t == s
                )
            return a[1:]

        quotas = [dividends(k) for k in range(1, n + 1)]
        survivors = set()
        seen = set()
        marker = [1 << j for j in range(len(opts))]
        for sig in product(*opts):
            code = payout(sig, marker)
            assert code not in seen
            seen.add(code)
            if all(min(payout(sig, q)) >= 0 for q in quotas):
                survivors.add(sig)
        assert survivors == ordered
        print("n =", n, "selectors =", len(seen), "quota survivors =", len(survivors))
        if n == 3:
            ex = [0, 0, 1, 0, 0, 2, 3]
            target = [(0, 1, 5), (0, 6, 0), (1, 0, 5), (4, 0, 2), (0, 6, 0), (4, 2, 0)]
            assert [
                payout(tuple(max(t, key=p.index) for t in opts), ex)
                for p in permutations(players)
            ] == target
            a = [-2, 0, 1, -2, 0, 3, 1]
            d = 2 * sum(map(abs, a)) + 1
            for sig, tau in product(product(*opts), repeat=2):
                start = payout(sig, [x * d for x in marker])
                change = payout(tau, [v - x * d for x, v in zip(marker, a)])
                end = [x + y for x, y in zip(start, change)]
                assert (max(map(abs, end)) <= sum(map(abs, a))) == (sig == tau)
    for n in range(4, 8):
        counts = Counter()
        for p in permutations(range(n)):
            sign = (-1) ** sum(i > j for k, i in enumerate(p) for j in p[k + 1 :])
            for k, i in enumerate(p):
                counts[i, frozenset(p[:k])] += sign
        assert not any(counts.values())
    print("Bonus decoding, illustration, and parity checks passed.")


def bonus_error_checks():
    # Compute quota dividends independently by inclusion-exclusion.
    for n in range(8, 65):
        r = n // 8
        R = 2 ** (n - 3)

        def mob(l, k):
            return sum((-1) ** (l - j) * comb(l, j) for j in range(k, l + 1))

        div = [[mob(l, k) for l in range(n + 1)] for k in range(1, 2 * r + 1)]
        for k, a in enumerate(div, 1):
            for s in range(2, 2 * r + 1, 2):
                shift = sum(comb(s - 2, l - 2) * a[l] for l in range(2, s + 1))
                assert shift == int(s == k) - int(s - 1 == k)
            for b in div[: k - 1]:
                d = sum(comb(n, l) for l in range(1, n + 1) if a[l] != b[l])
                assert d >= 2 ** (n - 1) > 2 * R + 1
    print(
        "Bonus lower bound: separations and signed changes checked at n = 8 through 64."
    )


def cube_test():
    # Exhaustively reassign the separate supports on the 3-cube.
    # Powers of 11 ensure no accidental four-edge linear identities.
    N = 7
    v = [0] + [11**s for s in range(1, N + 1)]
    dual = [v[N] - v[s ^ N] for s in range(N + 1)]
    options = []
    for i in (1, 2, 4):
        starts = [s for s in range(N + 1) if not s & i]
        vals = [v[s | i] - v[s] for s in starts]
        options.append([dict(zip(starts, p)) for p in permutations(vals)])
    recovered = set()
    for x, y, z in product(*options):
        e = {1: x, 2: y, 4: z}
        w = [0]
        for s in range(1, N + 1):
            i = s & -s
            w.append(w[s ^ i] + e[i][s ^ i])
        if all(w[t | i] - w[t] == a for i in e for t, a in e[i].items()):
            recovered.add(tuple(w))
    assert recovered == {tuple(v), tuple(dual)}
    print(
        "3-cube support assignments checked: 13824. Recovered only the game and dual."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit(
            "Run this file without Python optimization so assertions are active."
        )

    bonus_tests()
    bonus_error_checks()
    cube_test()
    inverse()
    sharpness()
