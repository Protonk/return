"""Rebuild the three-row F20 review witness from the pinned word-probe data."""

from itertools import combinations
from math import isqrt, prod

from replay import cutoff
from word_probe import PARAMETER, TAILS, observations, replay_input, separating_addresses, word


BASE = 1 << 64
REVIEW_TAILS = TAILS[:3]
QUADRATIC = 414510056


def inputs(t):
    s = 2364 + 36 * REVIEW_TAILS[0][1] * t * (90 + QUADRATIC * t)
    for k, y in REVIEW_TAILS:
        n, remainder = divmod((s*y + k)**2 - 9, y*y)
        assert remainder == 0 and n % 4 == 3 and isqrt(n) == s
        fresh, remainder = divmod(n - (s - 5)**2, 9)
        assert remainder == 0
        yield n, fresh


def parameter():
    # 9*y1*(fresh1 - fresh0) = 16*(a*t² + b*t + c).
    # The linear coefficient is odd, so every root modulo 2 lifts uniquely.
    k0, y0 = REVIEW_TAILS[0]
    k1, y1 = REVIEW_TAILS[1]
    scale = 72 * (y0*k1 - y1*k0)
    a = scale * QUADRATIC // 16
    b = scale * 90 // 16
    c = (2*2364*k1 + (k1*k1 - 9)//y1 - 703*y1) // 16
    precision = 27*64 - 4
    bits, root = 1, 0
    while bits < precision:
        bits = min(2*bits, precision)
        modulus = 1 << bits
        root = (root - (a*root*root + b*root + c) * pow(2*a*root + b, -1, modulus)) % modulus

    # Keep the published residues for both odd denominators.
    modulus = 1 << precision
    odd = prod(y for _, y in REVIEW_TAILS[1:])
    start = root + modulus * ((PARAMETER - root) * pow(modulus, -1, odd) % odd)
    step = modulus * odd

    def gap(index):
        (_, q0), (_, q1), _ = inputs(start + step*index)
        return q1 - q0

    # Come up to the boundary from below to match several upper words as well.
    target = BASE**64
    lo, hi = 0, 1
    assert gap(lo) < target
    while gap(hi) < target:
        lo, hi = hi, 2*hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if gap(mid) < target:
            lo = mid
        else:
            hi = mid
    return start + lo*step


def fixed_addresses(large):
    """Each promise contains a pair with opposite moves, even with a two-word decoder."""
    small = []
    for n, distance in [(5592907, 0), (5589199, 2)]:
        _, after, routes = replay_input(n)
        assert [r.d for _, r in routes if r] == [distance]
        small.append(after.q)
    sixteen = [q for _, q, _ in observations()]
    required = []
    for qs, address in [(small, 0), (sixteen, 4), (large, 27)]:
        assert address in separating_addresses(qs, 64)
        occupied = range((max(qs).bit_length() + 63) // 64)
        required.append({j for j in occupied if word(qs[0], 64, j) != word(qs[1], 64, j)})
    assert all(a.isdisjoint(b) for a, b in combinations(required, 2))
    print('The three opposite-move pairs need disjoint address sets. Fixed addresses (0, 4, 27) suffice.')


def main():
    regs, views = [], []
    for i, (n, fresh) in enumerate(inputs(parameter())):
        first, after, routes = replay_input(n)
        assert after.q == fresh
        views.append((n >> (n.bit_length() - 10), isqrt(n), cutoff(n), first.index,
                      first.form.p, first.form.q, first.root, first.pairs,
                      first.coefficients, after.p))
        wins = [(r.d, r.c) for _, r in routes if r]
        assert wins == [[(2, 9)], [(0, 9)], [(0, 10)]][i]
        print(f'row {i}   eligible {[j for j, _ in routes]}   (distance, checks) {wins}'
              f'   word 27 {word(fresh, 64, 27):016x}   word 64 {word(fresh, 64, 64)}')
        regs.append(fresh)
    assert len(set(views)) == 1 and all(q.bit_length() == 4099 for q in regs)
    diff = regs[0] ^ regs[1]
    assert (diff & -diff).bit_length() - 1 == 1730
    assert all(word(regs[1], 64, j) == word(regs[0], 64, j) for j in range(61, 64))
    assert separating_addresses(regs, 64) == list(range(27, 61))
    print('Rows 0 and 1 agree on exactly 1730 low bits. Exactly addresses 27 through 60 separate row 0.')
    fixed_addresses(regs)


if __name__ == '__main__':
    main()
