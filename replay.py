"""Replay Gower & Wagstaff §§3.3–3.5 using only integer arithmetic."""

from dataclasses import dataclass
from math import gcd, isqrt
from typing import NamedTuple


class Form(NamedTuple):
    prev_q: int
    p: int
    q: int


def radicand(n):
    return 2 * n if n % 4 == 1 else n


def cutoff(d):
    return isqrt(isqrt(64 * d))  # floor(2 sqrt(2 sqrt(D)))


def advance(s, form):
    prev_q, p, q = form
    quotient = (s + p) // q
    next_p = quotient * q - p
    return Form(q, next_p, prev_q + quotient * (p - next_p))


def forward(d):
    """Yield F_1 through F_(B+2). The first execution of 2a has i = 0."""
    s = isqrt(d)
    form = Form(1, s, d - s * s)
    yield 1, form
    for index in range(2, 2 * cutoff(d) + 3):
        form = advance(s, form)
        assert form.p**2 + form.prev_q * form.q == d
        yield index, form


def key(q):
    return q if q % 2 else q // 2


@dataclass(frozen=True)
class Square:
    index: int
    form: Form
    root: int
    pairs: tuple
    coefficients: tuple

    def query(self):
        return self.root, self.form.p % self.root


def squares(n, normalized=False):
    """Take snapshots before changing either record in response to this query."""
    d = radicand(n)
    limit = cutoff(d)
    pairs, coefficients = [], []
    for index, form in forward(d):
        p, q = form.p, form.q
        if index % 2 == 0:
            root = isqrt(q)
            if root**2 == q:
                event = Square(index, form, root, tuple(pairs), tuple(coefficients))
                yield event
                if root == 1:
                    return  # Each observer either turns or stops at a period match.
                if event.query() in pairs:
                    del pairs[:pairs.index(event.query()) + 1]

        # Fi is now the departing form. These writes precede the test on F(i+1).
        g = key(q)
        if 2 * g <= limit:
            pairs.append((g, p % g))
            if normalized:
                coefficients.append(g)
        if not normalized and (q if q % 2 == 0 else 2 * q) < limit:
            coefficients.append(q)  # §3.5 prints |c|, including for even c.


class Return(NamedTuple):
    start: Form
    checks: int
    p: int
    next_p: int
    q: int
    divisor: int


def inverse_root(d, s, form, root):
    p = s - (s - form.p) % root
    assert (d - p * p) % root == 0
    return Form(root, p, (d - p * p) // root)


def reverse(n, event):
    """Independent of both records. Recover each next Q by exact division."""
    d = radicand(n)
    s = isqrt(d)
    start = inverse_root(d, s, event.form, event.root)
    _, p, q = start
    checks = 0
    while True:
        next_p = ((s + p) // q) * q - p
        checks += 1
        if next_p == p:
            divisor = key(q)
            assert n % divisor == 0
            return Return(start, checks, p, next_p, q, divisor)
        p = next_p
        assert (d - p * p) % q == 0
        q = (d - p * p) // q


def search(upper, normalized=False):
    """Common prefix of the two ordinary runs on each input, including its last query."""
    inputs = queries = 0
    misses = []
    for n in range(3, upper + 1, 2):
        if any(n % (k * k) == 0 for k in range(3, isqrt(n) + 1, 2)):
            continue
        inputs += 1
        for event in squares(n, normalized):
            queries += 1
            divisor = reverse(n, event).divisor
            exact_skips = event.query() in event.pairs
            list_skips = event.root in event.coefficients
            if not exact_skips and list_skips and 1 < divisor < n:
                misses.append((n, event))
            if not (exact_skips and list_skips) or event.root == 1:
                break
    return inputs, queries, misses


def report_miss(n, turn, normalized=False):
    """Print the history to the missed turn and follow the list to its own stop."""
    limit = cutoff(radicand(n))
    print(f"\nN={n}, L={limit}, missed turn at F{turn.index}")
    for index, form in forward(radicand(n)):
        if index == turn.index:
            break
        g = key(form.q)
        if 2 * g <= limit:
            print(f"  F{index}: P={form.p}, Q={form.q}, enqueue ({g}, {form.p % g})")

    for event in squares(n, normalized):
        result = reverse(n, event)
        listed = event.root in event.coefficients
        action = "skip" if listed else "turn"
        if listed and event.root == 1:
            action = "period stop"
        print(f"  F{event.index} {tuple(event.form)}, query={event.query()}:")
        if event.index <= turn.index:
            exact = "skip and dequeue through match" if event.query() in event.pairs else "turn"
            print(f"    queue={list(event.pairs)} -> {exact}")
        print(f"    list={list(event.coefficients)} -> {action}")
        print(f"    reverse G0={tuple(result.start)}, P'=P={result.p}, Q={result.q},"
              f" d={result.divisor}, checks={result.checks}")
        if not listed:
            forward_cost = event.index - turn.index
            delay = forward_cost + result.checks - reverse(n, turn).checks
            print(f"  After the miss: {forward_cost} more forward + {result.checks} reverse,"
                  f" net {delay:+d} steps. {n} = {result.divisor} * {n // result.divisor}.")
            return
        if event.root == 1:
            print("  List stopped at the period match.")
            return
    print("  List exhausted the forward bound.")


def handoff_game():
    print("\nOne-bit handoff after reading F1. Query supplies only (P, Q).")
    answers = {}
    for n in (259, 403):
        _, first = next(forward(radicand(n)))
        assert first.q == 3
        residue = first.p % 3
        bit = residue - 1  # The two possible residues are 1 and 2.
        answers[n] = {}
        for event in squares(n):
            if event.root != 3:
                break
            p, q = event.form.p, event.form.q
            result = reverse(n, event)
            worth = 1 < result.divisor < n
            assert (p % isqrt(q) != 1 + bit) == worth
            answers[n][p, q] = worth
            print(f"  N={n}, retained bit={bit}, F{event.index}, query={(p, q)}:"
                  f" d={result.divisor}, worth={worth}")
    assert answers == {259: {(13, 9): False, (14, 9): True},
                       403: {(14, 9): False, (13, 9): True}}


def report_prefix_pair(k):
    u = 25 + 84 * k
    s = 4 * u
    inputs = (s * s + 3, s * s + 3 * u)
    for n, g in zip(inputs, (1, u)):
        d = radicand(n)
        walk = forward(d)
        _, opening = next(walk)
        _, second = next(walk)
        event = next(squares(n))
        hit = reverse(n, event)
        bit = opening.q == 3
        keys = tuple(stored_key for stored_key, _ in event.pairs)
        assert d == n and isqrt(d) == s and opening.q == 3 * g
        assert second.q == ((4 * s - 1) // 3 if bit else 4 * u + 1) and second.q % 8 == 5
        assert (event.index, event.form.p, event.form.q) == (4, s - 3, 9)
        assert keys == ((3,) if bit else ())
        assert hit == Return(Form(3, s, g), 1, s, s, g, g)
        assert gcd(s, n) == hit.divisor and (not bit) == (1 < hit.divisor < n)
        print(f"  N={n}, Q1={opening.q}, s={s}, first square F{event.index} "
              f"({event.form.p}, {event.form.q}), keys={list(keys)}, check 1 gives {hit.divisor}")
    return inputs


def prefix_extension_game():
    print("\nClocked first square at u=109")
    report_prefix_pair(1)
    digits = "101"
    extra = len(digits) + 24
    a = int(digits, 2)
    left = a << extra
    k = (isqrt(left) - 100) // 336 + 1
    print(f"\nShared binary prefix {digits}, {extra} further bits, k={k}")
    for n in report_prefix_pair(k):
        assert n >> extra == a


def deadline_game():
    print("\nAn eleven-tick allowance from the first square")
    for n, q1, inverse_q, expected in (
        (5_592_907, 4411, 3046, [(20, 11, 331), (30, 13, 331)]),
        (5_589_199, 703, 1810, [(20, 12, 203), (22, 9, 11), (26, 10, 2233)]),
    ):
        d = radicand(n)
        s, limit = isqrt(d), cutoff(d)
        prefix = n >> (n.bit_length() - 10)
        _, opening = next(forward(d))
        bit = opening.q > s
        assert (prefix, s, limit, opening.q) == (0b1010101010, 2364, 137, q1)
        results = []
        for event in squares(n):
            if event.index > 20 + 11:
                break
            hit = reverse(n, event)
            if not results:
                assert (event.index, event.form.p, event.form.q, event.pairs, event.coefficients) == (
                    20, 2357, 9, (), ())
                assert hit.start == Form(3, 2363, inverse_q)
                print(f"  N={n}, prefix={prefix:b}, s={s}, cutoff={limit}, queue=[], list=[],"
                      f" Q1={opening.q}, bit={int(bit)}, reverse start={tuple(hit.start)}")
            assert 1 < hit.divisor < n
            advances = event.index - 20
            results.append((event.index, hit.checks, hit.divisor))
            print(f"    F{event.index} ({event.form.p}, {event.form.q}):"
                  f" {advances} advances + {hit.checks} checks = {advances + hit.checks} ticks,"
                  f" divisor {hit.divisor}")
        assert results == expected
        index, checks, _ = results[0 if bit else 1]
        assert index - 20 + checks == 11


def checkpoint_control():
    print("\nSave F14, advance twice, and test whether F16 is a square")
    for n, expected in ((48_297, (14, 4, 3, 6, 1)), (65_255, (16, 5, 5, 7, 0))):
        events = squares(n)
        saved = next(events)
        assert (saved.index, saved.form.p, saved.form.q, saved.pairs) == (14, 236, 121, ())
        index, form = next((i, f) for i, f in forward(radicand(n)) if i == saved.index + 2)
        square = index % 2 == 0 and isqrt(form.q)**2 == form.q
        turn = next(events) if square else saved
        if square:
            assert (turn.index, turn.form) == (index, form)
        hit = reverse(n, turn)
        assert 1 < hit.divisor < n
        ticks = index - saved.index + hit.checks
        restores = int(not square)
        assert (turn.index, hit.checks, hit.divisor, ticks, restores) == expected
        print(f"  N={n}, Q16={form.q}, square={square}, turn F{turn.index}:"
              f" 2 advances + {hit.checks} checks = {ticks} ticks, divisor {hit.divisor},"
              f" saves=1, restores={restores}")


def deadline_prefix_101():
    """Independently replay the two completions printed by the polynomial checker."""
    from itertools import islice

    print("\nEleven-tick deadline after prefix 101, 369 further bits, k=214187011699")
    common = []
    for n, expected in (
        (6012273546923129720948750350722391225622321259216842213135655486436189015757030935853682139314135997634712539467,
         [(20, 11)]),
        (6012273546923129720948750350722391225622321259216842213014061445158104230241411702420640448662773785072642694303,
         [(20, 12), (22, 9)]),
    ):
        d = radicand(n)
        s = isqrt(d)
        assert n >> 369 == 0b101 and n.bit_length() == 372
        events = squares(n)
        first = next(events)
        assert (first.index, first.form.p, first.form.q) == (20, s-7, 9)
        common.append((n >> 362, s, cutoff(d), first.pairs, first.coefficients))
        assert first.pairs == first.coefficients == ()
        sources = [(i, f) for i, f in islice(forward(d), 31) if i % 2 == 0 and isqrt(f.q)**2 == f.q]
        assert [i for i, _ in sources] == [i for i, _ in expected]
        bit = next(forward(d))[1].q > s
        print(f"  N={n}, Q1>s={bit}, first F20=({first.form.p}, 9)")
        for (i, f), (_, checks) in zip(sources, expected):
            event = first if i == first.index else next(events)
            assert (event.index, event.form) == (i, f)
            hit = reverse(n, event)
            assert hit.checks == checks and 1 < hit.divisor < n
            if (i == 20) == bit:
                assert i - 20 + checks == 11
            print(f"    F{i}: {i-20} advances + {hit.checks} checks, divisor {hit.divisor}")
    assert common[0] == common[1]


def main():
    n = 22_117_019
    square = next(squares(n))
    result = reverse(n, square)
    assert (square.index, square.form, square.pairs, square.coefficients) == (
        18, (6314, 1737, 3025), (), ())
    assert result == ((55, 4652, 8653), 8, 4451, 4451, 4451, 4451)
    assert result.divisor * 4969 == n
    print(f"N={n}, F{square.index} {tuple(square.form)}, Q={square.form.q}={square.root}^2,"
          f" queue=[], G0={tuple(result.start)}")
    print(f"  After {result.checks} reverse checks: P'=P={result.p}, Q={result.q},"
          f" {result.divisor} * {n // result.divisor} = {n}")

    upper = 1000
    inputs, queries, misses = search(upper)
    print(f"\nLiteral §3.5 list, odd squarefree 3..{upper}: {inputs} inputs,"
          f" {queries} common square queries, {len(misses)} proper turns missed.")
    print("  Missed (N, form index):", [(n, event.index) for n, event in misses])
    report_miss(*misses[0])
    print("\nFirst miss with the queried key still in the exact queue:")
    live = next((n, e) for n, e in misses if any(g == e.root for g, t in e.pairs))
    report_miss(*live)
    print("\nVariant retaining just the normalized §3.3 keys:")
    _, _, normalized_misses = search(upper, normalized=True)
    report_miss(*normalized_misses[0], normalized=True)
    handoff_game()
    prefix_extension_game()
    deadline_game()
    checkpoint_control()
    deadline_prefix_101()


if __name__ == "__main__":
    main()
