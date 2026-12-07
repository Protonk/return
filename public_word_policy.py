"""Choose an address from public candidates and compare source commitments with the exact queue."""

import argparse
from itertools import islice
from math import isqrt
from typing import NamedTuple, Optional

from replay import Square, advance, cutoff, forward, key, radicand, reverse, squares
from route_search import Cost, check_source, sources
from word_probe import PARAMETER, TAILS, replay_input, word
from replay_word_address_review import inputs, parameter


class Plan(NamedTuple):
    address: Optional[int]
    decoder: dict
    tested: list
    xors: int


def plan(registers, choices, width=64):
    """Use only predicted registers. A decoder with key None is a constant policy."""
    common = set.intersection(*choices)
    if common:
        return Plan(None, {None: min(common)}, [], 0)
    tested = []
    xors = 0
    address = 0
    while True:
        tested.append(address)
        buckets = {}
        for i, value in enumerate(registers):
            buckets.setdefault(word(value, width, address), []).append(i)
        decoder = {}
        for value, members in buckets.items():
            common = set.intersection(*(choices[i] for i in members))
            if not common:
                break
            decoder[value] = min(common)
        else:
            return Plan(address, decoder, tested, xors)

        # Every usable address must split this particular losing bucket.
        changes = 0
        for i in members[1:]:
            changes |= registers[i] ^ registers[members[0]]
            xors += 1
        remaining = changes >> (width * (address + 1))
        if remaining == 0:
            return Plan(None, {}, tested, xors)
        trailing_zeros = (remaining & -remaining).bit_length() - 1
        address += 1 + trailing_zeros // width


def exact_div(a, b):
    result, remainder = divmod(a, b)
    assert remainder == 0
    return result


def predict(s, p, q, tails):
    """The promise gives (k,y) with (sy+k)^2 - D*y^2 = q."""
    after_p = (s+p)//q*q - p
    offset = (s-after_p) * (s+after_p)
    registers = []
    for k, y in tails:
        residual = exact_div(2*s*k + exact_div(k*k-q, y), y)
        registers.append(exact_div(offset + residual, q))
    return registers


def family(label, t, tails):
    s = 2364 + 36*13453520*t*(90 + 414510056*t)
    registers = predict(s, s-7, 9, tails)
    # Identity is a sufficient goal. No route labels are used to choose the address.
    result = plan(registers, [{i} for i in range(len(tails))])
    print(f'{label}   tested {result.tested}   {len(tails)*len(result.tested)} '
          f'predicted word extractions   register XORs {result.xors}')
    return result, registers


def live_bit_two(t):
    """Read bit 2 on arrival at F21. On the advancing branch, test the square at F22."""
    for i, (n, fresh) in enumerate(inputs(t)):
        first, after, routes = replay_input(n)
        assert first.index == 20 and after.q == fresh
        bit = (word(after.q, 64, 0) >> 2) & 1
        advances, source = 1, first.index
        if bit:
            arrival = advance(isqrt(radicand(n)), after)
            advances += 1
            if isqrt(arrival.q)**2 == arrival.q:
                source += 2
        restored = int(source == first.index)
        hit = dict(routes)[source]
        assert (source, hit.c, restored) == [(22, 9, 0), (20, 9, 1), (20, 10, 1)][i]
        assert advances + hit.c == 11
        print(f'  row {i} bit 2 = {bit}, turn at F{source}: {advances} + {hit.c} = 11 ticks'
              f' (advances + checks), saves=1, restores={restored}')


class View(NamedTuple):
    leading: int
    s: int
    limit: int
    index: int
    p: int
    q: int
    queue: tuple
    coefficients: tuple


def match_prefix(n, view, work):
    queue, coefficients = [], []
    for i, form in islice(forward(radicand(n)), view.index):
        work.advances += int(i > 1)
        if i == view.index:
            if (form.p, form.q, tuple(queue), tuple(coefficients)) == (
                    view.p, view.q, view.queue, view.coefficients):
                return Square(i, form, isqrt(form.q), tuple(queue), tuple(coefficients))
            return None
        if i % 2 == 0 and isqrt(form.q)**2 == form.q:
            return None
        # Before the first square both records can only grow.
        g = key(form.q)
        if 2*g <= view.limit:
            queue.append((g, form.p % g))
        if (form.q if form.q % 2 == 0 else 2*form.q) < view.limit:
            coefficients.append(form.q)
        if (tuple(queue) != view.queue[:len(queue)]
                or tuple(coefficients) != view.coefficients[:len(coefficients)]):
            return None
    return None


def completions(view):
    """Recover all compatible odd inputs from the public view, including the records."""
    s, p, q = view.s, view.p, view.q
    assert view.index % 2 == 0 and view.index < 2*view.limit+2 and q == isqrt(q)**2 > 1
    after_p = (s+p)//q*q-p
    lo = (s*s + 1 - after_p**2 + q - 1)//q
    hi = (s*s + 2*s - after_p**2)//q
    work = Cost()
    starts, rows = 0, []
    for fresh in range(lo, hi+1):
        disc = after_p**2 + q*fresh
        if disc % 4 != 3 and disc % 8 != 2:
            continue
        n = disc if disc % 2 else disc//2
        if n >> max(0, n.bit_length()-10) != view.leading or cutoff(disc) != view.limit:
            continue
        starts += 1
        first = match_prefix(n, view, work)
        if first is not None:
            rows.append((n, fresh, first))
    print(f'F{view.index}   public Q\' range [{lo}, {hi}]   {starts} prefix starts   '
          f'{work.advances} simulated advances   {len(rows)} completions')
    return rows


def ordinary_ticks(n, first):
    """Follow the exact queue from the ordinary handoff, with no saved cursor."""
    for event in squares(n):
        hit = event.query() in event.pairs
        print(f'    F{event.index} query {event.query()}, queue {list(event.pairs)}: '
              f'{"hit" if hit else "miss"}')
        if not hit:
            result = reverse(n, event)
            assert 1 < result.divisor < n and n % result.divisor == 0
            distance = event.index - first.index
            ticks = distance + result.checks
            print(f'    ordinary: {distance} advances + {result.checks} checks = {ticks} ticks, '
                  f'factor {result.divisor}, no checkpoint')
            return ticks
        if event.root == 1:
            break
    raise AssertionError(f'No ordinary queue turn on {n}')


def deadline_example(view, horizon, expected, expected_prices):
    rows = completions(view)
    work = Cost()
    costs = []
    for n, fresh, first in rows:
        hits = []
        for source in sources(radicand(n), first, horizon, work):
            hit = check_source(n, radicand(n), view.s, source, horizon, work)
            if hit:
                hits.append(hit)
        print(f'  N={n}   Q\'={fresh}   (distance, checks, factor) {list(map(tuple, hits))}')
        costs.append({r.d: r.d+r.c for r in hits})

    assert [(n, q) for n, q, _ in rows] == expected
    minima = [min(c.values()) for c in costs]
    informed = max(minima)
    shared = set.intersection(*(set(c) for c in costs))
    deadline, distance = min((max(c[d] for c in costs), d) for d in shared)
    regs = [q for _, q, _ in rows]
    fastest = [{d for d, ticks in c.items() if ticks == best} for c, best in zip(costs, minima)]
    probe = plan(regs, fastest)
    assert probe.address is not None and probe.decoder
    for t in range(informed, horizon+1):
        choices = [{d for d, ticks in c.items() if ticks <= t} for c in costs]
        result = plan(regs, choices)
        assert result.decoder and result.address == (0 if t < deadline else None)
    print(f'  informed {informed}   fixed source {distance} by {deadline}   route census '
          f'{work.advances} advances + {work.checks} checks, {work.initializers} initializations')

    totals = []
    for (n, _, first), c in zip(rows, costs):
        fixed = c[distance]
        observed = word(advance(view.s, first.form).q, 64, probe.address)
        chosen = probe.decoder[observed]
        paid = 1 + c[chosen]
        print(f'  N={n}   fixed F{first.index + distance}: {distance} + {fixed - distance} = {fixed} ticks')
        print(f'    paid word {probe.address} = {observed}, choose F{first.index + chosen}: '
              f'1 + {chosen} + {c[chosen] - chosen} = {paid} ticks, one save and one restore')
        totals.append((fixed, paid, ordinary_ticks(n, first)))
    worst = tuple(map(max, zip(*totals)))
    assert worst == expected_prices and worst[:2] == (deadline, 1 + informed)
    print(f'  Worst case: fixed source {worst[0]} ticks, paid probe {worst[1]} ticks, '
          f'ordinary exact queue {worst[2]} ticks.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--f6', action='store_true', help='replay just the three prices at F6')
    args = parser.parse_args()
    deadline_example(View(887, 3813, 174, 6, 3810, 121, ((11, 4),), (22,)), 52,
                     [(7270029, 9), (14544051, 42)], (52, 28, 27))
    if args.f6:
        return

    family('Published sixteen', PARAMETER, TAILS)
    family('Accepted three', parameter(), TAILS[:3])
    # Preserve the low word on rows 0/1, then lift so rows 0/2 collide at word 1.
    t = 4215553272901813227513044626825828318913398829351323840
    policy, qs = family('New three', t, TAILS[:3])
    assert policy.tested == [0, 1, 2]
    assert [word(x, 64, 2) for x in qs] == [
        0x8f15d877b79472b5, 0xbb05c6084ddfd822, 0xf54edfd16155235a]
    for j in policy.tested:
        print(f'  address {j}  ', '  '.join(f'{word(x, 64, j):016x}' for x in qs))
    live_bit_two(t)
    deadline_example(View(531, 8343, 258, 20, 8315, 49, ((7, 6),), (14,)), 70,
                     [(69613643, 16123), (69615995, 16171)], (70, 51, 50))


if __name__ == '__main__':
    main()
