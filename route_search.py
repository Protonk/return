"""Compare route selectors from the restored Serial handoff. Python standard library."""

import argparse
from collections import Counter
from dataclasses import dataclass, replace
from itertools import islice
from math import gcd, isqrt
from pathlib import Path
import subprocess
from typing import NamedTuple

from replay import Form, advance, cutoff, forward, inverse_root, key, radicand, reverse, squares


BUDGETS = (4, 8, 11, 16, 24, 32)


@dataclass
class Cost:
    advances: int = 0        # simulated departures after the handoff
    checks: int = 0          # simulated reverse checks
    initializers: int = 0
    principal_starts: int = 0
    half_advances: int = 0   # rebuilding the principal cycle from F₁
    products: int = 0
    euclid: int = 0          # quotient iterations in the two extended gcds
    reductions: int = 0      # reducing a product and looking to either side
    probes: int = 0          # proposed or supplied endpoint symmetry tests
    field_products: int = 0  # exact quadratic multipliers, including normalization
    coordinates: int = 0     # exact divisions to recover the matrix
    digits: int = 0          # quotient digits checked against the walk
    digit_divisions: int = 0
    peak_lift_bits: int = 0  # maximum, excluded from event totals


EVENTS = tuple(k for k in vars(Cost()) if k != 'peak_lift_bits')


class Source(NamedTuple):
    d: int
    index: int
    form: Form
    root: int


class Route(NamedTuple):
    d: int
    c: int
    factor: int


def sources(disc, first, budget, cost):
    """Pass squares legally from the handoff. A check must fit after each departure."""
    s, bound = isqrt(disc), 2 * cutoff(disc) + 2
    form = first.form
    for dist in range(budget):
        index = first.index + dist
        if index % 2 == 0:
            root = isqrt(form.q)
            if root * root == form.q:
                yield Source(dist, index, form, root)
                if root == 1:
                    break
        if index == bound or dist + 1 == budget:
            break
        form = advance(s, form)
        cost.advances += 1


def check_source(n, disc, s, src, budget, cost):
    """Check from the named source through the first hit. The caller pays to reach it."""
    cost.initializers += 1
    _, p, q = inverse_root(disc, s, src.form, src.root)
    for c in range(1, budget - src.d + 1):
        cost.checks += 1
        next_p = (s + p) // q * q - p
        if next_p == p:
            f = key(q)
            return Route(src.d, c, f) if 1 < f < n and n % f == 0 else None
        p = next_p
        q = (disc - p * p) // q
    return None


def shared(n, first, budget, cost):
    disc = radicand(n)
    s = isqrt(disc)
    for src in sources(disc, first, budget, cost):
        won = check_source(n, disc, s, src, budget, cost)
        if won:
            return won
    return None


class BinaryForm(NamedTuple):
    """Signed form (a, 2p, c) of discriminant 4D."""
    a: int
    p: int
    c: int


class Lift(NamedTuple):
    """Reciprocal ideal multiplier (x + y sqrt(D))/z, up to overall sign."""
    x: int = 1
    y: int = 0
    z: int = 1

    def times(self, disc, r, cost):
        cost.field_products += 1
        x = self.x * r.x + disc * self.y * r.y
        y = self.x * r.y + self.y * r.x
        z = self.z * r.z
        g = gcd(gcd(x, y), z)
        # Both signs generate the same ideal. Choose y >= 0 after division.
        sign = -1 if y < 0 or (y == 0 and x < 0) else 1
        result = Lift(sign * x // g, sign * y // g, abs(z) // g)
        cost.peak_lift_bits = max(cost.peak_lift_bits, *(v.bit_length() for v in result))
        return result


class Certificate(NamedTuple):
    endpoint: BinaryForm
    lift: Lift


def bezout(a, b, cost):
    """Return g, x, y with ax + by = g >= 0, counting Euclidean divisions."""
    r, t = abs(a), abs(b)
    x, u, y, v = 1, 0, 0, 1
    while t:
        q, remainder = divmod(r, t)
        r, t = t, remainder
        x, u = u, x - q * u
        y, v = v, y - q * v
        cost.euclid += 1
    return r, x if a >= 0 else -x, y if b >= 0 else -y


def compose(disc, f, h, cost):
    """Gower–Wagstaff §2.1.3, with the least nonnegative solution for z."""
    cost.products += 1
    m, x, y = bezout(f.a, f.p + h.p, cost)
    g, u, _ = bezout(m, h.a, cost)
    z = u * (x * (h.p - f.p) - f.c * y) % abs(h.a // g)
    a = (f.a // g) * (h.a // g)
    p = f.p + (f.a // g) * z
    c, rem = divmod(p * p - disc, a)
    assert rem == 0
    return BinaryForm(a, p, c), g


def reduced(s, f):
    # |sqrt(D) - |a|| < p < sqrt(D), with nonsquare D
    a = abs(f.a)
    p = f.p
    return p <= s and a + p > s and a - p <= s


def adjacent(disc, s, f, cost, left=False):
    """Equation (2.1), including its large-coefficient branch for raw products."""
    cost.reductions += 1
    axis = f.a if left else f.c
    m = abs(axis)
    cap = s if m * m < 4 * disc else m // 2
    p = cap - (cap + f.p) % m
    other, rem = divmod(p * p - disc, axis)
    assert rem == 0
    return BinaryForm(other, p, axis) if left else BinaryForm(axis, p, other)


def center(n, disc, s, f, cost):
    """Validate a supplied reduced form and its outgoing proper symmetry."""
    cost.probes += 1
    if f.p * f.p - f.a * f.c != disc or not reduced(s, f):
        return None
    q = abs(f.c)
    if q == 0 or (s + f.p) // q * q != 2 * f.p:
        return None
    divisor = key(q)
    return divisor if 1 < divisor < n and n % divisor == 0 else None


class Principal:
    """Rebuild F_{i/2} on demand after learning N. Retain the latest form."""
    def __init__(self, disc, cost):
        self.disc = disc
        self.forms = forward(disc)
        self.index, self.form = next(self.forms)
        self.lift = Lift()
        cost.principal_starts += 1
        cost.peak_lift_bits = max(1, cost.peak_lift_bits)

    def at(self, index, cost):
        assert self.index <= index
        while self.index < index:
            self.lift = self.lift.times(self.disc, Lift(self.form.p, 1, self.form.q), cost)
            self.index, self.form = next(self.forms)
            cost.half_advances += 1
        sign = 1 if index % 2 else -1
        return BinaryForm(sign * self.form.prev_q, self.form.p, -sign * self.form.q), self.lift


def landing(n, disc, s, src, principal, cost):
    """One principal product at the half-index, then a radius-one local search."""
    cost.initializers += 1
    g = inverse_root(disc, s, src.form, src.root)
    half, lift = principal.at(src.index // 2, cost)
    product, content = compose(disc, BinaryForm(-g.prev_q, g.p, g.q), half, cost)
    if content != 1:
        lift = lift.times(disc, Lift(content, 0, 1), cost)
    while not reduced(s, product):
        lift = lift.times(disc, Lift(product.p, 1, -product.c), cost)
        product = adjacent(disc, s, product, cost)
    if center(n, disc, s, product, cost):
        return Certificate(product, lift)
    for left in (True, False):
        other = adjacent(disc, s, product, cost, left)
        if center(n, disc, s, other, cost):
            step = Lift(-other.p, 1, other.a) if left else Lift(product.p, 1, -product.c)
            return Certificate(other, lift.times(disc, step, cost))
    return None


def lift_matrix(disc, start, endpoint, lift, cost):
    """Coordinates of U and U/alpha_start in the basis (1, 1/alpha_end)."""
    x, y, z = lift
    if z <= 0:
        return None
    v, w = y * disc - x * start.p, x - y * start.p
    nums = (x + y * endpoint.p, y * endpoint.prev_q, v + w * endpoint.p, w * endpoint.prev_q)
    dens = (z, z, z * start.prev_q, z * start.prev_q)
    entries = []
    for num, den in zip(nums, dens):
        cost.coordinates += 1
        q, rem = divmod(num, den)
        if rem:
            return None
        entries.append(q)
    a, b, c, d = entries
    if a < 0:
        a, b, c, d = -a, -b, -c, -d
    if abs(a * d - b * c) == 1:
        return a, b, c, d
    return None


def check_landing(n, disc, s, src, budget, cert, cost):
    """Factor the supplied lift into reductions. Verify floor, first hit and deadline."""
    ep, lift = cert
    factor = center(n, disc, s, ep, cost)
    if factor is None or src.d >= budget:
        return None
    cost.initializers += 1
    here = inverse_root(disc, s, src.form, src.root)
    end = Form(abs(ep.a), ep.p, abs(ep.c))
    matrix = lift_matrix(disc, here, end, lift, cost)
    if matrix is None:
        return None
    a, b, c, d = matrix
    checks = 1  # the outgoing equality at end
    while (a, b, c, d) != (1, 0, 0, 1):
        if checks >= budget - src.d or c <= 0 or min(a, b, d) < 0:
            return None
        digit = a // c
        cost.digit_divisions += 1
        if d:
            digit = min(digit, b // d)
            cost.digit_divisions += 1
        cost.digits += 1
        multiple = digit * here.q
        next_p = multiple - here.p
        if (digit < 1 or here.q <= 0 or next_p < 0 or next_p == here.p
                or not multiple <= s + here.p < multiple + here.q):
            return None
        next_q = here.prev_q + digit * (here.p - next_p)
        if next_q <= 0 or next_p * next_p + here.q * next_q != disc:
            return None
        here = Form(here.q, next_p, next_q)
        a, b, c, d = c, d, a - digit * c, b - digit * d
        checks += 1
    if here == end:
        return Route(src.d, checks, factor)
    return None


def with_composition(n, first, budget, cost):
    disc = radicand(n)
    s = isqrt(disc)
    principal = Principal(disc, cost)
    deferred = []
    for src in sources(disc, first, budget, cost):
        endpoint = landing(n, disc, s, src, principal, cost)
        if endpoint:
            won = check_landing(n, disc, s, src, budget, endpoint, cost)
            if won:
                return won, True
        deferred.append(src)
    for src in deferred:
        won = check_source(n, disc, s, src, budget, cost)
        if won:
            return won, False
    return None, False


def supplied(n, first, budget, d, cost):
    """Only d is supplied. Start at the handoff and independently recover c and f."""
    disc = radicand(n)
    for src in sources(disc, first, min(d + 1, budget), cost):
        if src.d == d:
            return check_source(n, disc, isqrt(disc), src, budget, cost)
    return None


def composite_squarefree(n):
    divisors = [k for k in range(3, isqrt(n) + 1, 2) if n % k == 0]
    return bool(divisors) and all(n % (k * k) for k in divisors)


def cohort(limit):
    for n in range(3, limit + 1, 2):
        if composite_squarefree(n):
            first = next(squares(n), None)
            if first and len(list(islice(sources(radicand(n), first, max(BUDGETS), Cost()), 2))) == 2:
                yield n, first


def probe(n, first):
    """One paid board advance. Give the planners only the reconstructed input and point."""
    second = advance(isqrt(radicand(n)), first.form)
    disc = second.p * second.p + first.form.q * second.q
    recovered = disc if disc % 2 else disc // 2
    p, q = first.form.p, first.form.q
    saved = replace(first, form=Form((disc - p * p) // q, p, q))
    assert (recovered, saved) == (n, first)
    return recovered, saved


def audit_sources(n, first, totals):
    """Independent, unpriced truth table. Also check rejected endpoint proposals."""
    disc = radicand(n)
    s = isqrt(disc)
    horizon = max(BUDGETS)
    principal = Principal(disc, Cost())
    rows = []
    for src in sources(disc, first, horizon, Cost()):
        hit = reverse(n, src)
        rows.append(Route(src.d, hit.checks, hit.divisor) if hit.checks <= 64 else Route(src.d, 0, 0))
        cert = landing(n, disc, s, src, principal, Cost())
        if cert:
            for budget in BUDGETS:
                if src.d >= budget:
                    continue
                matches = (cert.endpoint.p, abs(cert.endpoint.c)) == (hit.p, hit.q)
                expected = (Route(src.d, hit.checks, hit.divisor)
                            if matches and src.d + hit.checks <= budget else None)
                verified = check_landing(n, disc, s, src, budget, cert, Cost())
                if verified:
                    assert verified == expected
                elif expected:
                    totals[budget]['missed_lifts'] += 1
    return rows


def controls():
    # Collision after one reduction, using (a,p,c) for the signed form (a,2p,c).
    n, disc, s = 473, 946, 30
    first = next(squares(n))
    principal = Principal(disc, Cost())
    rows = []
    for src in sources(disc, first, 11, Cost()):
        g = inverse_root(disc, s, src.form, src.root)
        half, _ = principal.at(src.index // 2, Cost())
        raw, _ = compose(disc, BinaryForm(-g.prev_q, g.p, g.q), half, Cost())
        ep = adjacent(disc, s, raw, Cost())
        cert = landing(n, disc, s, src, principal, Cost())
        assert ep == cert.endpoint == (21, 22, -22) and center(n, disc, s, ep, Cost()) == 11
        matrix = lift_matrix(disc, g, Form(21, 22, 22), cert.lift, Cost())
        rows.append((raw, cert.lift, matrix, check_landing(n, disc, s, src, 11, cert, Cost()),
                     check_landing(n, disc, s, src, 12, cert, Cost())))
    assert rows == [((-45, -1, 21), (61, 2, 21), (5, 2, 3, 1), (0, 4, 11), (0, 4, 11)),
                    ((150, -64, 21), (1261, 41, 21), (103, 41, 98, 39), None, (6, 6, 11))]

    # A proper symmetry downstream of a unit cannot certify a Serial return.
    n, disc, s = 77, 154, 12
    src = next(src for src in sources(disc, next(squares(n)), 13, Cost()) if src.index == 8)
    form = inverse_root(disc, s, src.form, src.root)
    lift = Lift()
    hits = []
    for c in range(1, 8):
        following = advance(s, form)
        if following.p == form.p:
            hits.append((c, key(form.q)))
        if c < 7:
            lift = lift.times(disc, Lift(form.p, 1, form.q), Cost())
        form = following
    ep = BinaryForm(-3, 11, 11)
    assert hits == [(3, 1), (7, 11)] and center(n, disc, s, ep, Cost()) == 11
    assert lift == (3847, 310, 3)
    assert lift_matrix(disc, inverse_root(disc, s, src.form, src.root),
                       Form(3, 11, 11), lift, Cost()) == (2419, 310, 1943, 249)
    assert check_landing(n, disc, s, src, 13, Certificate(ep, lift), Cost()) is None

    # Gower–Wagstaff Tables 1–2, checked from the paper's proper F₁₈.
    n = disc = 22117019
    s = isqrt(disc)
    src = next(sources(disc, next(squares(n)), 8, Cost()))
    cost = Cost()
    cert = landing(n, disc, s, src, Principal(disc, cost), cost)
    assert (src.index, cert.endpoint) == (18, (518, 4451, -4451))
    assert check_landing(n, disc, s, src, 8, cert, cost) == (0, 8, 4451)
    assert cost.digits == 7 and cost.half_advances == 8 and cost.reductions == 1


def census(limit):
    totals = {t: Counter() for t in BUDGETS}
    comparison = []
    for n, first in cohort(limit):
        n, first = probe(n, first)
        rows = audit_sources(n, first, totals)
        scan_calls = []
        for t, total in totals.items():
            baseline, jump = Cost(), Cost()
            actual = shared(n, first, t, baseline)
            chosen, certified = with_composition(n, first, t, jump)
            timely = [r for r in rows if r.factor > 1 and r.d + r.c <= t]
            assert actual == next(iter(timely), None)
            assert (chosen in timely) if timely else (chosen is None)
            if actual:
                given = Cost()
                assert supplied(n, first, t, actual.d, given) == actual
                assert given.advances + given.checks == actual.d + actual.c
                total['given'] += given.advances + given.checks
                total['walk'] += chosen.d + chosen.c
                total['wins'] += 1
                total['later'] += actual.d > 0
                total['passed_proper'] += any(1 < r.factor and r.d < actual.d for r in rows)
                total['winning_shared'] += baseline.advances + baseline.checks
                total['certified'] += certified
            calls = baseline.advances + baseline.checks
            scan_calls.append(calls)
            total['inputs'] += 1
            total['sources'] += len(rows)
            total['exhausted_sources'] += sum(r.c == 0 for r in rows)
            total['shared'] += calls
            total['scan_inits'] += baseline.initializers
            total.update({k: getattr(jump, k) for k in EVENTS})
            total['peak_lift_bits'] = max(total['peak_lift_bits'], jump.peak_lift_bits)
            # Each named event (including nested ones) costs one. Nonuniform weights
            # can instead be applied to the published counts.
            total['cheaper'] += sum(getattr(jump, k) for k in EVENTS) < calls + baseline.initializers
        source_text = ','.join(f'{r.d}:{r.c}:{r.factor}' for r in rows)
        comparison.append(f'{n} {first.index} {source_text} ' + ','.join(map(str, scan_calls)))
    return totals, comparison


def trace(n, budget):
    if n < 3 or n % 2 == 0 or not composite_squarefree(n) or budget < 1:
        raise SystemExit('trace needs an odd squarefree composite and a positive budget')
    disc = radicand(n)
    s = isqrt(disc)
    first = next(squares(n), None)
    if first is None or first.root == 1 or first.index >= 2 * cutoff(disc) + 2:
        raise SystemExit('this input has no first square with an available forward probe')
    n, first = probe(n, first)
    print(f'N={n} D={disc} s={s} handoff=F{first.index} T={budget}')
    principal = Principal(disc, Cost())
    for src in sources(disc, first, budget, Cost()):
        hit = reverse(n, src)
        cert = landing(n, disc, s, src, principal, Cost())
        checked = check_landing(n, disc, s, src, budget, cert, Cost()) if cert else None
        print(f'F{src.index} d={src.d} checks={hit.checks} divisor={hit.divisor} '
              f'certificate={cert} verified={checked}')
    baseline, jump = Cost(), Cost()
    first_win = shared(n, first, budget, baseline)
    chosen, certified = with_composition(n, first, budget, jump)
    print(f'Shared scan {first_win}, {baseline.advances} advances, {baseline.checks} checks')
    if first_win:
        given = Cost()
        assert supplied(n, first, budget, first_win.d, given) == first_win
        print(f'Supplied d={first_win.d}: {given.advances + given.checks} calls to verify, '
              f'{first_win.d + first_win.c} ticks to execute')
    print(f'Composition {chosen}, certificate accepted={certified}, {jump}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=20000)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--lean', action='store_true', help='cross-check each census row with Serial')
    mode.add_argument('--trace', type=int, nargs=2, metavar=('N', 'T'), help='show one input and deadline')
    args = parser.parse_args()
    controls()
    if args.trace:
        trace(*args.trace)
        return
    if args.limit < 3:
        parser.error('limit must be at least 3')
    totals, rows = census(args.limit)
    if args.lean:
        formal = Path(__file__).resolve().parent / 'formal'
        run = subprocess.run(['lake', 'env', 'lean', '--run', 'RouteCensus.lean', str(args.limit)],
                             cwd=formal, stdout=subprocess.PIPE, text=True)
        if run.returncode:
            raise SystemExit(run.stdout or f'Lean exited with status {run.returncode}')
        actual = run.stdout.splitlines()
        if actual != rows:
            mismatch = next((i for i, (x, y) in enumerate(zip(actual, rows)) if x != y),
                            min(len(actual), len(rows)))
            raise ValueError(f'row {mismatch}: Lean {actual[mismatch:mismatch+1]}, '
                             f'Python {rows[mismatch:mismatch+1]}')
        print(f"Serial agrees on {len(rows)} inputs, {totals[max(BUDGETS)]['sources']} sources, "
              f"their first hits and all {len(rows) * len(BUDGETS)} scan results.")
    print('T inputs wins later passed_proper shared winning_shared scan_inits given=execute '
          'certified jump_execute cheaper exhausted_sources missed_lifts')
    for t, v in totals.items():
        print(t, *(v[k] for k in ('inputs', 'wins', 'later', 'passed_proper', 'shared',
                                  'winning_shared', 'scan_inits', 'given', 'certified', 'walk',
                                  'cheaper', 'exhausted_sources', 'missed_lifts')))
    print('T ' + ' '.join(vars(Cost())))
    for t, v in totals.items():
        print(t, *(v[k] for k in vars(Cost())))


if __name__ == '__main__':
    main()
