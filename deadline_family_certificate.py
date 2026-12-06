"""Exact polynomial certificate for the SQUFOF deadline family. Requires Python and SymPy.

Run `python deadline_family_certificate.py 101` to check the polynomial
certificate and construct the two completions of the binary prefix 101.
The walker and the cost model are those of Protonk/return at e638ffa.

Write k = 1 + t. Recurrences and inequalities hold for all t >= 0. The square
exclusions and equality of the public cutoffs use t divisible by SIEVE_STEP.
Small integer traces propose polynomial expressions. Every expression used by
the certificate is then checked by identities and inequalities in Z[t].
"""

from functools import lru_cache
from itertools import islice
from math import isqrt

import sympy as sp

T = 44_439_404_489_847_360
L = 38_033_375_576_910_728
SIEVE_PRIMES = (3, 11, 37, 83)
SIEVE_STEP = 101_343
# (original input, numerator and denominator of the convergent before F20)
SEEDS = ((5_592_907, 11_500_705_157_134, 4_863_015_689),
         (5_589_199, 31_806_121_603, 13_453_520))
t = sp.Symbol("t")


def check(ok, description):
    if not ok:
        raise ValueError(description)


def polynomial(expr):
    return sp.Poly(expr, t, domain=sp.ZZ)


def identity(expr, description):
    check(polynomial(expr).is_zero, description)


def nonnegative(expr, description):
    check(all(c >= 0 for c in polynomial(expr).all_coeffs()), description)


def positive(expr, description):
    nonnegative(expr - 1, description)


def floor_certificate(numerator, denominator, quotient):
    positive(denominator, "nonpositive denominator")
    nonnegative(numerator - quotient * denominator, "quotient too large")
    positive((quotient + 1) * denominator - numerator, "quotient too small")


def nonsquare_on_progression(expr):
    value = int(polynomial(expr).eval(0))
    covered = any(value % p not in {x*x % p for x in range(p)} for p in SIEVE_PRIMES)
    check(covered, "missing modular nonsquare witness")


def family(seed, k):
    n, a, b = seed
    shift = T * (90*k + L*k*k)
    check(T % b == 0, "shift denominator")
    return n + shift*shift + 2*a*(T//b)*(90*k + L*k*k), 2364 + shift


def forward(n):
    s = isqrt(n)
    previous_q, p, q = 1, s, n - s*s
    while True:
        quotient = (s + p) // q
        yield previous_q, p, q, quotient
        new_p = quotient * q - p
        previous_q, p, q = q, new_p, previous_q + quotient * (p - new_p)


def reverse(n, p, root, expected):
    s = isqrt(n)
    p = s - (s - p) % root
    q = (n - p*p) // root
    trace = []
    for _ in range(expected):
        quotient = (s + p) // q
        trace.append((p, q, quotient))
        new_p = quotient*q - p
        if new_p == p:
            break
        p, q = new_p, (n - new_p*new_p) // q
    check(len(trace) == expected, "short sample reversal")
    return trace


@lru_cache(maxsize=None)
def fit(values):
    """Candidate through samples at t=0,1,2,3,4, subsequently verified."""
    return polynomial(sp.interpolate(list(enumerate(values)), t)).as_expr()


def fit_rows(traces):
    return [[fit(tuple(column)) for column in zip(*rows)] for rows in zip(*traces)]


def parity(expr):
    poly = polynomial(expr)
    constant = int(poly.eval(0))
    check(all(c % 2 == 0 for c in polynomial(expr - constant).all_coeffs()), "variable parity")
    return constant % 2


def certify_reversal(n, s, form, root, samples, index, checks):
    prev_q, p, q, _ = form
    positive(root, "square root must be positive")
    nonnegative(s - p, "ineligible middle coefficient")
    identity(q - root**2, "not a square")
    identity(prev_q*q + p*p - n, "invalid arrival")
    adjusted = fit(tuple((ss - fs[index-1][1]) // isqrt(fs[index-1][2]) for _, ss, fs in samples))
    floor_certificate(s-p, root, adjusted)
    traces = [reverse(nn, fs[index-1][1], isqrt(fs[index-1][2]), checks) for nn, _, fs in samples]
    steps = fit_rows(traces)
    start_p, start_q, _ = steps[0]
    identity(start_p - (p + adjusted*root), "inverse-root middle register")
    identity(root*start_q + start_p**2 - n, "inverse-root completion")
    for visit, (p, q, quotient) in enumerate(steps):
        nonnegative(p, "negative reverse middle register")
        floor_certificate(s+p, q, quotient)
        following = quotient*q - p
        if visit + 1 == checks:
            identity(following-p, "missing symmetry")
            break
        difference = polynomial(following-p)
        sign = 1 if difference.eval(0) > 0 else -1
        positive(sign*difference.as_expr(), "premature symmetry")
        next_p, next_q, _ = steps[visit+1]
        identity(next_p-following, "reverse advance")
        identity(q*next_q + next_p**2 - n, "reverse completion")
    divisor = q if parity(q) else polynomial(q/2).as_expr()
    cofactor, remainder = polynomial(n).div(polynomial(divisor))
    check(remainder.is_zero and cofactor.to_field().clear_denoms()[0] == 1, "proper divisor guard")
    positive(divisor-1, "unit return")
    positive(n-divisor, "improper return")


def certify_input(i, n, s):
    seed = SEEDS[i]
    positive(n - s**2, "lower square-root bound")
    positive((s+1)**2 - n, "upper square-root bound")
    positive(s, "positive square root")
    chk = polynomial(n-3)
    check(all(c % 4 == 0 for c in chk.all_coeffs()), "initialization branch")
    nonnegative(64*n - 30**4, "forward allowance to F30")
    samples = []
    for k in range(1, 6):
        nn, ss = family(seed, k)
        samples.append((nn, ss, list(islice(forward(nn), 31))))
    forms = fit_rows([fs for _, _, fs in samples])
    prev_q, p, q, _ = forms[0]
    identity(prev_q-1, "initial previous Q")
    identity(p-s, "initial middle coefficient")
    identity(q - n + s*s, "initial Q")
    if i == 0:
        positive(q-s, "opening bit on first input")
    else:
        nonnegative(s-q, "opening bit on second input")
    for index, (prev_q, p, q, quotient) in enumerate(forms, 1):
        nonnegative(p, "negative forward middle register")
        floor_certificate(s+p, q, quotient)
        identity(prev_q*q + p*p - n, "forward invariant")
        if index < 20:
            positive(q**4 - 64*n, "queue or literal list may acquire an entry")
        if index <= 30 and index % 2 == 0 and index != 20 and (i, index) != (1, 22):
            nonsquare_on_progression(q)
        if index < len(forms):
            new_prev, new_p, new_q, _ = forms[index]
            identity(new_prev-q, "previous Q update")
            identity(new_p - quotient*q + p, "middle register update")
            identity(new_q - prev_q - quotient*(p-new_p), "signed Q update")
    identity(forms[19][1] - (s-7), "public F20 query")
    certify_reversal(n, s, forms[19], 3, samples, 20, (11, 12)[i])
    if i == 1:
        certify_reversal(n, s, forms[21], 45+L*(1+t), samples, 22, 9)


def fill_prefix(word):
    """Construct a pair with exactly 3h+360 appended bits for an h-bit prefix.

    Pad short prefixes with d=max(10-h,0) zeroes to fix the public leadingTen.
    Let Y be the left endpoint of the padded cylinder, W its width, x=Y^(1/4).
    Then x>=2^90 and W/x^3 > 2^(90-d) >= 2^81. On our progression the
    square root is a*j^2+b*j+c, with a+b<2^144 and c<2^111.
    Take the last j with s(j)<=x^2. Since j<=x/sqrt(a), its next gap is
    at most 2*sqrt(a)*x+a+b < 2^74*x. Both inputs at j+1 are above Y
    and below (x^2+2^75*x)^2 < Y+2^77*x^3 < Y+W.
    The search below uses integer comparisons for that same construction.
    """
    if not word.startswith("1") or set(word) - {"0", "1"}:
        raise ValueError("use a nonempty binary prefix beginning with 1")
    m = SIEVE_STEP
    a = T*L*m*m
    b = T*m*(90 + 2*L)
    c = 2364 + T*(90 + L)
    check(a + b < 2**144 and c < 2**111, "prefix gap constants")
    identity(family(SEEDS[0], 1+m*t)[1] - (a*t*t + b*t + c), "square-root progression")
    h = len(word)
    extra = 3*h + 360
    left = int(word, 2) << extra
    width = 1 << (extra - max(10-h, 0))
    limit = isqrt(left)

    def square_root(j):
        return (a*j + b)*j + c

    lo, hi = 0, 1
    while square_root(hi) <= limit:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if square_root(mid) <= limit:
            lo = mid
        else:
            hi = mid
    check(square_root(lo) <= limit < square_root(hi), "grid point")
    k = 1 + m*hi
    inputs = [family(seed, k)[0] for seed in SEEDS]
    for n in inputs:
        check(left <= n < left + width and n.bit_length() == h+extra, "prefix interval")
        check(isqrt(n) == square_root(hi), "square root of completion")
    check(len({n >> (n.bit_length()-10) for n in inputs}) == 1, "leadingTen of completions")
    check(len({isqrt(isqrt(64*n)) for n in inputs}) == 1, "cutoff of completions")
    return k, inputs


def main(word):
    check(SIEVE_STEP == sp.prod(SIEVE_PRIMES), "sieve step")
    inputs = [family(seed, 1+t) for seed in SEEDS]
    identity(inputs[0][1]-inputs[1][1], "public square roots")
    s = inputs[0][1]
    # 8*s < 8*sqrt(N) < 8*s+8. Excluding each interior integer square
    # gives both inputs the same cutoff floor(sqrt(8*sqrt(N))).
    for j in range(1, 8):
        nonsquare_on_progression(8*s+j)
    for i, (n, s) in enumerate(inputs):
        certify_input(i, n, s)
    print(f"Verified for k = 1 modulo {SIEVE_STEP}, k >= 1.")
    print("Both first squares are F20 = (s-7, 9), with empty records and equal cutoffs.")
    print("Reversal checks: 11 at F20 on A; 12 at F20 and 9 at F22 on B.")
    print("Through F30 the only eligible squares are those three.")
    k, inputs = fill_prefix(word)
    print(f"Prefix {word}: k={k}. Both completions have {inputs[0].bit_length()} bits.")
    for n in inputs:
        print(n)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Check the SQUFOF lift and complete a prefix.")
    parser.add_argument("prefix", nargs="?", default="101")
    main(parser.parse_args().prefix)
