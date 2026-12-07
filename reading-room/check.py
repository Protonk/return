"""Replay Lenstra's example by reduced forms and by a finite prime-power sum."""

from decimal import Decimal, getcontext
from fractions import Fraction
from math import ceil, floor, isqrt


DELTA = 40919537
SCALE = 10**15


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def chi(n):
    # Quadratic reciprocity gives chi_Delta(n) = (n/5003)(n/8179).
    result = 1
    for p in (5003, 8179):
        symbol = pow(n, (p - 1) // 2, p)
        result *= -1 if symbol == p - 1 else symbol
    return result


def strict_cycles():
    """Enumerate Lenstra's signed reduced forms, then follow rho (§§4–5)."""
    s = isqrt(DELTA)
    forms = set()
    for b in range(1, s + 1, 2):
        product = (DELTA - b*b) // 4
        for factor in range(1, isqrt(product) + 1):
            if product % factor == 0:
                for a in (factor, product // factor):
                    if (2*a - b)**2 < DELTA < (2*a + b)**2:
                        forms.update(((a, b), (-a, b)))

    lengths = []
    while forms:
        start = next(iter(forms))
        a, b = start
        length = 0
        while (a, b) in forms:
            forms.remove((a, b))
            length += 1
            c = (b*b - DELTA) // (4*a)
            # b' is congruent to -b mod 2c and lies just below sqrt(Delta).
            a, b = c, s - (s + b) % (2*abs(c))
        assert (a, b) == start
        lengths.append(length)
    return sorted(lengths)


def sqrt_bounds(x):
    scaled = isqrt(floor(x * SCALE**2))
    return Fraction(scaled, SCALE), Fraction(scaled + 1, SCALE)


def log_bounds(x):
    # Decimal.ln is correctly rounded. Its two neighbours enclose the logarithm.
    value = Decimal(x).ln()
    return Fraction(value.next_minus()), Fraction(value.next_plus())


def b_bounds(limit):
    """Enclose B_K(limit) on p. 358, using zeta_K/zeta = L(s, chi)."""
    root_lo, root_hi = sqrt_bounds(limit)
    log_lo, log_hi = log_bounds(limit)
    low_sum = high_sum = 0
    for p in range(2, limit):
        if not prime(p):
            continue
        log_p_lo, log_p_hi = log_bounds(p)
        power, m, sign = p, 1, chi(p)
        while power < limit:
            lo, hi = sqrt_bounds(power)
            # Unsigned weight = sqrt(T) log(T)/(m p^m) - log(p)/sqrt(p^m).
            low = root_lo * log_lo / (m * power) - log_p_hi / lo
            high = root_hi * log_hi / (m * power) - log_p_lo / hi
            if sign < 0:
                low, high = -high, -low
            if sign:
                low_sum += floor(SCALE * low)
                high_sum += ceil(SCALE * high)
            power, m, sign = power * p, m + 1, sign * chi(p)
    return Fraction(low_sum, SCALE), Fraction(high_sum, SCALE)


def check_residue_bound():
    x = 1800
    root_x, _ = sqrt_bounds(x)
    log_3x, _ = log_bounds(3*x)
    log_ninth, _ = log_bounds(x // 9)
    log_d_lo, log_d_hi = log_bounds(DELTA)
    root_log_d, _ = sqrt_bounds(log_d_lo)
    diff_hi = b_bounds(x)[1] - b_bounds(x // 9)[0]
    assert diff_hi > 0
    f_hi = 3 * diff_hi / (2 * root_x * log_3x)
    # Upper bound from Belabas–Friedman, Theorem 1, in degree two.
    error_hi = Fraction("2.324") * log_d_hi / (root_x * log_3x) * (
        (1 + Fraction("3.88") / log_ninth) * (1 + 2 / root_log_d)**2
        + Fraction("4.26") / (root_x * log_d_lo)
    )
    assert f_hi + error_hi < log_bounds("2.40")[0]
    print(f"X = {x}, f < {ceil(f_hi * 10**6)/10**6:.6f}, "
          f"error < {ceil(error_hi * 10**6)/10**6:.6f}, L(1, chi) < 2.40")


if __name__ == "__main__":
    getcontext().prec = 50
    assert prime(5003) and prime(8179) and 5003 * 8179 == DELTA
    lap = Decimal("10027.06848") - Decimal("14.65578")
    regulator = lap / 6
    print(f"Table 1 distance difference {lap}, strict regulator to printed precision {regulator}")
    lengths = strict_cycles()
    print(f"{sum(lengths)} reduced forms, strict cycle lengths {lengths}")
    assert lengths == [1394, 1394, 1394, 1394, 1422, 1422]
    partial = Fraction(1)
    for p in range(2, 101):
        if prime(p):
            partial *= Fraction(p, p - chi(p))
    root = Decimal(DELTA).sqrt()
    print(f"P_100 = {float(partial):.9f}, 12R/sqrt(Delta) = {12*regulator/root:.9f}, "
          f"18R/(sqrt(Delta) P_100) = "
          f"{18*regulator*partial.denominator/(root*partial.numerator):.9f}")
    check_residue_bound()
