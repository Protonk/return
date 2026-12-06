"""Rebuild the polynomial witnesses in Return/DeadlineData.lean from short traces."""

from itertools import islice
from math import isqrt
from pathlib import Path

from deadline_family_certificate import SEEDS, SIEVE_PRIMES, SIEVE_STEP, family, fit, polynomial
from replay import Form, forward, key


def sample(t, side):
    n, s = family(SEEDS[side], 1 + t)
    assert isqrt(n) == s and n % 4 == 3
    forms = [f for _, f in islice(forward(n), 31)]
    data = {"s": s, "n": n}
    for i, f in enumerate(forms, 1):
        data["f", i] = (f.p, f.q, (s + f.p) // f.q)
    for idx in ((20,), (20, 22))[side]:
        source = forms[idx - 1]
        r = isqrt(source.q)
        assert r * r == source.q
        adjustment, rem = divmod(s - source.p, r)
        p = s - rem
        assert (n - p * p) % r == 0
        f = Form(r, p, (n - p * p) // r)
        data["init", idx] = (r, adjustment, rem)
        for count in range(1, 14):
            b = (s + f.p) // f.q
            next_p = b * f.q - f.p
            data["r", idx, count] = (f.p, f.q, b)
            if next_p == f.p:
                divisor = key(f.q)
                assert 1 < divisor < n and n % divisor == 0
                data["hit", idx] = (divisor, n // divisor)
                break
            assert (n - next_p * next_p) % f.q == 0
            f = Form(f.q, next_p, (n - next_p * next_p) // f.q)
    return data


def interpolate(values):
    """Use the supplied fitter in its original variable t = k - 1."""
    coeffs = polynomial(fit(tuple(values))).all_coeffs()
    assert len(coeffs) <= 5 and all(c >= 0 for c in coeffs)
    return [int(c) for c in reversed(coeffs)] if any(coeffs) else []


def modulus(poly):
    for m in SIEVE_PRIMES:
        if SIEVE_STEP % m == 0 and all(x*x % m != poly[0] % m for x in range(m)):
            return m
    raise ValueError(f"no modular nonsquare witness for {poly}")


def lean_data():
    sides = [[sample(j, side) for j in range(5)] for side in range(2)]

    def coeffs(side, field):
        vals = [v[field] for v in sides[side]]
        if isinstance(vals[0], tuple):
            return [interpolate(component) for component in zip(*vals)]
        return interpolate(vals)

    def row(values):
        return "⟨" + ", ".join(map(str, values)) + "⟩"

    def rows(values):
        return "[\n  " + ",\n  ".join(values) + "]"

    out = ["import Return.CertificateSteps", "", "/-! Coefficients ascend in degree in t = k - 1.",
           "The deadline game substitutes t = 101343j. Regenerate with deadline_witnesses.py. -/",
           "namespace Return.DeadlineFamily", "open Certificate", "",
           "inductive Side where", "  | first | second", "  deriving DecidableEq, Repr", "",
           "structure Row where", "  p : Poly", "  q : Poly", "  quotient : Poly",
           "  deriving Inhabited", "", f"def Raw.sqrtPoly : Poly := {coeffs(0, 's')}",
           "", "def Raw.inputPoly : Side → Poly"]
    names = (".first", ".second")
    out.extend(f"  | {name} => {coeffs(side, 'n')}" for side, name in enumerate(names))
    out.extend(["", "def Raw.outward : Side → List Row"])
    for side, name in enumerate(names):
        out.append(f"  | {name} => " + rows(row(coeffs(side, ("f", i))) for i in range(1, 32)))
    out.extend(["", "/-- Modulus at each even source, zero for an actual square. -/",
                "def moduli : Side → List Nat"])
    for side, name in enumerate(names):
        mods = [0 if i == 20 or (side == 1 and i == 22) else modulus(coeffs(side, ("f", i))[1])
                for i in range(2, 31, 2)]
        out.append(f"  | {name} => {mods}")
    out.extend(["", "inductive Attempt where", "  | first20 | second20 | second22",
                "  deriving DecidableEq, Repr", "",
                "def Attempt.side : Attempt → Side", "  | .first20 => .first", "  | _ => .second", "",
                "def Attempt.index : Attempt → Nat", "  | .second22 => 22", "  | _ => 20", "",
                "structure Inverse where", "  root : Poly", "  quotient : Poly", "  remainder : Poly", "",
                "structure Factor where", "  divisor : Poly", "  cofactor : Poly", "  halve : Bool", ""])
    attempts = ((".first20", 0, 20, 11), (".second20", 1, 20, 12), (".second22", 1, 22, 9))
    for definition, type_name in (("inverse", "Inverse"), ("backward", "List Row"), ("factor", "Factor")):
        out.append(f"def Raw.{definition} : Attempt → {type_name}")
        for name, side, idx, checks in attempts:
            if definition == "inverse":
                val = row(coeffs(side, ("init", idx)))
            elif definition == "backward":
                val = rows(row(coeffs(side, ("r", idx, check))) for check in range(1, checks + 1))
            else:
                even = sides[side][0]["r", idx, checks][1] % 2 == 0
                val = row(coeffs(side, ("hit", idx)) + [str(even).lower()])
            out.append(f"  | {name} => {val}")
        out.append("")
    out.extend([f"def onGrid := Poly.dilate {SIEVE_STEP}",
                "private def gridRow (r : Row) : Row := ⟨onGrid r.p, onGrid r.q, onGrid r.quotient⟩",
                "def sqrtPoly := onGrid Raw.sqrtPoly", "def inputPoly (h : Side) := onGrid (Raw.inputPoly h)",
                "def outward (h : Side) := (Raw.outward h).map gridRow",
                "def inverse (a : Attempt) : Inverse :=",
                "  let x := Raw.inverse a", "  ⟨onGrid x.root, onGrid x.quotient, onGrid x.remainder⟩",
                "def backward (a : Attempt) := (Raw.backward a).map gridRow",
                "def factor (a : Attempt) : Factor :=",
                "  let f := Raw.factor a", "  ⟨onGrid f.divisor, onGrid f.cofactor, f.halve⟩",
                "", "end Return.DeadlineFamily", ""])
    return "\n".join(out)


if __name__ == "__main__":
    dest = Path(__file__).resolve().parent / "formal/Return/DeadlineData.lean"
    dest.write_text(lean_data())
