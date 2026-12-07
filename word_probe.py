"""Replay the common-handoff word-read experiment with the ordinary integer walker."""

import argparse
import subprocess
from math import isqrt
from pathlib import Path

from replay import advance, cutoff, radicand, squares
from route_search import Cost, check_source, sources


PARAMETER = int(
    "6069776442182132639820142318757287754907150814427664164733620344358872033219387305453097586212353241814394905835422633940218839992061671928822107428223210343090467121961322083663673843327900519663594485666189791356892258570850025851736219338944"
)
TAILS = [
    (2000323, 13453520), (157349444, 163265317), (376705498, 1764193169),
    (866071838, 2796133141), (3700156934, 4189405177), (150625996, 567170297),
    (4723396436, 4876662781), (671487874, 695570957), (16766414, 27527917),
    (1661864078, 5799175453), (1097780780, 1662331897), (746694370, 952293821),
    (3869507174, 7955373697), (8887251656, 10862460541), (410180714, 700401829),
    (1326535076, 3035118313),
]
TIME = 11


def word(q, width, address):
    return (q >> (width * address)) % (1 << width)


def replay_input(n):
    disc = radicand(n)
    s = isqrt(disc)
    first = next(squares(n))
    assert first.root > 1 and first.index < 2 * cutoff(disc) + 2
    after = advance(s, first.form)
    assert after.p**2 + first.form.q * after.q == disc
    routes = []
    for source in sources(disc, first, TIME, Cost()):
        routes.append((source.index, check_source(n, disc, s, source, TIME, Cost())))
    return first, after, routes


def observations():
    s = 2364 + 36 * 13453520 * PARAMETER * (90 + 414510056 * PARAMETER)
    registers = []
    for i, (k, y) in enumerate(TAILS):
        n, rem = divmod((s * y + k)**2 - 9, y**2)
        assert rem == 0 and n % 4 == 3 and isqrt(n) == s
        first, after, routes = replay_input(n)
        assert (first.index, first.form.p, first.form.q, first.root) == (20, s - 7, 9, 3)
        assert (first.pairs, first.coefficients, after.p) == ((), (), s - 5)
        assert (n.bit_length(), after.q.bit_length()) == (3355, 1678)
        view = (n >> (n.bit_length() - 10), cutoff(n))
        if i == 0:
            common = view
        assert view == common
        assert [r.d for _, r in routes if r] == ([2] if i == 0 else [0])
        registers.append((n, after.q, routes))
    return registers


def separating_addresses(qs, width):
    """Every row except zero needs distance zero. Address j must isolate row zero."""
    size = (max(qs).bit_length() + width - 1) // width
    return [j for j in range(size)
            if all(word(qs[0], width, j) != word(q, width, j) for q in qs[1:])]


def cross_check(rows):
    """Compare full inputs, registers and all timely sources with the compiled Lean replay."""
    program = """import Return.WordProbeWitness
open Return.WordProbe Sixteen
#eval show IO Unit from do
  for pair in tails do
    let n := input pair
    let some a := sample n 20 11 | throw (IO.userError "missing ordinary handoff or probe")
    IO.println s!"{n} {a.row.fresh} {a.row.wins}"
"""
    formal = Path(__file__).resolve().parent / 'formal'
    run = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=program, text=True,
                         cwd=formal, stdout=subprocess.PIPE, check=True)
    expected = [f'{n} {q} {[r.d for _, r in routes if r]}' for n, q, routes in rows]
    if run.stdout.splitlines() != expected:
        raise ValueError('Lean and Python disagree on the input table, fresh registers or timely sources')
    print('Lean agrees on every input, fresh register and timely source set.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='compare all rows with the compiled Lean replay')
    parser.add_argument('--row', type=int, choices=range(len(TAILS)), help='print input, fresh Q and each source')
    parser.add_argument('--width', type=int, default=64)
    parser.add_argument('--address', type=int, help='find all immediate-turn rows matching row zero here')
    args = parser.parse_args()
    if args.width < 1 or (args.address is not None and args.address < 0):
        parser.error('use a positive width and a nonnegative address')

    rows = observations()
    if args.lean:
        cross_check(rows)
    qs = [q for _, q, _ in rows]
    assert not separating_addresses(qs, 2)
    assert [(word(q, 2, 1), word(q, 2, 130)) == (3, 0) for q in qs] == [True] + [False] * 15
    assert qs[0] % 2**256 == qs[1] % 2**256
    assert separating_addresses(qs, 64) == list(range(4, 27))
    assert word(qs[0], 64, 4) == 0x63046e05567035c4
    for n, fresh, wins in [(5592907, 3114, [0]), (5589199, 2702, [2])]:
        _, after, routes = replay_input(n)
        assert after.q == fresh and [r.d for _, r in routes if r] == wins

    print('16 ordinary F20 handoffs, T=11. Timely distances: row 0 {2}, rows 1–15 {0}.')
    print('2-bit addresses: 839 tested. No single address wins. Reads 1 and 130 win.')
    print('64-bit addresses: 0–3 fail, each of 4–26 wins; higher addresses read zero.')
    print('Small pair: fresh Q = 3114 or 2702. All addresses above zero agree at 64 bits.')
    if args.width != 64:
        good = separating_addresses(qs, args.width)
        print(f'Width {args.width}: {len(good)} separating addresses; first = {next(iter(good), None)}.')
    if args.address is not None:
        value = word(qs[0], args.width, args.address)
        conflicts = [i for i in range(1, len(qs)) if word(qs[i], args.width, args.address) == value]
        print(f'Address {args.address}, width {args.width}: row 0 reads {value:#x}; matching rows {conflicts}.')
    if args.row is not None:
        n, q, routes = rows[args.row]
        print(f'row {args.row}, N={n}\nfresh Q={q}')
        for index, result in routes:
            print(f'F{index}: {result or "no proper first hit within the remaining checks"}')


if __name__ == '__main__':
    main()
