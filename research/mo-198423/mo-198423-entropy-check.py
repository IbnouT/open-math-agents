"""Rigorous entropy lower bounds for Kashyap's matrix inequality in dimension three."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb

SCALE = 1 << 38
TERMS = 16


def log_interval(y):
    """Enclose log(y) * SCALE for rational 1 <= y <= 2 by integer endpoints."""
    t = (y - 1) / (y + 1)
    partial = 2 * sum(t ** (2*k+1) / (2*k+1) for k in range(TERMS))
    tail = 2 * t ** (2*TERMS+1) / ((2*TERMS+1) * (1-t*t))
    return int(partial*SCALE), -(-(partial+tail)*SCALE // 1)


def factorial_logs(n):
    lower, upper = [0], [0]
    l2, u2 = log_interval(Fraction(2))
    for x in range(1, n+1):
        shift = x.bit_length()-1
        l, u = log_interval(Fraction(x, 1 << shift))
        lower.append(lower[-1] + shift*l2 + l)
        upper.append(upper[-1] + shift*u2 + u)
    return lower, upper


def bounds(n, m, logs):
    lo, hi = logs
    def log_choose(b, a):
        return lo[b]-hi[a]-hi[b-a], hi[b]-lo[a]-lo[b-a]
    den = comb(n, m)
    g_lo, g_hi = [], []
    for b in range(n+1):
        low = high = 0
        for a in range(max(0, m+b-n), min(m, b)+1):
            mass = comb(b, a)*comb(n-b, m-a)
            l, u = log_choose(b, a)
            low += mass*l
            high += mass*u
        g_lo.append(low // den)
        g_hi.append(-(-high // den))
    return log_choose(n, m)[0], g_lo, g_hi


def types(n):
    # Every capacity is a pair sum of one even and one odd permutation weight.
    # Translate the two triples oppositely until the minimum of the first is zero.
    for i in range(n//2+1):
        for j in range(i, n-i+1):
            left = n-i-j
            for x in range(left//3+1):
                for y in range(x, (left-x)//2+1):
                    yield (0, i, j), (x, y, left-x-y)


def verify(n, logs):
    cases = perm = 0
    least = None
    margins = [bounds(n, m, logs) for m in range(1, n//2+1)]
    for u, v in types(n):
        cells = tuple(a+b for a in u for b in v)
        if all(b in (0,n) for b in cells):
            perm += len(margins)
            continue  # exactly N times one permutation, equality by substitution
        # The midpoint of the allowed interval, rounded either way, suffices
        # in the certified range. Each choice is a genuine decomposition.
        splits = []
        for delta in sorted({v[0]//2, (v[0]+1)//2}):
            splits.append(tuple(a+delta for a in u)+tuple(b-delta for b in v))
        for m, (h, low, high) in enumerate(margins, 1):
            base = 3*h+sum(low[b]-high[n-b] for b in cells)
            cert = max(base - sum(high[c] for c in cs)
                       + max(high[c]+low[n-c] for c in cs) for cs in splits)
            if cert <= 0:
                raise ValueError(f'missing certificate at n={n}, m={m}, u={u}, v={v}')
            least = cert if least is None else min(least, cert)
            cases += 1
    return cases, perm, least


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('last', nargs='?', type=int, default=40)
    args = cli.parse_args()
    if args.last < 2:
        cli.error('use an upper margin of at least 2')
    logs = factorial_logs(args.last)
    total = equal = 0
    smallest = None
    for n in range(2, args.last+1):
        count, eq, bound = verify(n, logs)
        total += count
        equal += eq
        if bound is not None:
            smallest = bound if smallest is None else min(smallest, bound)
        if n % 10 == 0 or n == args.last:
            print(f'N <= {n}: {total} strict certificates, {equal} equality cases, '
                  f'smallest strict log bound >= {smallest}/{SCALE}', flush=True)
