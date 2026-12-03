"""Exact arithmetic for the prefix-sum operator in the monomial symmetric basis."""
from functools import cache
from itertools import permutations
from fractions import Fraction
from math import comb, factorial
from collections import Counter
import sys


@cache
def parts(total, size, bound):
    if size == 0:
        return [()] if total == 0 else []
    lo = (total + size - 1) // size
    return [(first,) + tail for first in range(lo, min(total, bound) + 1)
            for tail in parts(total - first, size - 1, first)]


@cache
def entry(lam, mu):
    """Coefficient for labeled target powers mu, with distinct source arrangements."""
    if not lam:
        return 1
    free = sum(mu) - sum(lam)
    value = 0
    for a in set(lam):
        left = list(lam)
        left.remove(a)
        for b, copies in Counter(mu).items():
            if b > free + a:
                continue
            right = list(mu)
            right.remove(b)
            value += copies * comb(free + a, b) * entry(tuple(left), tuple(right))
    return value


def direct(lam, mu):
    """Independent expansion using labeled input permutations and prefix multinomials."""
    from math import factorial
    n = len(lam)
    val = 0
    for row in set(permutations(lam)):
        for order in permutations(range(n)):
            target = tuple(mu[j] for j in order)

            @cache
            def expand(i, remaining):
                if i < 0:
                    return int(not any(remaining))
                # Allocate row[i] among the first i+1 increments.
                def split(pos, left, avail, denom):
                    if pos == i+1:
                        if left:
                            return 0
                        return factorial(row[i]) // denom * expand(i-1, tuple(avail))
                    ans = 0
                    for k in range(min(avail[pos], left)+1):
                        avail[pos] -= k
                        ans += split(pos+1, left-k, avail, denom*factorial(k))
                        avail[pos] += k
                    return ans

                return split(0, row[i], list(remaining), 1)
            val += expand(n-1, target)
    return val


def determinant_mod(matrix, prime):
    mat = [[x % prime for x in row] for row in matrix]
    result = 1
    for j, row in enumerate(mat):
        k = next((k for k in range(j, len(mat)) if mat[k][j]), None)
        if k is None:
            return 0
        if j != k:
            mat[k], mat[j] = mat[j], mat[k]
            result = -result
        row = mat[j]
        result = result * row[j] % prime
        inverse = pow(row[j], -1, prime)
        for other in mat[j+1:]:
            ratio = other[j] * inverse % prime
            for col in range(j+1, len(row)):
                other[col] = (other[col] - ratio * row[col]) % prime
    return result % prime


def matrix(n, r):
    basis = parts(r, n, r)
    return [[entry(lam, mu) for lam in basis] for mu in basis]


def check_boundary(n, s, bernoulli):
    # Independent evaluation of f(1,...,n). Record how many variables occur.
    r = n + s
    counts = {(0, 0): 1}
    for value in range(1, n+1):
        following = counts.copy()
        for (degree, length), count in counts.items():
            for exponent in range(1, r-degree+1):
                key = degree+exponent, length+1
                following[key] = following.get(key, 0) + count * value**exponent
        counts = following
    evaluation = sum(Fraction((-1)**(n-l) * factorial(r-l) * factorial(n+l-1),
                              factorial(r-n) * factorial(2*n-1)) * count
                     for (degree, l), count in counts.items() if degree == r)
    factor = 2 if s == 0 else 2*n*(2*n+1)
    assert evaluation == factor * bernoulli[r]


if __name__ == '__main__':
    for n, r in [(2, 5), (3, 4)]:
        basis = parts(r, n, r)
        for lam in basis:
            for mu in basis:
                assert entry(lam, mu) == direct(lam, mu)
    bernoulli = [Fraction(1)]
    for degree in range(1, 33):
        bernoulli.append(-sum(comb(degree+1, k)*b for k, b in enumerate(bernoulli))
                         / (degree+1))
    for n in range(2, 32):
        for s in (0, 1):
            check_boundary(n, s, bernoulli)
    prime = 1000003
    assert all(prime % d for d in range(2, 1001))
    for r in range(2, int(sys.argv[1]) + 1, 2):
        mat = matrix(r, r)
        det = determinant_mod(mat, prime)
        print(f'r={r} n={r} dimension={len(mat)} determinant mod {prime} = {det}', flush=True)
        entry.cache_clear()
