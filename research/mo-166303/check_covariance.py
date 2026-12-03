"""Compare the overlap formula with literal enumeration of all binary words."""
from fractions import Fraction
from itertools import product
from math import gcd


def overlap_terms(k, ell, p, q):
    a, b = k * p, ell * q
    cutoff = p + q - gcd(p, q)
    for h in range(cutoff + 1, min(a, b) + 1):
        ways = abs(a - b) + 1 if h == min(a, b) else 2
        value = Fraction(2 ** (h - cutoff) - 1, 2 ** ((k - 1)*p + (ell - 1)*q))
        yield a+b-h, ways*value


def covariance(n, k, ell):
    return sum((max(n - span + 1, 0) * value
                for p in range(1, n//k+1) for q in range(1, n//ell+1)
                for span, value in overlap_terms(k, ell, p, q)), Fraction())


def count(word, k):
    n = len(word)
    return sum(word[i:i+k*p] == word[i:i+p] * k
               for p in range(1, n//k+1) for i in range(n-k*p+1))


def exhaustive(n, exponents):
    totals = dict.fromkeys(exponents, 0)
    products = {(k, ell): 0 for k in exponents for ell in exponents if k <= ell}
    for word in product((0, 1), repeat=n):
        counts = {k: count(word, k) for k in exponents}
        for k in exponents:
            totals[k] += counts[k]
        for k, ell in products:
            products[k, ell] += counts[k] * counts[ell]
    size = 2**n
    return {(k, ell): Fraction(size*s-totals[k]*totals[ell], size**2)
            for (k, ell), s in products.items()}


if __name__ == '__main__':
    total = 0
    for n in range(15):
        entries = exhaustive(n, range(2, 8))
        for (k, ell), value in entries.items():
            assert value == covariance(n, k, ell), (n, k, ell, value)
        total += len(entries)
    print(f'{total} exact entries matched for n = 0 through 14 and exponents 2 through 7.')
    for n in [20, 40, 80, 160]:
        v = sum(max(n-span+1, 0)*x for p in range(1, n//2+1)
                for span, x in overlap_terms(2, 2, p, p))
        print(n, 'variance', round(float(v), 9),
              'error after (10/9)n - 158/27', float(v-Fraction(10*n, 9)+Fraction(158, 27)))
