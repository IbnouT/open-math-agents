"""Finite polynomial certificates for Kashyap's inequality at dimension three."""
from collections import defaultdict
from itertools import combinations, product
from math import comb, prod

# Exponents of z, H, and four separate variables marking excess group sizes.
ZERO = (0, 0, 0, 0, 0, 0)
ONE = {ZERO: 1}
UNIT = [{tuple(int(i == j) for i in range(6)): 1} for j in range(6)]
EXTRAS = (1, 2, 4, 5)


def add(polys):
    out = defaultdict(int)
    for coefficient, poly in polys:
        for key, value in poly.items():
            out[key] += coefficient*value
    return {key: value for key, value in out.items() if value}


def mul(a, b):
    out = defaultdict(int)
    for left, x in a.items():
        for right, y in b.items():
            key = tuple(l+r for l, r in zip(left, right))
            out[key] += x*y
    return dict(out)


def mult(polys):
    value = ONE
    for p in polys:
        value = mul(value, p)
    return value


def sign_certificate(variables, omitted):
    # Coefficients in degrees q >= 2 are the required binomial combination.
    def mon(indices):
        return mult(variables[j] for j in indices)
    vertices = set(range(6))
    terms = [(3, ONE), (1, mon(vertices)), (1, variables[omitted])]
    for left, right in product(range(3), range(3, 6)):
        pair = {left, right}
        terms.extend([(1, mon(vertices-pair)), (-1, mon(pair))])
    for j in vertices-{omitted}:
        terms.append((-1, mon(vertices-{j})))
    return all(v >= 0 for v in add(terms).values())


Z1 = add([(1, ONE), (1, UNIT[0])])
ZH1 = add([(1, Z1), (1, UNIT[1])])


def large_cases():
    total = 0
    for d, e in product(range(2), repeat=2):
        # t = 2u+d, u>=1. H=(1+z)^u-1-z has nonnegative coefficients.
        bases = [mult([ZH1, ZH1]+[Z1]*(d+e*(i>=3))) for i in range(6)]
        for k, j in enumerate(EXTRAS):
            bases[j] = mul(bases[j], add([(1, ONE), (1, UNIT[2+k])]))
        assert sign_certificate(bases, 0), (d,e)
        total += 1
    return total


def small_cases():
    total = 0
    for r in range(4):
        for even, odd in product(((0,0), (0,1), (1,1)), repeat=2):
            flags = even+odd
            if not any(flags):
                continue
            def proves(h, i):
                sizes = [h, h+even[0], h+even[1], r-h, r-h+odd[0], r-h+odd[1]]
                bases = [mult([Z1]*a) for a in sizes]
                for k, j in enumerate(EXTRAS):
                    if flags[k]:
                        bases[j] = mul(bases[j], add([(1, ONE), (1, UNIT[2+k])]))
                return sign_certificate(bases, i)
            assert any(proves(h, i) for h in range(r+1) for i in range(6)), (r,flags)
            total += 1
    return total


def uniform_exceptions():
    # G[b] = exp(C*g(b)); all powers in this comparison are integers.
    total = 0
    for b in range(1,4):
        n = 3*b
        for m in range(1, n//2+1):
            C = comb(n,m)
            G = [prod(comb(s,a)**(comb(s,a)*comb(n-s,m-a))
                      for a in range(max(0,s+m-n), min(s,m)+1)) for s in range(n+1)]
            def proves(h, i):
                cs = [h]*3 + [b-h]*3
                lhs = C**(3*C) * G[b]**9 * G[n-cs[i]]
                rhs = G[n-b]**9 * prod(G[c] for j,c in enumerate(cs) if j!=i)
                return lhs > rhs
            assert any(proves(h,i) for h in range(b+1) for i in range(6)), (b,m)
            total += 1
    return total


if __name__ == '__main__':
    print('Large-minimum polynomial certificates:',large_cases(),flush=True)
    print('Small-minimum polynomial certificates:',small_cases(),flush=True)
    print('Uniform exceptions, integer comparisons:',uniform_exceptions(),flush=True)
