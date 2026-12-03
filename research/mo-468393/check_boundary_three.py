"""Check the excess-three formulas directly from monomials of the primitive inputs."""
from fractions import Fraction
from math import comb, factorial
import sys


def evaluate(grid, n):
    degree = n + 3

    def table():
        return [[0] * (n + 1) for _ in range(degree + 1)]

    counts, pairs, triples = table(), table(), table()
    counts[0][0] = 1
    for used, point in enumerate(grid):
        for length in range(used + 1, 0, -1):
            plain = earlier_pairs = earlier_triples = 0
            tail3 = tail4 = marked3 = marked4 = 0
            for d in range(length, degree + 1):
                plain = point * (plain + counts[d-1][length-1])
                earlier_pairs = point * (earlier_pairs + pairs[d-1][length-1])
                earlier_triples = point * (earlier_triples + triples[d-1][length-1])
                # A power j on this variable has (j-2)_+ pairs or (j-3)_+ triples.
                tail3 = point * tail3 + (point**3 * counts[d-3][length-1] if d >= 3 else 0)
                tail4 = point * tail4 + (point**4 * counts[d-4][length-1] if d >= 4 else 0)
                marked3 = point * marked3 + tail3
                marked4 = point * marked4 + tail4
                counts[d][length] += plain
                pairs[d][length] += earlier_pairs + marked3
                triples[d][length] += earlier_triples + marked4

    def lift(length, excess):
        return Fraction((-1)**(n-length) * factorial(n+excess-length) * factorial(n+length-1),
                        factorial(excess) * factorial(2*n-1))

    return tuple(sum(lift(l, s) * data[degree][l] for l in range(1, n+1))
                 for s, data in [(3, counts), (1, pairs), (0, triples)])


def with_one_increment(n, increment):
    rows = []
    for pos in range(n if increment != 1 else 1):
        grid = [j + (increment-1 if j > pos else 0) for j in range(1, n+1)]
        rows.append(evaluate(grid, n))
    return tuple(sum(col) / len(rows) for col in zip(*rows))


def verify(limit):
    bernoulli = [Fraction(1)]
    for k in range(1, limit+4):
        bernoulli.append(-sum(comb(k+1,j)*b for j,b in enumerate(bernoulli)) / (k+1))
    for n in range(3, limit+1, 2):
        b, d = bernoulli[n+1], bernoulli[n+3]
        u, v, w = (with_one_increment(n, i) for i in [1, 2, 3])
        common = n*(n+1)*(2*n+1)
        expected = (common*(2*n+3)*(n*(2*n+1)*b+(n+1)*(n+2)*d)/9,
                    common*(n*(2*n+1)*b+(n*n+2*n+2)*d),
                    2*n*(2*n+1)*(2*n*(n+1)*b+(n*n+n+3)*d)/3)
        assert u == expected, n
        reduced = ((n+1)*(n+2), 6*(n+1), 6)
        factor = -2*n*(2*n+1)*(2*n+3)*d/3
        assert all(n*n*y - 2*(n*n+3*n+3)*x == factor*z
                   for x,y,z in zip(u,v,reduced)), n
        gram_tt = 4*common*(2*n+3)*((2*n+1)*(2*n+3)*b+(n+2)*(2*n+5)*d)/9
        gram_ta = 4*common*(2*n+3)*((2*n+1)*b+(n+2)*d)
        gram_tc = 8*common*(2*n+3)*(2*b+d)/3
        gram_aa = 12*common*((6*n+3)*b+(3*n+2)*d)
        gram_ac = 24*n*(2*n+1)*((2*n+2)*b+(n-1)*d)
        gram_cc = 8*n*((8*n+7)*b+(4*n-19)*d)
        gram = [(gram_tt,gram_ta,gram_tc), (gram_ta,gram_aa,gram_ac), (gram_tc,gram_ac,gram_cc)]
        for row,weights in [(u,(3*n,-n,0)), (v,(6*n+18,-2*n-2,0)), (w,(9*n+54,-3*n+6,12))]:
            assert tuple(sum(c*k for c,k in zip(col,weights))/(24*n) for col in zip(*gram)) == row, n
        minor = u[0]*v[1]-u[1]*v[0]
        assert minor, n
        # Unique surviving candidate with coefficient 1 on the triples input.
        t = (u[1]*v[2]-u[2]*v[1])/minor
        a = (u[2]*v[0]-u[0]*v[2])/minor
        leading = (t*w[0] + a*w[1] + w[2])/12
        assert leading, n
        if n <= 9:
            for step in [-1, 4]:
                sample = with_one_increment(n, step)
                assert t*sample[0]+a*sample[1]+sample[2] == leading*step*(step-1)**2*(step-2)
        print(f"n={n}   coefficient={leading}", flush=True)


if __name__ == '__main__':
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 23)
