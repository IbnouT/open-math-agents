"""Evaluate the two homogeneous inputs by their monomial coefficients."""
from fractions import Fraction
from math import comb, factorial
import sys


def extend(counts, adjacent, value, degree):
    # Each newly occupied variable contributes the power series sum (v*z)^j, j>=1.
    # Marking one adjacent pair contributes sum (j-2)_+ (v*z)^j instead.
    width = len(counts[0])
    later = [[0]*(width+1) for _ in range(degree+1)]
    marked = [[0]*(width+1) for _ in range(degree+1)]
    for length in range(width+1):
        plain_sum = marked_sum = tail = weighted_tail = 0
        for d in range(degree+1):
            if length:
                if d:
                    plain_sum = value*(plain_sum+counts[d-1][length-1])
                    marked_sum = value*(marked_sum+adjacent[d-1][length-1])
                tail = value*tail + (value**3*counts[d-3][length-1] if d>=3 else 0)
                weighted_tail = value*weighted_tail + tail
            later[d][length] = plain_sum + (counts[d][length] if length<width else 0)
            marked[d][length] = marked_sum + weighted_tail + (adjacent[d][length] if length<width else 0)
    return later, marked


def evaluations(n):
    degree = n+2
    counts = [[int(d == 0)] for d in range(degree+1)]
    adjacent = [[0] for _ in range(degree+1)]
    for point in range(1, n+1):
        counts, adjacent = extend(counts, adjacent, point, degree)
    larger_counts, larger_adjacent = extend(counts, adjacent, n+1, degree)

    def row(table, larger, excess):
        # A support of length l in the larger grid survives n+1-l deletions.
        def coeff(l):
            return Fraction((-1)**(n-l)*factorial(n+excess-l)*factorial(n+l-1),
                            factorial(excess)*factorial(2*n-1))
        uniform = sum(coeff(l)*table[degree][l] for l in range(1,n+1))
        omissions = sum(coeff(l)*(n+1-l)*larger[degree][l] for l in range(1,n+1))
        return uniform, (omissions-uniform)/n

    return row(counts, larger_counts, 2), row(adjacent, larger_adjacent, 0)


def verify(limit):
    bernoulli = [Fraction(1)]
    for degree in range(1, limit+3):
        bernoulli.append(-sum(comb(degree+1,k)*b for k,b in enumerate(bernoulli))/(degree+1))
    for n in range(2,limit+1,2):
        b = bernoulli[n+2]
        values = evaluations(n)
        predicted = ((b*n*(n+1)**2*(2*n+1), b*2*(n+1)*(2*n+1)*(n*n+3*n+3)),
                     (b*n*(3*n*n+3*n+2), b*2*(3*n**3+9*n*n+11*n+3)))
        assert values == predicted, (n, values, predicted)
        det = values[0][0]*values[1][1]-values[0][1]*values[1][0]
        assert det == -2*n*(n+1)*(n+3)*(2*n+1)*b*b and det
    print(f"All four entries and the determinant verified for {limit//2} even n through {limit}.")


if __name__ == '__main__':
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 60)
