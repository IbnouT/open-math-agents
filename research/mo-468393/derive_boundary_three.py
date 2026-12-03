"""Exact symbolic calculation in the excess-three proof. Requires SymPy."""
from collections import defaultdict
from functools import cache
from math import comb

import sympy as S
from sympy.functions.combinatorial.numbers import stirling

n, x, y, a, j, w = S.symbols('n x y a j w')
B = {i: (S.Symbol('B'+str(i)) if i % 2 else 0) for i in range(-8, 12)}
b, d = B[1], B[3]


@cache
def bernoulli_coefficient(order, offset):
    # (n+offset-1)! times the relevant coefficient of w^order/(1-w)^(order+1).
    return sum(stirling(order, i, kind=1, signed=True) * (-1)**i * B[offset+i]
               / (n+offset+i) for i in range(order+1)) / S.factorial(order)


@cache
def exponential_coefficient(order, removed, shift, offset):
    # w=exp(-u). Extract the normalized coefficient at index n+offset-1.
    power = order+1-removed
    rational = w**(order+shift) / (1-w)**power
    result = 0
    for p in range(power, 0, -1):
        c = S.cancel(rational*(1-w)**p).subs(w, 1)
        result += c*bernoulli_coefficient(p-1, offset)
        rational = S.cancel(rational-c*w**(p-1)/(1-w)**p)
    for term in S.Add.make_args(S.expand(rational)):
        c, exponent = term.as_coeff_exponent(w)
        if c and exponent:
            assert exponent in [-1, 1]
            result += c*((-1)**(offset % 2) if exponent == 1 else 1)
    return result


@cache
def integral(grid_offset, offset, k, removed=0, shift=0, log_power=0):
    # The exponent on (i-y) is n+offset-1 and that on i is k.
    m = n+grid_offset
    result = 0
    for h in range(k+1):
        sign = (-1)**((grid_offset-h+log_power+offset) % 2)
        result += (sign * stirling(k,h,kind=2) * S.ff(m,h)
                   * exponential_coefficient(h, removed, shift, offset-log_power))
    result *= S.ff(n+offset-1, log_power) / S.ff(m,removed)

    # Taylor terms. K_q,e stands for (m-2)! [v^m] v^q log(1-v)^e/(1-v)^2.
    for ell in range(1, offset+k-grid_offset+1):
        gap = offset+k-ell-grid_offset
        assert 0 <= gap <= 3
        near_diagonal = [1, m*(m+1)/2, S.ff(m+2,3)/6 + S.ff(m+2,4)/8,
                         S.ff(m+3,4)/24 + S.ff(m+3,5)/12 + S.ff(m+3,6)/48][gap]
        for q in range(shift+2):
            K = S.Symbol(f'K_{removed+q}_{log_power-ell}')
            result -= (S.ff(n+offset-1,ell-1)*near_diagonal*S.ff(m-removed,2-removed)
                       * comb(shift+1,q)*(-1)**q*K)
    return result


def weight_terms(mark, grid_count, weight):
    degree = n+3
    if mark == 0:
        return [(3,S.Integer(1),weight)]
    quotient = S.Poly(S.div(x*a**(mark+1),(1-a)*(x-1+a),a)[0],a)
    beta = S.expand(x-1+(1-x)**(mark+1))
    constant = (weight*(degree+grid_count*quotient.nth(0))
                -(n-1)*weight*S.cancel(beta/x)-S.diff(weight*beta,x))
    return [(3,S.Integer(1),constant)] + [(3-i,S.Integer(i),weight*quotient.nth(i))
                                          for i in range(1,mark)]


def grid_evaluation(offset, mark):
    m = n+offset
    weight = (1-x)**(3-mark)
    if offset:
        weight = S.expand(-(n+m)*weight-x*S.diff(weight,x))
    moments = [1,m*(m+1)/2,m*(m+1)*(2*m+1)/6]
    total = 0
    for index,(degree,i,poly) in enumerate(weight_terms(mark,m,weight)):
        moment = moments[int(i)] if index else 1
        total += moment*sum(c*integral(offset,bx,degree-bx)
                            for (bx,),c in S.Poly(poly,x).terms())
    prefactor = S.prod(2*n+i for i in range(4-mark))/S.factorial(3-mark)
    return S.factor(prefactor*total)


def adjacent_deletions(weight):
    # Sum the adjacent-pair omission ratio with weight(j), as a combination
    # of P_m, its derivative, and three endpoint quotients.
    m = n+2
    pieces = defaultdict(lambda: 0)
    pieces[0,'plain'] = S.summation(weight,(j,1,m-2))
    for power,first,second in [(1,-1,-1),(2,1,-1)]:
        shifted = weight.subs(j,j-1)
        numerator = first*weight+second*shifted
        quotient, remainder = S.div(numerator,j-y,j)
        pieces[power,'plain'] += S.summation(quotient,(j,1,m))
        pieces[power,'derivative'] -= remainder
        pieces[power,'penultimate'] -= first*weight.subs(j,m-1)
        pieces[power,'last'] -= first*weight.subs(j,m)+second*shifted.subs(j,m)
        pieces[power,'first'] -= second*shifted.subs(j,1)
    return pieces


def third_evaluation():
    m = n+2
    weights = [1, m*(m+1)/2-j-(j+1), m*(m+1)*(2*m+1)/6-j**2-(j+1)**2]
    representations = dict(plain=(0,0,0), derivative=(0,0,1), last=(1,0,0),
                           first=(1,-1,0), penultimate=(2,0,0))
    terms = defaultdict(lambda: 0)
    for idx,(degree,_,poly) in enumerate(weight_terms(3,n,S.Integer(1))):
        for (bx,),cx in S.Poly(poly,x).terms():
            for (power,kind),py in adjacent_deletions(S.sympify(weights[idx])).items():
                removed,shift,log_power = representations[kind]
                if kind == 'penultimate':
                    py *= m-y
                for (ell,),cy in S.Poly(py,y).terms():
                    for v in range(ell+1):
                        # Expand y^ell = (i-(i-y))^ell.
                        key = bx+power+v, degree-bx+ell-v, removed,shift,log_power
                        terms[key] += cx*cy*comb(ell,v)*(-1)**v
    raw = 2*sum(S.factor(val)*integral(2,*key) for key,val in terms.items() if S.factor(val))
    coefficients = {v:S.factor(S.diff(raw,v)) for v in raw.free_symbols-{n}}
    assert S.factor(raw.subs({v:0 for v in coefficients})) == 0
    # Eliminate n under [v^(n+2)] with v*d/dv-2. Treat L=log(1-v) by the chain rule.
    v,L = S.symbols('v L')
    remainder = 0
    for term,coeff in coefficients.items():
        if str(term).startswith('K_'):
            _,q,e = str(term).split('_')
            kernel = v**int(q)*L**int(e)/(1-v)**2
            horner = 0
            for c in S.Poly(coeff,n).all_coeffs():
                horner = S.factor(v*(S.diff(horner,v)-S.diff(horner,L)/(1-v))-2*horner+c*kernel)
            remainder += horner
        else:
            assert coeff == 0 or term in {b,d}
    assert S.factor(remainder) == 0
    return coefficients[b]*b+coefficients[d]*d


def verify():
    first = S.Matrix([[grid_evaluation(0,h) for h in (0,2,3)]])
    second = S.Matrix([[(grid_evaluation(1,h)-first[i])/n for i,h in enumerate((0,2,3))]])
    gram = (S.Matrix([[3,-1],[(6*n+18)/n,-(2*n+2)/n]]).inv()*24
            * first.col_join(second)).applyfunc(S.factor)
    assert gram.free_symbols <= {n,b,d}
    assert S.factor(gram[0,1]-gram[1,0]) == 0
    third = third_evaluation()
    entry = S.factor((24*n*third-(9*n+54)*gram[0,2]-(-3*n+6)*gram[1,2])/12)
    assert S.factor(entry-8*n*((8*n+7)*b+(4*n-19)*d)) == 0
    gram = gram.col_join(S.Matrix([[gram[0,2],gram[1,2],entry]]))
    det = 256*d*n**3*(n+1)*(2*n+1)**2*(2*n+3)/3 * (n*b+(n+4)*d) * (
        (2*n+1)*(n+1)*b+(n+4)*(n+5)*d)
    assert S.factor(gram.det()-det) == 0
    print("Both evaluation rows, the consecutive-deletion formula, and the determinant verified.")


if __name__ == '__main__':
    verify()
