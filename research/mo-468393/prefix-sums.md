# Prefix sums of symmetric polynomials

Working proof for [MathOverflow 468393](https://mathoverflow.net/questions/468393), listed on [Left To Solve](https://lefttosolve.com/p/mo-468393). The source fixes a positive integer n. All statements here are about that mathematical problem over the rationals.

Let V(n,r) be the symmetric homogeneous polynomials of degree r in n variables. The operator Ψ takes f, substitutes the successive prefix sums of its inputs, then sums over all n! orders of those inputs.

## Odd degrees

For n≥2 and r=3+2h, append a zero to the n arguments of f. Denote the resulting n+1 numbers by z, their mean by u, and put

$$
f(z_1,\ldots,z_n)=\left(\sum_{i=0}^n(z_i-u)^3\right)\left(\sum_{i=0}^n(z_i-u)^2\right)^h,\qquad z_0=0.
$$

This is a symmetric homogeneous polynomial. At an input with one 1 and n zeros among the augmented coordinates the cubic sum is n(n−1)/(n+1)² and the quadratic sum is n/(n+1), so f is nonzero. Reversing the increments sends the augmented multiset of prefix sums to its reflection about half the total sum. Every centered coordinate changes sign up to permutation. The two orders therefore contribute opposite values, giving Ψf=0. This proves failure of injectivity for every n≥2 and every odd r≥3.

For n=1 the operator is the identity. In degree zero it multiplies by n!, and in degree one it multiplies by n!(n+1)/2.

## Two variables

For even r let Dg(x,y)=g(x,−y), an involution on V(2,r). Let R act on arguments by (x,y)↦(x−y,x). Symmetry and even homogeneity give

$$
D\Psi f=f\circ R+f\circ R^{-1}.
$$

Since R³=−I, the pullback U by R satisfies U³=I in even degree. Thus A=U+U⁻¹ satisfies A²=A+2I and its inverse is (A−I)/2. This proves bijectivity for every even degree in two variables.

The absolute determinant is exactly the source's predicted 2 to the power ⌊r/6⌋+1. The eigenvalues of A are 2 and −1. The first eigenspace is the space fixed by R and by swapping x,y. Over the complex numbers R has eigenvalues exp(±iπ/3); swapping conjugates R to its inverse. Choose eigen-coordinates z,w interchanged by the swap. In degree r=2h, the R-fixed monomials z^j w^(r−j) have j−h divisible by 3. The swap has one fixed monomial, at j=h, and pairs all others. The simultaneous fixed space therefore has dimension 1+⌊h/3⌋. D has determinant of absolute value one. The companion TwoVariables.lean proves the injectivity and the explicit inverse on all symmetric functions invariant under simultaneous negation. Its inverse uses only rational linear substitutions and linear combinations, so it preserves homogeneous polynomials of each even degree. The file passed Lean 4.33.1 with Mathlib.

## Removing one variable

Write E for setting the last variable to zero. Define

$$
(D_n f)(y)=f(y,0)+\sum_{i=1}^{n-1}f(y,y_i).
$$

Then E Ψ_n = Ψ_{n−1} D_n. Indeed, insert a labeled zero increment into an order of the other n−1 increments. Each of its n possible positions duplicates one of the prefix sums, including the initial zero.

In the monomial symmetric basis m_λ (each distinct assignment of its parts appears once), the length-preserving term of D_n m_λ is (n+ℓ(λ))m_λ if ℓ(λ)<n. The remaining terms merge two positive parts. This follows by separating monomials using both copies of the duplicated variable from those using at most one. In particular D_n and E are both onto. Invertibility at n implies invertibility at n−1. For n>r both E and D_n are isomorphisms. Under the monomial bases,

$$
\det\Psi_n=\det\Psi_{n-1}\prod_{\lambda\vdash r}(n+\ell(\lambda)),\qquad n>r.
$$

Thus, for each r≥1, the single test n=r decides the conjectured even-degree bijectivity for every n. One can reduce the test by two more variables.

## Two steps that always work in even degree

Suppose n≥2 and r=n+s with s=0 or 1. The kernels of E and D_n each have dimension one because exactly one partition of r has length n. The kernel of E is spanned by g equal to the product of all n variables when s=0, or that product times their sum when s=1. Let

$$
f=\sum_{\substack{\lambda\vdash r\\\ell(\lambda)\le n}}c_{\ell(\lambda)}m_\lambda,\qquad c_l=(-1)^{n-l}\frac{(r-l)!(n+l-1)!}{(r-n)!(2n-1)!}.
$$

Its length-n coefficient is 1. The coefficient of every length-l monomial in D_n f is (n+l)c_l+(r−l)c_{l+1}: for an exponent part b, there are b−1 ordered splits into two positive parts. These contributions sum to r−l. Thus D_n f=0. The insertion identity now gives Ψ_n f=Cg, with C=n! f(1,2,…,n)/g(1,…,1).

The exact scalars, with B_k the Bernoulli numbers, are

$$
C=\begin{cases}2n!B_n & r=n,\\2(2n+1)n!B_{n+1} & r=n+1.\end{cases}
$$

Here is the coefficient calculation. Put A(t)=((e^t−1)/t)^n and K=(2n+s)!/(s!(2n−1)!n). The beta integral for c_l and the generating series for monomials of prescribed length give

$$
f(1,\ldots,n)=\frac{(2n+s)!}{s!(2n-1)!}[z^{n+s}]\int_0^1x^{n-1}(1-x)^s\prod_{i=1}^n\frac{x-1+iz}{1-iz}\,dx.
$$

Here i in the product is the integer index. Expanding the numerator by unsigned Stirling numbers of the first kind and the denominator by Stirling numbers of the second kind gives

$$
f(1,\ldots,n)=K\sum_{h=0}^n(-1)^h{n+1\brack h+1}(s+h)!\,[t^{s+h}]A(t).
$$

Indeed the numerator coefficient of z^(n−h) is {n+1 bracket h+1}(x−1)^h, the remaining coefficient of the reciprocal denominator is {n+s+h brace n}, and the integral contributes (−1)^h(n−1)!(s+h)!/(n+s+h)!. Use the exponential generating function of the second-kind numbers to obtain the displayed expression.

The first-kind generating function gives {n+1 bracket h+1}h!=n![z^n](−log(1−z))^h/(1−z). Taylor expansion turns the sum into

$$
Kn!\,[z^n]\frac{A^{(s)}(\log(1-z))}{1-z}.
$$

Upon substituting u=−log(1−z) in the formal residue, the coefficient becomes the residue of A^(s)(−u)/(1−e^(−u))^(n+1) du. Set H=u/(1−e^(−u)). For s=0 this residue is [u^n]H. For s=1 it is [u^(n+1)]n(H−e^(−u)H²)=[u^(n+1)]nuH'. Thus f(1,…,n) is 2B_n or 2n(2n+1)B_(n+1), respectively, using that the coefficients of H in degrees d≥2 are B_d/d!. This proves the scalar formulas.

Both scalars are nonzero in even degree by Euler's formula for the even Bernoulli numbers. By the insertion identity, D_n and E identify the induced quotient map with Ψ_{n−1}. Thus Ψ_n is invertible exactly when Ψ_{n−1} is invertible in both of these steps. Combining with the preceding section, for **every even r≥4**, the operator is invertible in every positive number of variables **if and only if it is invertible at n=r−2**. This proves the whole degree-four case from the two-variable argument. The degree-two case follows directly from that argument and stability.

## Exact computations and remaining question

The accompanying standard-library Python program computes integer coefficients. For prescribed source powers λ and labeled target powers μ, process the last prefix first. At each step choose its source exponent a among the distinct remaining exponents and the last target exponent b among the remaining labeled positions. Of the free factors and the a new factors, choose b to supply this variable. All remaining factors can use any earlier position. Repeat. This gives the recurrence in the script and accounts for every term with its multinomial coefficient. A separate direct multinomial expansion checks the recurrence on every matrix entry in two small examples.

For even r from 2 to 16, the determinants at n=r modulo the prime 1000003 are respectively 2, 871046, 100528, 654512, 926730, 309490, 356321, 574520. A nonzero residue proves an integer determinant is nonzero. The variable reduction makes each computation apply to all positive n. Run the script with argument 16 to reproduce these checks. It also independently evaluates the two Bernoulli formulas for every n from 2 to 31, including the zeros in odd degrees.

A [further two-dimensional calculation](primitive-block.md) lowers the required variable count from r−2 to r−3 for every even degree r≥6. The general even-degree question still requires a proof of nonvanishing in unbounded degree. These are mathematical arguments with reproducible calculations. The pending site disproof in PR 117518 uses n=0 and answers a parenthesization error in Lean; the source assumes n≥1.

The [three-dimensional calculation](primitive-three.md) lowers the required number of variables to $r-4$ for every even $r\ge6$.
