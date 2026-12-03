# The three-dimensional kernel in the symmetric prefix-sum problem

Consider the [positive-variable question on MathOverflow](https://mathoverflow.net/questions/468393), also [listed on Left To Solve](https://lefttosolve.com/p/mo-468393). The operator $\Psi_n$ sums a symmetric polynomial evaluated on successive prefix sums over all orders of its $n$ inputs. Let $E$ set the last output variable to zero. Let $D_n$ insert zero or duplicate one input variable and sum over these $n$ operations. The [insertion identity](prefix-sums.md) is $E\Psi_n=\Psi_{n-1}D_n$. Both vertical maps are onto.

**Theorem.** For every odd $n\ge3$ and $r=n+3$, the restriction $\Psi_n:\ker D_n\to\ker E$ in homogeneous degree $r$ is an isomorphism. Consequently, for each even $r\ge6$, bijectivity for all positive numbers of variables is equivalent to bijectivity at the single value $n=r-4$. This uses the [preceding two-dimensional theorem](primitive-block.md). The conjecture in unbounded even degree remains open.

## The determinant

Use the primitive lift from the preceding theorem. For a partition $\lambda$ of length $l$, put $u_h(\lambda)=\sum_i(\lambda_i-h)_+$ and
$$
c_l(s)=(-1)^{n-l}\frac{(n+s-l)!(n+l-1)!}{s!(2n-1)!}.
$$
In the monomial symmetric basis, the coefficients of three inputs $T,A,C$ are $c_l(3),c_l(1)u_2,c_l(0)u_3$, respectively. Indeed, retain three uniformly chosen internal edges of the strips of $\lambda$. A specified consecutive pair survives with probability $6/((r-l)(r-l-1))$, and a specified consecutive triple survives with probability $6/((r-l)(r-l-1)(r-l-2))$. Thus these are the primitive lifts of the constant, consecutive-pair count and consecutive-triple count. On the full-length types $(4,1,\ldots),(3,2,1,\ldots),(2,2,2,1,\ldots)$ their coefficient vectors are $(1,1,1),(2,1,0),(1,0,0)$. They form a basis.

Equip homogeneous polynomials with the Fischer form $\langle x^\alpha,x^\beta\rangle=\mathbf1_{\alpha=\beta}\prod_i\alpha_i!$. Write $P=\Psi_n/n!$. On symmetric polynomials $P$ is self-adjoint. Indeed, substitution by a matrix has adjoint substitution by its transpose, by the multinomial theorem. The prefix matrix and its transpose are conjugate by coordinate reversal. Permutation averaging on both sides of the substitution eliminates this reversal. Set $G_{ij}=\langle Pi,j\rangle$ for $i,j\in\{T,A,C\}$. Each $Pi$ is supported on the three full-length types by the insertion identity. Pairing with the three lifts detects every such output, since the top coefficient vectors are independent and all Fischer weights are positive.

Put $b=B_{n+1}$ and $d=B_{n+3}$. The six upper-triangular entries of $G$ are
$$
\begin{aligned}
G_{TT}&=\tfrac49 n(n+1)(2n+1)(2n+3)\big((2n+1)(2n+3)b+(n+2)(2n+5)d\big),\\
G_{TA}&=4n(n+1)(2n+1)(2n+3)\big((2n+1)b+(n+2)d\big),\\
G_{TC}&=\tfrac83n(n+1)(2n+1)(2n+3)(2b+d),\\
G_{AA}&=12n(n+1)(2n+1)\big((6n+3)b+(3n+2)d\big),\\
G_{AC}&=24n(2n+1)\big((2n+2)b+(n-1)d\big),\\
G_{CC}&=8n\big((8n+7)b+(4n-19)d\big).
\end{aligned}
$$
Consequently
$$
\det G=\tfrac{256}{3}d\,n^3(n+1)(2n+1)^2(2n+3)
\big(nb+(n+4)d\big)
\big((2n+1)(n+1)b+(n+4)(n+5)d\big).
$$
For $n=3,5$, substitute $B_4=-1/30$, $B_6=1/42$, $B_8=-1/30$. For $n\ge7$, Euler's formula gives opposite signs for $b,d$ and
$$
|d/b|=\frac{(n+3)(n+2)}{4\pi^2}\frac{\zeta(n+3)}{\zeta(n+1)}>2 .
$$
Indeed $4\pi^2<40$, $\zeta(n+3)>1$ and $\zeta(n+1)\le\zeta(4)<1+1/16+\int_2^\infty x^{-4}dx<9/8$. The ratios $n/(n+4)$ and $(2n+1)(n+1)/((n+4)(n+5))$ are both below 2. Neither factor can vanish. This proves the theorem once the entries have been derived.

## Evaluations at one exceptional increment

Let $R_t$ denote evaluation of the three outputs at $(t,1,\ldots,1)$. With rows of $G$ indexed by $T,A,C$, elementary counting on the three full-length types gives
$$
24n R_1=(3n,-n,0)G,\quad
24n R_2=(6n+18,-2n-2,0)G,\quad
24n R_3=(9n+54,-3n+6,12)G.
$$
For instance the coefficient of a given labeled monomial with exponents $e_i$ in the Fischer representative is $\sum_i t^{e_i}/(n\prod_i e_i!)$. The first two equations determine five of the six symmetric entries. Only the $C$ component of $R_3$ is needed. Its formula is
$$
(R_3)_C=4(2n^4+15n^3+43n^2+50n+19)b+
2(2n^4+15n^3+49n^2+41n-32)d.
$$

Here are finite symbolic rules to derive the evaluations. An [executable version](derive_boundary_three.py) checks the rational operations with $n$ indeterminate. For a grid $S$ of successive sums put
$$
F_S(x,z)=\prod_{i\in S}\frac{x-1+iz}{1-iz}.
$$
For input of mark $h=0,2,3$ (respectively $T,A,C$), take the coefficient of $z^{n+3}$ in the integral with weight $H_h x^{n-1}(1-x)^{3-h}$, where $H_h=(2n+3-h)!/((2n-1)!(3-h)!)$. For $h=0$ the integrand factor is $F_S$. For $h>0$ replace in turn one factor by $x(iz)^{h+1}/(1-iz)^2$ and sum the products. Expanding the factors by support length and applying the beta integral gives precisely the three monomial coefficients above.

For $h>0$, let $q(a)$ be the polynomial quotient of $x a^{h+1}$ by $(1-a)(x-1+a)$ and $\beta=x-1+(1-x)^{h+1}$. Partial fractions replace the marked factor sum by
$$
\left(z\partial_z+\beta\partial_x+\sum_{i\in S}q(iz)\right)F_S .
$$
Integrate the $\partial_x$ term by parts, using $\beta(0)=\beta(1)=0$. For $R_1$ use $S=\{1,\ldots,n\}$. For $R_2$ take all single deletions from $\{1,\ldots,n+1\}$, subtract $R_1$ and divide by $n$. As in the two-dimensional calculation, the summed deletion replaces a weight $W$ in $x^{n-1}W$ by $-(n+|S|)W-xW'$. For $h=3$, where $W(1)\ne0$, the marked product at $x=1$ starts in degree $|S|+3>n+3$.

For the last component of $R_3$ set $m=n+2$ and delete $j,j+1$ for $1\le j\le m-2$. These are the possible positions of the exceptional increment. The coefficients of $q$ carry weights $1,\sum_{i=1}^m i-j-(j+1),\sum_{i=1}^m i^2-j^2-(j+1)^2$ for its constant (including the derivative terms), linear and quadratic contributions, respectively. The constant part of $\sum_{i\in S}q(iz)$ uses $|S|=n$.

Let $P_m(y)=\prod_{i=1}^m(i-y)$. For the full grid, partial fractions in $z$ and $y=i(1-x)$ give the following term for the coefficient of $z^D$ with weight $x^{p-1}$,
$$
\frac1{m!}\sum_{i=1}^m(-1)^{m-i}\binom mi i^{D-p}
\int_0^i(i-y)^{p-1}P_m(y)\,dy .
$$
Deleting $j,j+1$ multiplies the integrand by
$$
1-(i-y)\left(\frac1{j-y}+\frac1{j+1-y}\right)
 +(i-y)^2\left(\frac1{j-y}-\frac1{j+1-y}\right).
$$
This is the ratio $(j-i)(j+1-i)/((j-y)(j+1-y))$. After multiplication by $P_m$ the expression is polynomial and assigns zero to the two deleted indices. Sum over $j$ with the corresponding weight. Divide each weight polynomial in $j$ by $j-y$, and use $\sum_{j=1}^m1/(j-y)=-P'_m/P_m$. Only $P_m,P'_m$ and $P_m/(k-y)$ for $k=1,m-1,m$ remain. The three endpoint quotients equal $P_{m-1}(y-1),(m-y)P_{m-2}(y),P_{m-1}(y)$, respectively. Expand any further powers of $y$ as powers of $i-(i-y)$.

For clarity, the rule used for the resulting integrals follows. Each polynomial term has the form
$$
(m-h)![v^{m-h}](1-v)^{y+\sigma-1}L^t,\qquad L=\log(1-v).
$$
Here $h=0,1,2$ records how many endpoints have been removed, $\sigma=0,-1$ is the shift and $t=0,1$ records differentiation in $y$. Let $k$ be the remaining power of $i$, and $p-1$ the power of $i-y$. Put $F(v)=(e^v-1)^m$. Integration of the exponential and summation over $i$ give
$$
\frac{(m-h)!(p-1)!}{m!}[v^{m-h}](1-v)^{\sigma-1}L^{t-p}
\left(F^{(k)}(L)-\sum_{\ell=0}^{p-1}\frac{L^\ell}{\ell!}F^{(k+\ell)}(0)\right).
$$
To evaluate the first term, expand $F^{(k)}(L)$ in Stirling numbers of the second kind. With $v=1-e^{-u}$ and $w=e^{-u}$, its term of index $j$ uses
$$
(-1)^{m-j+t-p}{k\brace j}m_{\underline j}
[u^{p-t-1}]\frac{w^{j+\sigma}}{(1-w)^{j+1-h}} .
$$
The common prefactor is $(m-h)!(p-1)!/m!$. Partial fractions in $w$ reduce the rational function to $w^a/(1-w)^{a+1}$ for nonnegative $a$ and Laurent monomials. The pole basis equals $\sum_{i=0}^a s(a,i)(-\partial_u)^i(1-e^{-u})^{-1}/a!$, using signed first-kind Stirling numbers. Extract its coefficients from $u/(1-e^{-u})$. For the Taylor terms use $F^{(q)}(0)=m!{q\brace m}$. To reproduce the final cancellation, collect their kernels as $(m-2)![v^m]v^qL^e/(1-v)^2$. At $m=n+2$, a polynomial factor in $n$ acts on each kernel by the same polynomial in $v\partial_v-2$. The sum of the resulting rational functions of $v,L$ is identically zero, as checked in the linked script. These finite operations give the displayed $(R_3)_C$ and Gram entries.

## Verification

[BoundaryThree.lean](BoundaryThree.lean) checks the determinant factorization, the two small dimensions and the nonvanishing implication from the Bernoulli ratio bound. The connection to the prefix-sum operator, the integral derivation and Euler's estimate are given above. [The independent arithmetic check](check_boundary_three.py) builds the three inputs from their monomials, evaluates all three actual grids, and compares all nine entries with the formulas. Run it with argument 59 to check every odd $n$ from 3 through 59.
