# The next variable in the prefix-sum problem

Let $\Psi_n$ be the sum over all orders of the increments in [the source question](https://mathoverflow.net/questions/468393). Write $E$ for specializing the last output variable to zero and $D_n$ for the input operation of inserting zero or duplicating a variable and summing. The [preceding note](prefix-sums.md) proves $E\Psi_n=\Psi_{n-1}D_n$ and proves both vertical maps are onto.

**Theorem.** For even $n\ge2$ in degree $r=n+2$, the map $\Psi_n:\ker D_n\to\ker E$ is an isomorphism. In particular, for each even $r\ge6$, invertibility for every positive number of variables is equivalent to invertibility for $r-3$ variables. The case of arbitrary even degree remains open.

## A basis valid in all degrees

Write $m_\lambda$ for the monomial symmetric function of a partition. Suppose $r\ge n$ and freely specify coefficients $b_\nu$ for the partitions $\nu$ of $r$ of length $n$. For a partition $\lambda$ of length $l\le n$, draw its parts as separate strips of unit squares. Choose $n-l$ of the $r-l$ internal edges uniformly as additional cuts. Sort the resulting lengths to obtain $\nu$. Write $\mathbb E_\lambda b_\nu$ for the average. Define
$$
c_l=(-1)^{n-l}\frac{(r-l)!(n+l-1)!}{(r-n)!(2n-1)!},
\qquad f_b=\sum_\lambda c_{\ell(\lambda)}\,\mathbb E_\lambda b_\nu\,m_\lambda .
$$
This gives all of $\ker D_n$, uniquely. Indeed, in the coefficient of $m_\lambda$ in $D_n f$, there are $n+l$ copies of its own coefficient and one copy of each coefficient obtained by cutting a part at a specified internal edge. Each edge counts separately, even when two cuts give the same sorted partition. There are $r-l$ edges. Choosing one first and the others uniformly gives the same law of the final cuts. The relation $(n+l)c_l+(r-l)c_{l+1}=0$ proves the assertion, including uniqueness by descending length.

For $r=n+2$ only two internal edges survive the cuts. Use two inputs $T$ and $A$. For $T$ take $b_\nu=1$. For $A$ take $b_\nu=1$ when the two surviving edges are adjacent, and zero otherwise. These are independent at length $n$ and span the input kernel. For $\lambda$ the adjacency numerator is $u_\lambda=\sum_i(\lambda_i-2)_+$ and its denominator is $\binom{r-l}{2}$. The output kernel is the product of all variables times an arbitrary symmetric quadratic. Evaluation at $1^n$ and at $(1^{n-1},2)$ gives independent functionals there: after removing the coordinate product, the determinant for the basis $p_1^2,p_2$ is $n(n-1)$.

## The matrix

Divide the two output evaluations by $n!$. With input rows $T,A$, the resulting matrix is
$$
B_{n+2}
\begin{pmatrix}
 n(n+1)^2(2n+1)&2(n+1)(2n+1)(n^2+3n+3)\\
 n(3n^2+3n+2)&2(3n^3+9n^2+11n+3)
\end{pmatrix}.
$$
Its determinant is $-2n(n+1)(n+3)(2n+1)B_{n+2}^2$. Euler's formula gives $B_{n+2}\ne0$ because $n+2$ is even. The insertion identity identifies the map on the quotients with $\Psi_{n-1}$. Combining this determinant with the two one-dimensional steps and stability in the preceding note proves the theorem.

## Derivation of the four entries

Set $r=n+2$, $G_m=\prod_{i=1}^m(x-1+iz)/(1-iz)$ and $J_m(b,d)=[z^d]\int_0^1x^{b-1}G_m\,dx$. Here $i$ in the product is an integer index. On the uniform input, the successive sums are $1,\ldots,n$. When a single increment equals 2, the successive sums form $\{1,\ldots,n+1\}$ with one of $1,\ldots,n$ omitted, each with probability $1/n$. Write $U_f=f(1,\ldots,n)$ and $V_f$ for the sum of $f$ over deletion of each of the $n+1$ knots in $1,\ldots,n+1$. The normalized output evaluations are $U_f,(V_f-U_f)/n$.

For $T$, use the coefficient formula for $c_l$ and the ordinary beta integral. The uniform evaluation is
$$
H[z^r]\int_0^1x^{n-1}(1-x)^2G_n\,dx,\qquad H=n(2n+1)(2n+2).
$$
For $A$, dividing $c_l$ by $\binom{r-l}{2}$ leaves $(-1)^{n-l}(n-l)!(n+l-1)!/(2n-1)!$. To mark $u_\lambda$, add $h x(iz)^3/(1-iz)^2$ to factor $i$ of $G_m$ and differentiate the product at $h=0$. Call the result $G_m^*$. The uniform evaluation is $2n[z^r]\int_0^1 x^{n-1}G_n^*\,dx$. With $B(x)=-x(x-1)(x-2)$ and $s_m=m(m+1)/2$, partial fractions give
$$
G_m^*=\big(m(x^2-2x)-xz s_m\big)G_m+z\,\partial_z G_m+B(x)\,\partial_x G_m .
$$
For example, for $a=iz$ the marked factor divided by the ordinary factor is $xa^3/((1-a)(x-1+a))$. It equals $-ax+x^2-2x-(x-1)^3/(a+x-1)+1/(1-a)$. Summing this relation gives the derivative formula.

Every factor, including its marked version, is affine in $x$ with constant term $-1$. Thus the sum over all single deletions is $(x\partial_x-m)G_m$, and likewise for $G_m^*$. For $V$, apply this operation at $m=n+1$. Under the integral with weight $x^{n-1}W(x)$, integration by parts replaces $W$ by $-(n+m)W-xW'$. The boundary term is zero for $W=(1-x)^2$. For the marked expression with $W=1$, $G_m^*(1,z)$ starts at degree $m+2>r$. For the $B(x)\partial_x$ term there is no endpoint contribution since $B(0)=B(1)=0$.

For clarity let $J_e=J_m(n+e,n+2)$ for $e=0,1,2$, and $L=J_m(n+1,n+1)$. The resulting coefficient rows, to dot against $(J_0,J_1,J_2,L)$, are as follows. For the second column of this table $m=n$, and for the third $m=n+1$.

| Input and common multiplier | Uniform $U$ | All deletions $V$ |
|---|---|---|
| $T$, multiplier $H$ | $(1,-2,1,0)$ | $(-(2n+1),4n+4,-(2n+3),0)$ |
| $A$, multiplier $2n$ | $(3n+2,-5n-3,2n+2,-s_n)$ | $-(2n+1)(3n+2,-5n-5,2n+3,-s_{n+1})$ |

## The four needed integrals

Put $b_*=B_{n+2}/(n+2)$ and leave $K_{m,t}=m![z^m](\log(1-z))^{-t}/(1-z)$ unevaluated. In the formula below, the index $e$ selects the component of the tuple, starting at zero.
$$
\begin{aligned}
J_n(n+e,n+2)
  &= b_*\big(\tbinom n2,-n,1\big)_e-\tbinom{n+1}{2}K_{n,1}-(n+e-1)K_{n,2},\\
J_{n+1}(n+e,n+2)
  &= b_*\big(-\tbinom{n+1}2,n+1,-1\big)_e-K_{n+1,1},\\
J_n(n+1,n+1)&=-K_{n,1},\qquad J_{n+1}(n+1,n+1)=0.
\end{aligned}
$$
Substituting these expressions in the coefficient rows cancels all the $K$ terms and gives the displayed matrix.

To verify the integrals, write $P_m(y)=\prod_{j=1}^m(j-y)=m![z^m](1-z)^{y-1}$. Partial fractions in the original generating variable followed by $y=i(1-x)$ give, for $d\ge b\ge1$,
$$
J_m(b,d)=\frac1{m!}\sum_{i=1}^m(-1)^{m-i}\binom mi i^{d-b}\int_0^i(i-y)^{b-1}P_m(y)\,dy .
$$
The constant polynomial in the partial fraction decomposition contributes zero since $d>0$. Put $v=\log(1-z)$, $k=d-b$ and $F(v)=(e^v-1)^m$. Applying the elementary integral of $e^{vy}(i-y)^{b-1}$ and the binomial theorem turns this into
$$
(b-1)![z^m]\frac{F^{(k)}(v)-\sum_{l=0}^{b-1}v^lF^{(k+l)}(0)/l!}{(1-z)v^b}.
$$
The possible $i=0$ contribution cancels between the two terms. The Taylor subtraction contributes
$-\sum_{t=1}^{d-m}(b-1)_{\underline{t-1}}{d-t\brace m}K_{m,t}$ in the cases used here; $(a)_{\underline j}$ is the falling factorial and the braces are Stirling numbers of the second kind.

For the remaining term expand $F^{(k)}$ as $\sum_j {k\brace j}m_{\underline j}e^{jv}(e^v-1)^{m-j}$. In its coefficient integral put $z=1-e^{-u}$. The term indexed by $j$ becomes
$$
(-1)^{m-j+b}{k\brace j}m_{\underline j}(b-1)![u^{b-1}]
          \frac{e^{-ju}}{(1-e^{-u})^{j+1}} .
$$
For $j=0,1,2$, the last function is respectively $Q,-Q',(Q''+Q')/2$, where $Q=1/(1-e^{-u})$. This follows either by differentiation or by expanding in $e^{-u}$. The coefficients come from $uQ=u/(1-e^{-u})$. Because $B_{n+1}=0$ for even $n\ge2$, only the displayed multiple of $B_{n+2}$ survives in these four integrals. This finishes the calculation.

The [Lean file](BoundaryTwo.lean) checks the final cancellations and determinant identity over the rationals. The coefficient extraction and the connection to the polynomial operator are proved above. The [arithmetic check](check_boundary_two.py) also constructs the two input polynomials from strip cuts and evaluates both independently at all even $n$ through a selected limit.
