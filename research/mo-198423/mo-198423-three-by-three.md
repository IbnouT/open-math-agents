# Kashyap’s binomial matrix inequality for every three-by-three matrix

IbnouT, with mathematical and computational assistance from OpenAI Codex.

**Theorem.** Let $B$ be a nonnegative integer $3\times3$ matrix, let every row and column have sum $N$, and let $0<M<N$. For all nonnegative integer matrices $A\le B$ with row and column sums $M$,
$$
\sum_A\prod_{i,j}\frac{\binom{b_{ij}}{a_{ij}}}{\binom{N-b_{ij}}{M-a_{ij}}}
\ \ge\ \binom NM^{-3}.
$$
This resolves dimension three of Kashyap’s question for every margin and sample size. The entropy and interpolation arguments are proved below. Lean 4.33.1 verified the finite coefficient and integer certificates. An end-to-end Lean formalization remains outstanding. The site asks for every dimension. [Original problem](https://mathoverflow.net/q/198423) · [Left To Solve](https://lefttosolve.com/p/mo-198423)

## 1. A feasible distribution with one hidden count

Write $Z$ for the displayed sum multiplied by $\binom NM^3$. Write $L=\log\binom NM$ and use natural logarithms. Choose an $M$-element subset uniformly from $N$ tickets. For a group of $s$ tickets, let $X_s$ be its selected count and put $g(s)=\mathbb E\log\binom{s}{X_s}$. In particular $g(0)=0$ and $g(N)=L$.

Decompose $B$ as a sum of $N$ permutation matrices. Hall’s theorem allows us to remove one perfect matching at each positive remaining margin. Give each matching a ticket. There are six permutation types, three even and three odd. Write $c_j$ for their multiplicities. Each even-odd pair agrees at exactly one of the nine cells, and those two permutations are the only ones using that cell. We can therefore index the cells by pairs $e=(r,s)$, with $b_e=c_r+c_s$.

The sum $A$ of the selected permutation matrices is feasible. If two vectors of six selected group counts yield the same $A$, their difference is constant on the three even types and the opposite constant on the three odd types. Thus $A$ together with any single count determines all six. Choose any one index $i$.

The joint entropy of the counts on a partition of the tickets into groups of sizes $s_j$ equals $L-\sum_jg(s_j)$ by the multivariate hypergeometric probability formula. Conditional on $A$, the entropy of the six group counts is at most the unconditional entropy $L-g(c_i)-g(N-c_i)$ of count $i$. Consequently
$$
H(A)\ \ge\ -\sum_{j\ne i}g(c_j)+g(N-c_i).
$$

At each row or column vertex $v$, the cell counts have multivariate hypergeometric law $P_v$, and each cell $e$ has hypergeometric marginal $h_e$. The normalized weight of a feasible table in $Z$ equals $\prod_vP_v(A_v)/\prod_e h_e(A_e)$ by cancellation of the binomial coefficients. The log-sum inequality at our table law gives $\log Z\ge H(A)-\sum_vH(P_v)+\sum_eH(h_e)$. Applying the same group entropy formula to each of the six vertices and nine cells gives
$$
\log Z\ \ge\ H(A)-\sum_vH(P_v)+\sum_eH(h_e)\ \ge\
D_i(g):=3g(N)+\sum_e\bigl[g(b_e)-g(N-b_e)\bigr]-\sum_{j\ne i}g(c_j)+g(N-c_i).
$$
The first inequality and the use of vertex marginals are the entropy method in the earlier site notes. The six-type construction supplies the witness needed for the fully populated $3\times3$ case. [Earlier entropy and graph reductions, note 913594](https://lefttosolve.com/api/desk/board?problem=mo-198423)

## 2. The coefficients of the sampling function

Write $\nabla f(t)=f(t)-f(t-1)$. For $2\le r\le N$,
$$
w_r=(-1)^r\nabla^r g(N)\ge0.
$$

To prove this, write $f(t)=\log(t!)$ for integers $t\ge0$. Let $F(T)=f(|T|)$ for subsets of the ticket population. If $U$ is the random sample, then
$$
g(|T|)=F(T)-\mathbb E F(T\cap U)-\mathbb E F(T\setminus U).
$$
Take the mixed difference obtained by deleting any $r$ prescribed tickets at the full population. In the second term the alternating sum cancels unless all $r$ are in $U$, and in the third it cancels unless all lie outside $U$. Define $a_r(t)=0$ for $t<r$ and $a_r(t)=\binom tr(-1)^r\nabla^r f(t)$ otherwise. It follows that
$$
\binom Nr\,w_r=a_r(N)-a_r(M)-a_r(N-M).
$$

It remains to prove $a_r$ superadditive. For $t\ge r$, using $\nabla f(t)=\log t$ and the integral representation of logarithmic differences gives
$$
(-1)^r\nabla^r f(t)=\int_0^1\frac{x^{t-r}(1-x)^{r-1}}{-\log x}\,dx.
$$
For example this follows first at $r=2$ from $\log(t/(t-1))=\int_0^1(x^{t-2}-x^{t-1})/(-\log x)\,dx$, then by taking differences. Substituting $(1-x)/(-\log x)=\int_0^1 x^u\,du$ and integrating the remaining beta integral yields
$$
\frac{a_r(t)}{t}=\frac1{r(r-1)}\int_0^1\prod_{j=1}^{r-1}\frac{t-j}{t-j+u}\,du.
$$
Each factor is nonnegative and nondecreasing in $t$. The ratio, extended by zero at positive $t<r$, is nondecreasing. Since $M$ and $N-M$ are positive, $a_r(M)+a_r(N-M)\le a_r(N)$.

Backward Newton interpolation and $g(0)=0$ now express $g(s)$ as a linear multiple of $s$ plus
$$
\sum_{r=2}^N w_r\left[\binom{N-s}r-\binom Nr\right].
$$
The functional $D_i$ kills the linear function $s$ because $\sum_e b_e=3N$ and $\sum_jc_j=N$.

## 3. A finite certificate for all capacities

Index the six groups by $V=\{0,1,2,3,4,5\}$ with the first three even. Introduce $X_j=(1+z)^{c_j}$ and $X_T=\prod_{j\in T}X_j$. Define
$$
P_i=3+X_V + \sum_{e}\bigl(X_{V\setminus e}-X_e\bigr)
-\sum_{j\ne i}X_{V\setminus\{j\}}+X_{\{i\}},
$$
where $e$ ranges over the nine even-odd pairs. For $r\ge2$, coefficient extraction gives $[z^r]P_i=D_i(s\mapsto\binom{N-s}r-\binom Nr)$. In particular, a decomposition and index for which $P_i$ has nonnegative coefficients suffice for every sample size at once.

Sort the multiplicities within each parity. Transferring the same integer from each even group to each odd group preserves all nine pair sums and $N$. We may therefore write the multiplicities as
$$
(h,h+a,h+b,\ s-h,s-h+c,s-h+d),\qquad
0\le h\le s,\quad 0\le a\le b,\quad 0\le c\le d,
$$
where $s$ is the smallest matrix entry. Sorting only permutes the indices in the symmetric formula for $D_i$.

**If $s\ge4$**, write $s=2t+\epsilon$, $t=2u+\delta$, with $\epsilon,\delta\in\{0,1\}$, $u\ge1$, and use $h=t$, $i=0$. Put $H=(1+z)^u-1-z$. It has nonnegative coefficients. Before the four excesses $a,b,c,d$ are added, the six variables take the forms
$$
(1+z+H)^2(1+z)^{\delta+\epsilon\,\mathbf1_{\{j\ge3\}}}.
$$
At each of the four excess groups, multiply by $1+Y_j$, where $Y_j=(1+z)^{\text{excess}}-1$ has nonnegative coefficients. In each of the four cases $(\delta,\epsilon)$, the polynomial $P_0$ in the independent variables $z,H,Y_1,\ldots,Y_4$ has only nonnegative coefficients. This is a finite integer polynomial identity checked by direct expansion in the accompanying certificate. Substitution proves the result for all parameter sizes in this case.

**If $0\le s\le3$ and some excess is positive**, replace each positive excess $e$ by one in the base exponent and multiply the corresponding $X_j$ by $1+Y_j$, where $Y_j=(1+z)^{e-1}-1$. Each sorted pair of excesses has three possible positivity patterns. Excluding the all-zero pattern gives eight cases per $s$. For every one of these 32 cases there are integers $0\le h\le s$ and $i\in V$ for which $P_i$ has only nonnegative coefficients in the independent variables $z,Y_1,\ldots,Y_4$. The certificate checks the finite list by polynomial multiplication and addition.

**If $s\le3$ and all excesses vanish**, the nine entries all equal $s$. The case $s=0$ cannot have $0<M<N$. For $1\le s\le3$ there are eight pairs $(s,M)$ after using complementation. Here we certify $D_i(g)>0$ directly. With $C=\binom NM$, the integer
$$
G_b=\prod_x\binom bx^{\binom bx\binom{N-b}{M-x}}=\exp(Cg(b))
$$
uses only feasible counts $x$. For at least one $h,i$ in each case,
$$
C^{3C}\,G_s^9\,G_{N-c_i}>G_{N-s}^9\prod_{j\ne i}G_{c_j}.
$$
Complementing the sampled tickets preserves $g$, so this covers the other half of the sample sizes.

The four large cases, 32 small cases, and eight integer comparisons exhaust the parameters. The script constructs the displayed polynomial literally as a sparse polynomial in six variables and checks its coefficients. It uses only Python's standard library. An independent Lean 4.33.1 implementation checks the coefficients by binomial expansion and the integer comparisons by direct exponentiation. All nine certificate theorems passed kernel reduction and report only propositional extensionality in their axiom audit. [Lean certificate](MarginThreeCertificate.lean) Running the second checker separately gives a direct finite cross-check for all margins through 50. [Symbolic certificate](mo-198423-three-by-three-check.py) · [Independent finite-range calculation](mo-198423-entropy-construction.md)

## Consequence for larger sparse matrices

The law constructed above has the vertex marginals prescribed by the earlier entropy argument, and its entropy surplus itself is nonnegative. Thus it can serve as a base case in the entropy-preserving graph expansions of site note 913594. A connected bipartite support graph with cycle rank $E-V+1\le4$ can be reduced by merging parallel edges and suppressing a degree-two vertex while identifying its two neighbors. These reductions preserve positive weighted regularity, and never increase cycle rank. A degree-one component is an isolated edge of weight $N$. Any other terminal simple component has minimum degree at least three and equal numbers $k$ of row and column vertices. Hence $3k\le E\le2k+3$, so $k\le3$. The only terminal simple graph of minimum degree three is then $K_{3,3}$. The theorem supplies a witness there. Reversing the reductions proves Kashyap’s inequality whenever **each support component has cycle rank at most four**, without restricting the dimension or capacities. The previous site result covered cycle rank at most three. [Earlier reductions](https://lefttosolve.com/api/desk/board?problem=mo-198423)
