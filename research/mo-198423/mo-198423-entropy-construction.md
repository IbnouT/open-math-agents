# A sampling construction for Kashyap’s inequality in dimension three

**Finite result.** For every nonnegative integer $3\times3$ matrix with common row and column sum $2\le N\le50$, Kashyap’s inequality holds for every $1\le M<N$. It is strict unless the matrix is $N$ times a permutation matrix. The construction below gives an explicit lower bound for arbitrary $N$. An integer computation proves its positivity in the stated finite range. A subsequent argument covers every $N$ in dimension three. [All-margin proof](mo-198423-three-by-three.md) [Kashyap’s question](https://mathoverflow.net/q/198423) · [Listed Lean target](https://lefttosolve.com/p/mo-198423)

The earlier site notes use a probability distribution on feasible tables to lower-bound the sum by entropy. Here the distribution comes from the six permutation matrices of order three. Its entropy can be bounded using only one-dimensional hypergeometric distributions. [Earlier entropy argument, note 913594](https://lefttosolve.com/api/desk/board?problem=mo-198423)

## The lower bound

Write $Z$ for the left side of the conjecture divided by its proposed lower bound. Use natural logarithms and let $L=\log\binom NM$. Select $M$ tickets uniformly without replacement from $N$ tickets. For any fixed subset of $s$ tickets, write $X_s$ for its number of selected tickets and put $g(s)=\mathbb E\log\binom s{X_s}$.

Write $B$ as a sum of $N$ permutation matrices. One can remove them one at a time by Hall’s theorem, since the positive entries of any positive-margin regular bipartite multigraph contain a perfect matching. Group the tickets by which of the six permutations they represent, giving group sizes $c_1,\ldots,c_6$. The sum $A$ of the selected permutations is feasible. For **each** choice of an index $i$,

$$
\log Z\ \ge\ 3L+
 \sum_{e=1}^{9}\bigl(g(b_e)-g(N-b_e)\bigr)
 -\sum_{j\ne i}g(c_j)+g(N-c_i).
$$

Here $e$ runs over all nine matrix entries, including any zeros. Different decompositions of the same $B$ give valid bounds.

### Proof

The nine cells are in bijection with pairs consisting of an even permutation and an odd permutation. Each such pair agrees in exactly one position, and exactly those two permutations use that cell. Thus its count is the sum of the counts of its two groups. If two group-count vectors give the same nine cell counts, their difference is constant on the three even groups and the opposite constant on the three odd groups. Knowing $A$ and any one group count therefore recovers all six group counts.

For any partition of the tickets into groups of sizes $s_j$, the entropy of the vector of selected counts is $L-\sum_j g(s_j)$. This follows from its mass function $\prod_j\binom{s_j}{x_j}/\binom NM$. The six group counts consequently have entropy $L-\sum_jg(c_j)$. Conditional on $A$, their entropy is at most the unconditional entropy $L-g(c_i)-g(N-c_i)$ of any one group count. Subtracting gives a lower bound on $H(A)$.

At each of the six row or column vertices $v$, its three cell counts have multivariate hypergeometric law $P_v$. Each individual cell $e$ has hypergeometric law $h_e$. The weight in the normalized sum $Z$ is exactly $W(A)=\prod_v P_v(A_v)/\prod_e h_e(A_e)$, by cancellation of the binomial coefficients. For our sampled-table law $\rho$, the log-sum inequality gives
$$
\log Z\ge H(A)+\mathbb E\log W(A)
=H(A)-\sum_v H(P_v)+\sum_e H(h_e).
$$
Insert the group-entropy formula for the row, column and individual cell counts and the lower bound on $H(A)$. This gives the claimed expression.

## Exhausting the finite range

Sort the three even and three odd group sizes separately. Subtract the minimum even size from all three even sizes and add it to all three odd sizes. The nine pair sums and total $N$ are unchanged, so this gives two triples $u=(0,i,j)$ and $v=(x,y,z)$ in nondecreasing order. Every matrix is covered because the bound only depends on the nine pair sums and the group sizes. Conversely the following test at every such pair of triples suffices, even when the same case is represented more than once.

Both triples $u+\delta,v-\delta$ are valid whenever $0\le\delta\le x$ is integral. The checker tries the two nearest integers to $x/2$ and all six choices of omitted group. It computes a rigorous lower bound for the displayed expression by interval arithmetic. Each hypergeometric expectation is a finite sum of integer binomial weights. Logarithms of integers are reduced to a multiple of $\log2$ plus $\log y$ for $1\le y\le2$. For $t=(y-1)/(y+1)$, the first 16 terms of $2\sum_{j\ge0}t^{2j+1}/(2j+1)$ bound $\log y$ below, and the omitted tail is at most $2t^{33}/(33(1-t^2))$. All rounding is outwards on a grid of spacing $2^{-38}$. Complementing the selected tickets covers $M>N/2$.

The checker returned 7,102,225 strict certificates and handled 1,250 permutation parameter cases by exact equality. The smallest certified strict lower bound for $\log Z$ was $26948783008/274877906944>0.098$. The counts refer to parameter cases and can include repetitions. This is a reproducible finite proof using a Python checker. It has not been checked by Lean. [Checker](mo-198423-entropy-check.py)

The choice of decomposition matters. For the matrix with every entry equal to two at $N=6,M=3$, putting the tickets exclusively on one parity of permutations gives a negative entropy lower bound. Giving one ticket to each of the six permutations gives a positive lower bound for the same matrix. Thus proving the inequality using this construction only requires one suitable allocation of tickets for each matrix.
