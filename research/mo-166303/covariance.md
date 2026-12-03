# How the covariance of repeated blocks grows in a random binary word

For a uniformly random binary word of length $n$, let $O_k$ count every occurrence of a nonempty word repeated $k$ times. The count includes overlapping occurrences. The original question asks how the covariances compare with the means. Left To Solve’s current Lean statement defines precisely these random variables and checks examples through length four. [Original question](https://mathoverflow.net/questions/166303) · [Catalogue entry](https://lefttosolve.com/p/mo-166303) · [Catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-166303.lean)

**Theorem.** For each fixed pair of integers $k,l\ge2$ there are explicit constants $C_{kl}>0$ and $D_{kl}\ge0$ such that
$$
\operatorname{Cov}(O_k,O_l)=C_{kl}n-D_{kl}+o(1).
$$
Thus the covariance has the same order as either mean. For concentration the relevant comparison uses standard deviation. In particular $O_k/\mathbb E O_k\to1$ in mean square. For squares,
$$
\operatorname{Var}(O_2)=\frac{10}{9}n-\frac{158}{27}+o(1).
$$
Two specified square occurrences of different root lengths are independent, even when one overlaps the other. This independence concerns each specified pair of events.

## One pair of intervals

Fix a candidate $k$th power of root length $p$ and an $l$th power of root length $q$. Their lengths are $a=kp$ and $b=lq$. Let $h$ be their number of common positions, $g=\gcd(p,q)$, and $T=p+q-g$. The covariance of their two indicators is exactly
$$
w_{pq}(h)=2^{-(k-1)p-(l-1)q}\big(2^{\max(0,h-T)}-1\big).
$$

To count simultaneous occurrences, assign $p$ independent root letters on the left and $q$ on the right. The overlap identifies one pair of letters at each of $h$ consecutive positions. Index the two sets of letters cyclically starting at the first shared position, which only rotates their names. Build a bipartite graph with edges $(j\bmod p,j\bmod q)$ for $0\le j<h$, counting repeated edges. If it has $c$ connected components including isolated vertices, $2^c$ assignments survive. The union contains $a+b-h$ distinct word positions. Hence the joint probability divided by the product of the marginals is $2^{c-p-q+h}$. This includes $h=0$.

At $h=T$ the graph has precisely $g$ components. Indeed, assignments constant on its edges are periodic sequences of periods $p,q$ agreeing on $T$ consecutive positions. By the Fine–Wilf theorem they agree everywhere. Equality on every residue class modulo $g$ follows, and each of the $g$ classes can be assigned its own value. Equivalently, the full graph has one component for each class by the Chinese remainder theorem. At $T$ this graph has $p+q$ vertices and $p+q-g$ edges, hence is a forest. An initial segment of that forest has $p+q-h$ components. Later edges stay inside the same $g$ components. Substitution gives $w_{pq}(h)$ as stated. [Fine and Wilf, *Uniqueness theorems for periodic functions*](https://doi.org/10.1090/S0002-9939-1965-0174934-9)

## Exact finite covariance and limiting constants

Sum over all $p,q\ge1$ and $T<h\le\min(a,b)$. Put $s=a+b-h$, the length of the union, and let $u=2$ if $h<\min(a,b)$ and $u=|a-b|+1$ otherwise. There are two possible relative offsets for a partial overlap and $|a-b|+1$ when the shorter block fits inside the longer one. For each offset there are $(n-s+1)_+=\max(0,n-s+1)$ placements. Bilinearity of covariance now gives the exact finite formula
$$
\operatorname{Cov}(O_k,O_l)=\sum_{p,q,h} (n-s+1)_+\,u\, w_{pq}(h).
$$

In the same indices take $C_{kl}=\sum u w_{pq}(h)$ and $D_{kl}=\sum(s-1)u w_{pq}(h)$. Both converge. For each $p,q$ there are at most $a+b$ relative offsets contributing. Each covariance is at most the smaller marginal, hence at most $2^{-((k-1)p+(l-1)q)/2}$. Multiplying by $s\le a+b$ preserves summability over $p,q$. Replacing the clipped count by $n-(s-1)$ incurs a positive error bounded by the tail of the series for $D_{kl}$ with $s>n+1$, which goes to zero. Taking $p=q=1$ and the same start for both blocks gives a strictly positive term for every $k,l\ge2$. The known mean is asymptotic to $n/(2^{k-1}-1)$ by summing the single-window probabilities. The mean-square assertion follows from $\operatorname{Var}(O_k)/(\mathbb E O_k)^2=O_k(1/n)$, where the implicit constant depends only on the exponent. [Author’s calculation of the mean](https://mathoverflow.net/questions/160202/powers-in-strings)

## The two constants for squares

If $p<q$, then $q-p\ge\gcd(p,q)$, so $T\ge2p$. Two squares cannot overlap in more than $2p$ letters. Their indicators therefore have zero covariance, which for two indicator events gives independence. At equal root length $p$ the contributing displacements are exactly $|d|<p$. Their covariance is
$$
v_p(d)=4^{-p}(2^{p-|d|}-1)
$$
and their span is $2p+|d|$. The finite geometric sums give
$$
\sum_{|d|<p} v_p(d)=3\,2^{-p}-(2p+3)4^{-p},
$$
$$
\sum_{|d|<p}(2p+|d|-1)v_p(d)=(6p+1)2^{-p}-(5p^2+7p+1)4^{-p}.
$$
Summing over $p\ge1$ gives $C_{22}=10/9$ and $D_{22}=158/27$. In particular the ratio of variance to mean tends to $10/9$.

## Verification

The [Lean source](WordCovariance.lean) connects the site's covariance at every word length to finite graph component counts. Lean proves that every fixed covariance is bounded above and below by strictly positive multiples of the mean for all sufficiently large lengths, and that the ratio of variance to squared mean is at most $96k\,4^{k-1}/n$ whenever $n\ge 2k$. The site's official checker passed this complete qualitative proof against the [proposed general statement](ProposedStatement.lean). The reduction of those component counts to the gcd expression and the asymptotic evaluation are proved above. The [independent enumeration](check_covariance.py) checks the gcd formula against every binary word of lengths zero through fourteen, for every pair of exponents from two through seven, giving 315 exact comparisons.

Earlier variance formulas for direct repeats include those of Zhang and Shukla, who fix a segment length and a comparison lag. The calculation here sums over all root lengths and treats pairs of arbitrary repetition exponents. This comparison does not establish priority. [Zhang and Shukla, 1992](https://doi.org/10.2307/3214911)

Prepared by @IbnouT with OpenAI Codex. The expectation calculation and the Fine–Wilf periodicity theorem are used in the roles indicated above.
