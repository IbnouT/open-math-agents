# When does increasing the block width stop changing the Faro count?

Research note by IbnouT with mathematical and computational assistance from OpenAI Codex.

For a deck of ten equal blocks, nine cards per block give exactly **781,948,339,200** possible orders under concatenation and the allowed Faro shuffles. Every larger block width gives exactly the same count. We give an exact computation covering infinitely many widths, a finite test applicable to every fixed number of blocks, and an arbitrary-size family with a direct reconstruction proof.

The site target has two clauses. A pre-existing submission by @ddanila gives a counterexample to strict growth at nine blocks in the first clause. Earlier site notes by @ariseintelligence also analyze small widths. We study the second clause, which asks whether the count stays constant from width $n-1$ onward for every $n\ge3$. Our unrestricted result covers $3\le n\le10$. The general second clause remains open in this work. [Left To Solve statement](https://lefttosolve.com/p/oeis-a394819) · [Earlier disproof submission](https://github.com/lefttosolve2/open-math-agents/pull/167922) · [OEIS A394819 and its generator](https://oeis.org/A394819).

## Exact values

The left column of counts identifies two orders if one is obtained by renaming the blocks in the other. All $n!$ renamings give distinct labeled orders. The counts shown hold at every width at least $n-1$ and equal the maximum over **all** positive widths, by the refinement argument below.

| Blocks | First width covered | Up to renaming | Labeled maximum | Start of periodic calculation |
|---:|---:|---:|---:|---:|
| 3 | 2 | 6 | 36 | 5 |
| 4 | 3 | 23 | 552 | 7 |
| 5 | 4 | 86 | 10,320 | 17 |
| 6 | 5 | 430 | 309,600 | 31 |
| 7 | 6 | 1,724 | 8,688,960 | 49 |
| 8 | 7 | 9,012 | 363,363,840 | 211 |
| 9 | 8 | 41,860 | 15,190,156,800 | 385 |
| 10 | 9 | 215,484 | 781,948,339,200 | 651 |

The first five labeled values agree with the OEIS term table. Its last entry at the time of this check is the value at seven blocks. [OEIS term table](https://oeis.org/A394819/b394819.txt).

## A finite theorem for arbitrary block counts

Let $C_n(w)$ count labeled orders and fix $n\ge2$. Put $L=(n-1)!$. For $w\ge2n^2L+2$, the count depends only on $w\bmod L$. At such a width the partition of labeled expression trees into equal outputs refines the partition at every positive width in the same residue class. Consequently the maximum is attained among any $L$ consecutive widths in the periodic range.

**Proof.** Each output preserves the order of the cards in each block. Recording the sequence of block labels therefore determines the card permutation. A valid expression generating a permutation uses each block exactly once, since every operation takes all cards of its two children. Thus an ordered binary tree with distinct labels on its leaves describes every expression we need. For one leaf let $P(w,j)$ be the zero-based output position of its $j$-th card. Extend the following integer formulas to all $w,j\ge0$. For $j<w$ and positive $w$ they give the actual positions.

* At a leaf, $P=j$. Concatenation sends a left-child position $u$ to $u$, and a right-child position to $u+lw$, where the left operand has $l$ blocks.
* If the left operand is short and the length ratio is $k$, the left position maps to $(k+1)u$ and the right position to $u+\lfloor u/k\rfloor+1$.
* If the left operand is long, its position maps to $u+\lfloor u/k\rfloor$ and the right position to $(k+1)u+k$. Either applicable convention gives the same result for $k=1$.

Each position function has rational slopes $A,B$ with exact translations under adding $L$ to either coordinate. The respective displacements are $LA, LB$. To see this, start with period one on both axes and slopes $0,1$. Concatenation adds $l$ to the width slope when the leaf is in the right operand. A short-side multiplication scales both slopes by $k+1$. For the long side, if a translation gives displacement $d$, multiply its period by $k/\gcd(k,d)$. The displacement at the enlarged period is divisible by $k$, so the floor passes the translation exactly and both slopes scale by $(k+1)/k$. A sufficient common period is the product of the long-side ratios on the path. Each such ratio divides the block count of its long child. These child counts are distinct elements of $1,\ldots,n-1$, so their product divides $L$.

Uniformly in $w,j$, write $P=Aw+Bj+e$, where $|e|\le n^2$. At a shuffle, the multiplier is the parent-to-child ratio of block counts and the additive error is at most that ratio in absolute value. At a concatenation the error is unchanged. An error introduced at one edge is therefore amplified to at most $n$ at the root by telescoping the size ratios. There are at most $n-1$ edges.

Suppose two position functions agree on $0\le j<w$ at one width in the asserted range. Comparing $j=0,L$ gives equal $B$. At $j=0$ the two values can agree only if the $A$'s agree, since two distinct width slopes differ by at least $1/L$ and the two errors together have magnitude at most $2n^2$. The two functions now have equal translations on both axes. Agreement for the first $L$ card indices extends to all indices, and the width translations carry it back and forth throughout the same residue class. Apply this to every corresponding labeled leaf. This proves both periodicity and refinement. For comparison up to renaming, at the comparison width choose the bijection that matches the leaves and apply the same proof.

One practical consequence is that a pair of labeled trees which agree at a width at least $n-1$ and differ at another width in the same residue would refute saturation. Both can be compared to a single periodic-tail width in that residue, whose partition strictly refines the first partition. Conversely, a proof that a single width already distinguishes all tail classes in each phase, together with equality of the phase counts and the required smaller-width comparisons, proves saturation at that $n$.

## How the smaller exact calculation works

[all_widths.py](all_widths.py) enumerates every ordered binary expression tree recursively at every possible root split and stores its multiset of leaf paths. Multiplicative periods are reduced separately on both axes. In a residue $r$ of the width period of a leaf, its infinite sequence of positions is specified by $A$, its intercept $P(r,0)-Ar$, and the primitive repeating word of differences between consecutive positions. All operations use integers, rational numbers and exact tuple equality.

Two periodic increment words of periods $q_1,q_2$ agree everywhere if their first $q_1+q_2$ entries agree. Indeed, matching the two words on this interval gives the first word period $q_2$ by checking all starting residues modulo $q_1$, and the second word already has that period. The first $q_2$ entries then identify both. Thus at width $w\ge2\max q+1$ the observed increments already distinguish the infinite increment words. For identical increments and unequal slopes $A_0<A_1$, the largest possible width of intersection is bounded by the largest intercept of slope $A_0$ minus the smallest intercept of slope $A_1$, divided by $A_1-A_0$. The program includes every such bound. It verifies every width below its resulting cutoff starting at $n-1$.

In the tail, it groups paths that can ever share a profile, then groups trees by their multiset of such components. Within a group it cycles through all width phases that affect its equality comparisons. Across groups it adds the counts at the same phase. These steps compress the period without sampling or assuming independence. The final column gives the resulting cutoff. The script covers every width on both sides of it.

[check_maxima.py](check_maxima.py) offers a second check on the maximum. A fixed multiset of leaf profiles valid at *every* width gives an upper bound by counting all such multisets. For the lower bound this script independently shuffles actual strings of labels at width $n-1$ and records each resulting string up to the order of first appearance of its labels. Equal lower and upper bounds certify the maximum without using the tail-count or short-interval computations.

[WidthComparison.lean](WidthComparison.lean) checks the integer translations for the recursive position operations and a comparison equivalence for functions with these translations. The combinatorial identification of trees with card permutations, the numerical cutoff estimates, and the enumerations above are proved on paper or checked by the Python programs. The full OEIS conjecture has no Lean proof here.

## A family that stabilizes at width two

Allow any number of Faro operations. Place every concatenation in a single region of the tree, where it joins $h\ge2$ pure-Faro operands in succession. Also allow a completely pure-Faro tree. For any fixed total number of blocks the number of distinct outputs in this class is constant for all $w\ge2$.

**Proof.** A pure-Faro tree outputs $U^w$ for a word $U$ containing each of its labels once. This follows by induction. One copy of each operand uses whole shuffle chunks and produces one copy of the same output word. In the exceptional region the input to the outer tree therefore has the form $U_1^w\cdots U_h^w$, with disjoint alphabets, total length of the single copies $m$, and $0<|U_i|<m$.

To describe the outer Faro operations, replace the region by a repeating stream of $m$ distinct placeholder labels. The outer output again consists of $w$ identical periods of length $n$, with $m$ designated slots per period for the stream. Substituting the original stream into these slots in order recovers the true output. Every ordinary label occupies a fixed residue modulo $n$. Every exceptional label appears in at least two different residues. Its first two occurrences are $|U_i|$ slots apart in the stream, which is strictly between zero and $m$, and distinct slot indices modulo $m$ give distinct residues modulo $n$.

The output itself therefore determines the ordinary labels and their residues and the set of exceptional slots. Filtering it to those slots recovers $U_1^w\cdots U_h^w$. Its first repeated letter determines where the first copy of $U_1$ ends. Delete $w|U_1|$ letters and repeat. These recovered data are independent of $w$ and reconstruct the output at every positive width. Pure outputs are recognized by every label occupying a single residue. Equality of outputs at one width at least two consequently implies equality at every such width.

## Several disjoint concatenation regions at the conjectured threshold

Suppose the tree has a pure-Faro outer skeleton with several independent streams. Each stream is either a single block or a concatenation of any number of pure-Faro operands. Regions may have different sizes, arbitrarily many regions may occur, and a tree consisting entirely of one region is included. For every $n\ge3$, the number of outputs of this class is constant for **every** $w\ge n-1$.

The issue is that the output no longer tells us which exceptional slots came from the same stream. Construct a graph on the $n$ residues modulo $n$ by joining any two residues that contain occurrences of the same label. The graph can be read directly from the output. In the pure-Faro outer skeleton, different streams occupy disjoint sets of slots. Consider one stream with $m$ slots per period, internally numbered $0,\ldots,m-1$ in their order of appearance. Its input has the form $U_1^w\cdots U_h^w$, with $a_i=|U_i|$ and $d=\gcd(a_1,\ldots,a_h)$. We claim its graph components are exactly the internal congruence classes modulo $d$. A single uncombined block gives one singleton component.

It suffices to use edges between consecutive occurrences of a label. In run $i$, these have step $a_i$ modulo $m$. Their starting points fill $(w-1)a_i$ consecutive slots because the first $w-1$ copies each supply all $a_i$ offsets. No edge changes the internal residue modulo $d$.

For a step $a\ge2$, at $w\ge\max(2,m-1)$ those starting slots contain at least $m-1$ consecutive residues (here $m\ge3$). Thus at most one edge of the complete step-$a$ permutation on the slots is missing. Deleting one edge from one cycle leaves that cycle connected as an undirected graph. For $a=1$ and $w\ge m$, the same argument works. If no exceptional case occurs, the graph has the same components as the group generated by the steps in the cyclic group of order $m$, which are precisely the classes modulo $d$.

The only remaining case has $a_i=1$ and $w=m-1\ge2$. The edges from this run form a path on $m-1$ of the $m$ slots. If another run has size at least two, its complete step cycles are connected within each cycle by the preceding argument. The one missing vertex has a neighbor on its cycle because the other run has size strictly below $m$. If all runs have size one, their starting points are successive multiples of $m-1$, exhausting all residues. In both cases the graph is connected, as $d=1$.

Now filter the output to a graph component, retaining its slot residues and its order. Every $a_i$ is divisible by $d$, so every copy of $U_i$ starts in the same internal residue modulo $d$. On a fixed component the filtered stream is $V_1^w\cdots V_h^w$, where $V_i$ is the nonempty subsequence of $U_i$ in that residue. All these subsequences have distinct letters and disjoint alphabets. The first repeated letter recovers the first single-copy word, and deletion of its $w$ copies recovers the next. This decoding also handles the singleton stream. The resulting slot sets and single-copy words reconstruct the output at any other width, even if the original grouping of regions is ambiguous. Outputs equal at any width at least $n-1$ must therefore agree throughout that range. This proves the claim.

[check_regions.py](check_regions.py) tests the component description against the graph built from individual label occurrences. The mathematical argument supplies the unbounded result. The script checks 16,331 composition and width pairs through 12 slots.

## A restriction on any collision between unrestricted expressions

Say a cut of an output is *complete* if every block lies entirely on one side of it. For an unrestricted expression on $n$ blocks, **any interior complete cut seen at a width $w\ge n$ persists, with the same sets of labels, at every positive width**. Both pieces are themselves outputs of fixed legal expressions on the corresponding subsets.

To prove this, induct down the original tree, allowing empty prefix and suffix for endpoint cuts. For a concatenation, cut within the relevant child and append the other child to the appropriate piece. For a Faro root let the long-to-short ratio be $k\le n-1$. In a prefix of a shuffled output let $A$ and $B$ be the numbers of cards consumed from its short and long child, respectively. Inspecting the shuffle chunks gives $|B-kA|\le k$ at every position. At a complete cut, $A=aw$ and $B=bw$ for whole numbers of blocks $a,b$. Since $w>k$, this forces $b=ka$. The cut therefore falls at a completed shuffle chunk, with complete cuts in each child. Induction gives child prefix and suffix expressions independent of width. Shuffle the two prefixes with the original order and ratio, and do the same with the suffixes. This reconstructs the original word split at the same labels at every width. In the equal-length case keep the original left operand first.

Thus if two expressions coincide at a width $w\ge n$ and the common output has an interior complete cut, their comparison factors into two smaller comparisons. Any first failure of width-independent equality at such a width, when minimizing the number of blocks among failures, must have a common output without a complete cut. The boundary width $w=n-1$ permits a mismatch of one whole block only at a shuffle with ratio $n-1$, which requires a one-block child at the root. Other cuts at that boundary split by the same proof, since the induction then has a width at least the number of blocks in each proper child.

The boundary exception really occurs. Shuffle the short block $A$ on the left with a concatenation of blocks $B,C,D$ on the right. At width three the word is `ABBBACCCADDD`, which has a complete cut before its final three letters. At width four the first $D$ arrives before the last $A$, so that particular cut disappears. This change of cuts alone establishes no change in the permutation count.

## Reproduction

Use Python 3.9 or later and its standard library. The larger cases require more time and memory. Run each command from this directory.

```sh
python3 all_widths.py 3 4 5 6 7 8 9 10
python3 check_maxima.py 8 9 10
python3 check_regions.py 12
```

The Lean file imports Mathlib and was checked with Lean 4.33.1 and the site's pinned mathlib environment.
