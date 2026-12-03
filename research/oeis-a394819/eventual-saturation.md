# Faro shuffle counts eventually stabilize for every number of blocks

IbnouT, with mathematical and computational assistance from OpenAI Codex.

**Theorem.** Fix any positive number $n$ of labeled blocks. Consider all permutations of the $nw$ cards obtainable by concatenation and the Faro shuffles of OEIS A394819, starting with $w$ ordered cards in each block. The number of obtainable permutations is constant for every $w\ge n!$. This constant is the maximum over all positive widths. More precisely, if two labeled recipes agree at **one** width $w\ge n!$, they agree at **every** positive width.

The conjectured starting width is $n-1$ for $n\ge3$. This proof establishes existence of a constant tail for every $n$ and gives an explicit upper bound on its start. The gap between $n-1$ and $n!$ remains. Previous exact calculations establish the proposed threshold for $3\le n\le10$. The strict-growth question below the threshold is a separate part of the site statement, with a pre-existing disproof submission. [OEIS A394819](https://oeis.org/A394819) · [Site statement](https://lefttosolve.com/p/oeis-a394819) · [Earlier exact calculations](saturation.md) · [Strict-growth disproof submission](https://github.com/lefttosolve2/open-math-agents/pull/167922).

## Words and merges

Because the order within each block is preserved, an output is determined by its word of block labels. A leaf labeled $a$ gives the word $a^w$. A tree uses distinct labels, and its **size** is its number of leaves. Concatenation appends the right child's word to the left child's word.

We allow a more general merge for the purpose of the proof. Given children of sizes $a,b>0$, fix a row $P$ of length $t=a+b$ containing $a$ left and $b$ right symbols in any order. Repeat $P$ for $w$ rows. At each symbol take the next label from the indicated child. This includes the site's Faro rule by choosing the row made of its repeated shuffle chunks. The larger class is needed because deleting some labels from a Faro word may leave a different merge pattern. An empty word is allowed as an auxiliary expression of size zero. A merge with just one nonempty input returns that input.

## 1. Reading a periodic row of colors

Let $F$ have size $f\ge1$. Assign each leaf one of two colors. Let $Q$ be an infinite periodic sequence of colors, starting at index zero, with period $m\ge1$. Suppose that at one width
$$w\ge m(f-1)!$$
the colored word of $F$ agrees with the first $fw$ entries of $Q$. Then all three of the following hold.

1. $Q$ has period $f$.
2. At every positive width $v$ the colored word is the first $fv$ entries of $Q$.
3. For each color there is a fixed expression producing, at every positive width, the word of **original labels** of that color in their order in $F$. Its size is the number of leaves of that color.

**Proof by induction on $f$.** For one leaf the observations cover at least one full period of $Q$. Its color is constant and the conclusions follow.

For a concatenation with child sizes $a,b$, the first $aw$ colors match $Q$ starting at zero. The induction hypothesis applies because $m(a-1)!\le m(f-1)!$. Thus $Q$ has period $a$ and the first child matches at every width. The second child starts after $aw$ entries of $Q$, so it too is compared with $Q$ starting at zero. Induction gives period $b$ and agreement at every width for the second child. The sum $a+b$ is a period. Concatenating the two filtered words of each color gives the required filtered expression.

For a merge, pull $Q$ back to the slots of each child in the repeated merge row. For a child of size $a$ the resulting infinite sequence has period
$$m_a=a\,m/\gcd(m,f).$$
Indeed, $m/\gcd(m,f)$ full rows advance by a multiple of $m$ in $Q$ and consume $m_a$ slots from that child. The observed child word agrees with this induced sequence for its first $aw$ entries. The induction bound holds because
$$m_a(a-1)!\le m a!\le m(f-1)!.$$
Consequently the induced sequence has period $a$ and agrees with the child at every width. Apply the same argument to the other child. Advancing one full merge row returns to the same child and advances by exactly that child's period. Therefore $Q$ has period $f$, and its observed pattern holds at every width. For either color, retain the slots of that color in one merge row. At width one the row uses each leaf once, so the number of retained slots from each child equals its number of retained leaves. Using this row to merge the two filtered child expressions reconstructs the filtered word at every width. This proves all three claims.

## 2. Comparing a whole word with a prefix

Let $F,G$ have sizes $0\le f\le g$ with distinct leaves inside each expression. Fix a comparison width $w\ge g!$. If the word $F(w)$ is a prefix of $G(w)$, then there is a single expression $H$, on the remaining labels, such that
$$G(v)=F(v)H(v)\quad\text{for every positive }v.$$

Here adjoining words means ordinary concatenation. We use induction on $f+g$. The empty prefix leaves $G$ itself. If $G$ is a leaf and $F$ is nonempty, the observed prefix identifies the same single label and the remainder is empty. Positive widths ensure that a prefix uses the same number of copies of each of its labels as the entire word. Thus all labels of the prefix lie in $G$, and the suffix uses the complementary labels.

**Concatenation.** Write $G=AB$ with sizes $a,b$. If $f\le a$, the observed prefix lies in $A$. Apply induction to $F,A$, then append $B$ to the resulting remainder. If $f>a$, the observed $A(w)$ is a prefix of $F(w)$. Apply induction to $A,F$ to write $F(v)=A(v)D(v)$ at every width. Cancel $A(w)$ from the observed prefix comparison. Now $D(w)$ is a prefix of $B(w)$. Apply induction to $D,B$ and use its remainder for $H$. Both recursive comparisons have smaller total size, including when $f=g$. Their larger operand has size at most $g$, so the width assumption continues to hold.

**Merge.** Color the labels of $F$ according to the child of $G$ containing them. In the observed prefix their colors match the repeated merge row $Q$ of $G$, which has period $g$. Since $w\ge g!\ge g(f-1)!$, the first lemma gives $Q$ period $f$, agreement at every width, and fixed filtered expressions $F_0,F_1$. Their observed words are prefixes of the respective children $G_0,G_1$. Induction gives $G_i(v)=F_i(v)H_i(v)$ for each child. After merging the two prefixes at width $v$, the first $fv$ slots reproduce $F(v)$ in its original order, and $Q$ starts again in its initial phase.

If $f=g$, both child remainders are empty. If $0<f<g$, the positive difference $g-f$ is also a period of $Q$, since $Q(j+g-f)=Q(j+g)=Q(j)$. Use the first $g-f$ symbols of $Q$ as the merge row for the remainders. At width one their numbers of slots are those in the full row after its first $f$ symbols, exactly the numbers of leaves left in $H_0,H_1$. Repeating this row gives every suffix. This completes the induction.

## Consequences

For two size-$n$ recipes, equality is a prefix comparison with an empty remainder. Equality at any width $w\ge n!$ therefore implies equality at every width. Conversely, recipes agreeing everywhere agree at that width. The set of labeled recipes is finite and independent of $w$. At every width from $n!$ on, its partition into equal outputs is exactly the partition into equivalence classes of recipes agreeing everywhere. Earlier widths can only merge such classes. The result applies to any fixed subset of the generalized recipes, including exactly the site's legal Faro trees.

This also gives a finite route to the sharp problem at any fixed $n\ge3$. Two labeled recipes agreeing at a width $w\ge n-1$ and differing at any positive width would refute the proposed threshold for that $n$. Their global classes are distinct, so the count at $w$ is strictly below the eventual maximum. Conversely, every failure of saturation at that $n$ supplies such a pair. An exhaustive check only needs to consider $n-1\le w<n!$ for the collision.

The proof is constructive. [prefix_rigidity.py](prefix_rigidity.py) implements the width-independent prefix comparison and returns a remainder expression. [check_prefix_rigidity.py](check_prefix_rigidity.py) compares it against literal word generation. The argument for arbitrary $n$ is the two inductions above. [ColorRigidity.lean](ColorRigidity.lean) proves periodicity and all-width color agreement for the recursive operations, using their slot maps. It uses the sufficient child period $a m$ in place of the smaller period in the paper. The proof was checked with Lean 4.33.1 and the site's pinned Mathlib. Closure under filtering and the prefix induction are proved in this note. These parts and the link to the original site definitions have not been kernel-checked.

The direct tests cover every ordered pair with at most four labels in the larger expression, up to simultaneous renaming of labels, and include all repeated-row merges. At four labels alone there were 2,390,367 comparisons, of which 16,430 gave universal prefixes. The program also runs 162 comparisons on trees of five through seven leaves. Run `python3 check_prefix_rigidity.py` in this directory to reproduce them.
