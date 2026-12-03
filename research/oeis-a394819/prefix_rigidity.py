"""Decide whether one labeled merge expression is a prefix of another at every width.

A leaf carries an integer label. A merge reads the given 0/1 row once per
unit of width. Inputs to each internal node must have disjoint leaf labels.
See eventual-saturation.md for the proof that a single large width suffices.
"""
from dataclasses import dataclass, field
from math import gcd


@dataclass(frozen=True)
class Tree:
    kind: str
    labels: frozenset
    left: object = None
    right: object = None
    row: tuple = ()
    size: int = field(init=False)

    def __post_init__(self):
        object.__setattr__(self, 'size', len(self.labels))


EMPTY = Tree('empty', frozenset())


def leaf(label):
    return Tree('leaf', frozenset([label]))


def join(left, right, row=None):
    """Without a row concatenate. A row indicates slots taken from each child."""
    if left.labels & right.labels:
        raise ValueError('Repeated leaf label')
    if row is not None:
        row = tuple(row)
        if len(row) != left.size + right.size or row.count(0) != left.size or row.count(1) != right.size:
            raise ValueError('Row does not match the two child sizes')
    if left == EMPTY:
        return right
    if right == EMPTY:
        return left
    kind = 'concat' if row is None else 'merge'
    return Tree(kind, left.labels | right.labels, left, right, row or ())


def evaluate(tree, width):
    """Return the literal output word for one width, independently of the prefix algorithm."""
    if width < 1:
        raise ValueError('Positive width required')
    if tree.kind == 'empty':
        return ()
    if tree.kind == 'leaf':
        return (next(iter(tree.labels)),) * width
    a, b = evaluate(tree.left, width), evaluate(tree.right, width)
    if tree.kind == 'concat':
        return a + b
    sources = (iter(a), iter(b))
    return tuple(next(sources[side]) for side in tree.row * width)


class Incompatible(ValueError):
    """The universal prefix comparison fails."""


def primitive(word):
    """Shortest repeating block, anchored at position zero."""
    for p in range(1, len(word) + 1):
        if len(word) % p == 0 and word[:p] * (len(word) // p) == word:
            return word[:p]
    raise ValueError('Empty periodic word')


def split_colors(tree, ones, template):
    """Split into its two actual label streams if its colors always follow the template."""
    template = primitive(template)
    if tree.size % len(template):
        raise Incompatible('The template period does not divide the number of leaves')
    if tree.kind == 'leaf':
        bit = int(bool(tree.labels & ones))
        if template != (bit,):
            raise Incompatible('Leaf color differs from template')
        return (EMPTY, tree) if bit else (tree, EMPTY)
    if tree.kind == 'concat':
        left = split_colors(tree.left, ones, template)
        right = split_colors(tree.right, ones, template)
        return tuple(join(left[c], right[c]) for c in (0, 1))
    assert tree.kind == 'merge'
    repetitions = len(template) // gcd(len(template), tree.size)
    colors = tuple(template[i % len(template)] for i in range(tree.size * repetitions))
    pattern = tree.row * repetitions
    streams = [tuple(c for c, s in zip(colors, pattern) if s == side) for side in (0, 1)]
    left = split_colors(tree.left, ones, streams[0])
    right = split_colors(tree.right, ones, streams[1])
    return tuple(join(left[c], right[c], tuple(s for i, s in enumerate(tree.row) if colors[i] == c))
                 for c in (0, 1))


def prefix_remainder(first, whole):
    """Return an expression for the suffix at all widths, or raise Incompatible."""
    if not first.labels <= whole.labels:
        raise Incompatible('A prefix label is absent from the full word')
    if first.kind == 'empty':
        return whole
    if whole.kind == 'leaf':
        return EMPTY
    left, right = whole.left, whole.right
    if whole.kind == 'concat':
        if first.size <= left.size:
            return join(prefix_remainder(first, left), right)
        after_left = prefix_remainder(left, first)
        return prefix_remainder(after_left, right)
    a, b = split_colors(first, right.labels, whole.row)
    suffix_a = prefix_remainder(a, left)
    suffix_b = prefix_remainder(b, right)
    return join(suffix_a, suffix_b, whole.row[:whole.size - first.size])
