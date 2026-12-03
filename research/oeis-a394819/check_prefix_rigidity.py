"""Compare the symbolic prefix algorithm with direct word comparison."""
from functools import cache
from itertools import combinations, permutations
from math import factorial
from random import Random
from prefix_rigidity import EMPTY, Incompatible, evaluate, join, leaf, prefix_remainder


@cache
def expressions(labels):
    if len(labels) == 1:
        return (leaf(labels[0]),)
    trees = []
    for a in range(1, len(labels)):
        for left in expressions(labels[:a]):
            for right in expressions(labels[a:]):
                trees.append(join(left, right))
                for slots in combinations(range(len(labels)), a):
                    row = tuple(int(j not in slots) for j in range(len(labels)))
                    trees.append(join(left, right, row))
    return tuple(trees)


@cache
def word(tree, width):
    return evaluate(tree, width)


def test_pair(first, whole, w):
    x, y = word(first, w), word(whole, w)
    matches = y[:len(x)] == x
    try:
        rest = prefix_remainder(first, whole)
    except Incompatible:
        assert not matches, (first, whole, w)
        return False
    assert matches
    for width in (1, 2, 3, w):
        assert word(first, width) + word(rest, width) == word(whole, width)
    return True


def exhaustive(n):
    base = tuple(range(n))
    # Relabel the entire comparison to put the full tree's leaves in order.
    small = [EMPTY]
    for k in range(1, n+1):
        for order in permutations(base, k):
            small.extend(expressions(order))
    passed = 0
    tests = 0
    for whole in expressions(base):
        for first in small:
            passed += test_pair(first, whole, factorial(n))
            tests += 1
    print(f'{n} leaves: {tests} ordered prefix comparisons, {passed} universal prefixes.', flush=True)


def random_tree(labels, rng):
    if len(labels) == 1:
        return leaf(labels[0])
    a = rng.randrange(1, len(labels))
    left = random_tree(labels[:a], rng)
    right = random_tree(labels[a:], rng)
    if rng.randrange(2):
        return join(left, right)
    row = [0]*a+[1]*(len(labels)-a)
    rng.shuffle(row)
    return join(left, right, row)


def sample():
    rng = Random(943819)
    tests = 0
    for n in range(5, 8):
        for _ in range(18):
            labels = list(range(n))
            rng.shuffle(labels)
            whole = random_tree(labels, rng)
            # Include an identical tree, a genuinely shorter prefix, and arbitrary trees.
            test_pair(whole, whole, factorial(n))
            cut = rng.randrange(1, n)
            first = random_tree(labels[:cut], rng)
            second = random_tree(labels[cut:], rng)
            test_pair(first, join(first, second), factorial(n))
            rng.shuffle(labels)
            test_pair(random_tree(labels[:cut], rng), whole, factorial(n))
            tests += 3
        word.cache_clear()
    print(f'{tests} further comparisons at sizes 5, 6, 7.', flush=True)


if __name__ == '__main__':
    for count in (1, 2, 3, 4):
        exhaustive(count)
    word.cache_clear()
    sample()
