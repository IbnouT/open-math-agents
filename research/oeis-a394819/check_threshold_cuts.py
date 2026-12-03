"""Check the regular-leaf criterion and the root-cut boundary for small Faro trees."""
from functools import cache
from prefix_rigidity import evaluate, join, leaf


@cache
def trees(lo, size):
    if size == 1:
        return (leaf(lo),)
    out = []
    for a in range(1, size):
        b = size - a
        k, rem = divmod(max(a, b), min(a, b))
        row = ((0,) + (1,)*k if a <= b else (0,)*k + (1,))*min(a, b)
        for left in trees(lo, a):
            for right in trees(lo + a, b):
                out.append(join(left, right))
                if rem == 0:
                    out.append(join(left, right, row))
    return tuple(out)


def faro_only_paths(tree):
    if tree.kind == 'leaf':
        return tree.labels
    if tree.kind == 'concat':
        return set()
    return faro_only_paths(tree.left) | faro_only_paths(tree.right)


def cuts(z, width):
    labels = set()
    for i, x in enumerate(z[:-1], 1):
        labels.add(x)
        if len(labels) * width == i:
            yield i // width


def verify(n):
    exceptional = 0
    for tree in trees(0, n):
        regular = faro_only_paths(tree)
        w = n-1
        z = evaluate(tree, w)
        next_word = evaluate(tree, w+1)
        observed = {z[j] for j in range(n) if all(x == z[j] for x in z[j::n])}
        assert observed == regular
        more = set(cuts(next_word, w+1))
        for a in cuts(z, w):
            if a in more:
                continue
            prefix, suffix = z[:a*w], z[a*w:]
            assert ((a == 1 and suffix[0] == suffix[-1]) or
                    (a == n-1 and prefix[0] == prefix[-1]))
            exceptional += 1
    print(f'{n} blocks: {len(trees(0,n))} trees, {exceptional} disappearing cuts.', flush=True)


if __name__ == '__main__':
    for size in range(3, 8):
        verify(size)
