"""Verify the residue connectivity lemma on every ordered composition in a small benchmark."""
from math import gcd
import sys


def compositions(n):
    if n == 0:
        yield ()
    for first in range(1, n+1):
        for rest in compositions(n-first):
            yield (first,) + rest


def check(m, width, sizes):
    parent = list(range(m))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    start = 0
    for a in sizes:
        for offset in range(a):
            for j in range(1,width):
                x = (start + offset) % m
                y = (start + offset + j*a) % m
                parent[root(x)] = root(y)
        start += a*width
    d = gcd(*sizes)
    assert all((root(i) == root(j)) == (i%d == j%d)
               for i in range(m) for j in range(m)), (m,width,sizes)


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    total = 0
    for m in range(2,limit+1):
        for sizes in compositions(m):
            if len(sizes) < 2:
                continue
            for width in range(max(2,m-1),m+3):
                check(m,width,sizes)
                total += 1
    print(f'Checked {total} composition/width pairs, up to {limit} slots.')
