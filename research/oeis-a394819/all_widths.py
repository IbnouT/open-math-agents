"""Exact all-width certificate for Faro/concatenation counts, using only Python's standard library.

Run: python3 all_widths.py 3 4 5 6 7 8 9
Finite sets use full tuple equality. The integers assigned to profiles are interning keys.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, lcm, factorial
import sys

# Steps send a position u to u+k*w, (k+1)*u+h, or u+floor(u/k)+h.
SHIFT, MULTIPLY, SHUFFLE_LONG = range(3)


def operations(left, right):
    yield (SHIFT, 0, 0), (SHIFT, left, 0)
    long, short = max(left, right), min(left, right)
    if long % short == 0:
        k = long // short
        if left <= right:
            yield (MULTIPLY, k, 0), (SHUFFLE_LONG, k, 1)
        else:
            yield (SHUFFLE_LONG, k, 0), (MULTIPLY, k, k)


@cache
def extend(path, step):
    op, k, h = step
    if op == SHIFT:
        if k == 0:
            return path
        if path and path[-1][0] == SHIFT:
            return path[:-1] + ((SHIFT, path[-1][1] + k, 0),)
    if op == SHUFFLE_LONG and k == 1:
        step = (MULTIPLY, 1, h)
    return path + (step,)


@cache
def forms(n):
    """All multisets of leaf-to-root position functions of ordered expression trees."""
    if n == 1:
        return {((),)}
    result = set()
    for left in range(1, n):
        right = n - left
        for left_step, right_step in operations(left, right):
            a = {tuple(extend(p, left_step) for p in f) for f in forms(left)}
            b = {tuple(extend(p, right_step) for p in f) for f in forms(right)}
            result.update(tuple(sorted(x + y)) for x in a for y in b)
    return result


def axes(path):
    a, b, wp, jp = 0, 1, 1, 1
    for op, k, h in path:
        if op == SHIFT:
            a += k
        elif op == MULTIPLY:
            a, b = (k+1)*a, (k+1)*b
        else:
            assert int(wp*a) == wp*a and int(jp*b) == jp*b
            wp *= k // gcd(k, int(wp*a))
            jp *= k // gcd(k, int(jp*b))
            ratio = Fraction(k+1,k)
            a, b = a*ratio, b*ratio
    return a, b, wp, jp


def position(path, w, j):
    for op, k, h in path:
        if op == SHIFT:
            j += k*w
        elif op == MULTIPLY:
            j = (k+1)*j+h
        else:
            j += j//k+h
    return j


def period_word(word):
    """Shortest word whose exact repetitions give the supplied finite period."""
    length = len(word)
    for k in range(1, length+1):
        if length % k == 0 and word[:k]*(length//k) == word:
            return tuple(word[:k])
    raise AssertionError('empty period')


class Profiles:
    def __init__(self, n):
        trees = forms(n)
        paths = sorted({p for tree in trees for p in tree})
        index = {p:i for i,p in enumerate(paths)}
        self.forms = [tuple(index[p] for p in f) for f in trees]
        self.phase_ids, self.increments, self.origins = [], {}, []
        distinct = {}
        intercepts = defaultdict(dict)
        self.cutoff = 1
        for p in paths:
            a,b,wp,jp = axes(p)
            row, origins = [], []
            self.cutoff = max(self.cutoff, 2*jp+1)
            for r in range(wp):
                u = [position(p,r,j) for j in range(jp+1)]
                diffs = period_word([q-z for z,q in zip(u,u[1:])])
                di = self.increments.setdefault(diffs,len(self.increments))
                e = u[0]-a*r
                origins.append((u[0],di))
                key = (a,e,di)
                row.append(distinct.setdefault(key,len(distinct)))
                lo,hi = intercepts[di].get(a,(e,e))
                intercepts[di][a] = min(lo,e),max(hi,e)
            self.phase_ids.append(row)
            self.origins.append((int(wp*a),wp,origins))
        for slopes in intercepts.values():
            ordered = sorted(slopes.items())
            for i,(a,(_,hi)) in enumerate(ordered):
                for aa,(lo,_) in ordered[i+1:]:
                    last = Fraction(hi-lo)/Fraction(aa-a)
                    self.cutoff = max(self.cutoff,last.numerator//last.denominator+1)

    def stable_counts(self):
        # Paths which can have a common profile at any phase form a component.
        parent = list(range(len(self.phase_ids)))

        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        owner = {}
        for i,row in enumerate(self.phase_ids):
            for profile in set(row):
                if profile in owner:
                    parent[root(i)] = root(owner[profile])
                else:
                    owner[profile] = i
        components = defaultdict(list)
        for i in range(len(parent)):
            components[root(i)].append(i)

        # Use the least path index in each actual equality class at each phase.
        labels = [None]*len(parent)
        for paths in components.values():
            period = lcm(*(len(self.phase_ids[i]) for i in paths))
            rows = {i:[] for i in paths}
            for r in range(period):
                leaders = {}
                for i in paths:
                    phases = self.phase_ids[i]
                    rows[i].append(leaders.setdefault(phases[r%len(phases)],i))
            for i in paths:
                labels[i] = period_word(rows[i])

        groups = defaultdict(list)
        for tree in self.forms:
            groups[tuple(sorted(root(i) for i in tree))].append(tree)
        fixed, varying = 0, []
        for group in groups.values():
            if len(group) == 1:
                fixed += 1
                continue
            period = lcm(*(len(labels[i]) for f in group for i in f))
            counts = []
            for r in range(period):
                keys = {tuple(sorted(labels[i][r%len(labels[i])] for i in f)) for f in group}
                counts.append(len(keys))
            cycle = period_word(counts)
            if len(cycle) == 1:
                fixed += cycle[0]
            else:
                varying.append(cycle)
        period = lcm(*(len(c) for c in varying))
        return {fixed+sum(c[r%len(c)] for c in varying) for r in range(period)}

    def short_counts(self, start):
        # At width w, j=0 and the first w-1 increments identify a finite leaf word.
        words = list(self.increments)
        prefixes = [0]*len(words)
        for w in range(1,self.cutoff):
            if w >= start:
                ids,values = {},[]
                for slope,period,phases in self.origins:
                    q,r = divmod(w,period)
                    z,k = phases[r]
                    values.append(ids.setdefault((z+q*slope,prefixes[k]),len(ids)))
                yield w,len({tuple(sorted(values[i] for i in f)) for f in self.forms})
            refinements = {}
            prefixes = [refinements.setdefault((k,ds[(w-1)%len(ds)]),len(refinements))
                        for k,ds in zip(prefixes,words)]


def verify(n):
    prof = Profiles(n)
    tail = prof.stable_counts()
    short = dict(prof.short_counts(n-1))
    counts = set(short.values()) | tail
    if len(counts) != 1:
        raise ValueError((n,short,tail))
    count = counts.pop()
    print(f'{n} blocks, width >= {n-1}: {count} unlabeled, {factorial(n)*count} labeled. '
          f'Periodic comparison starts at width {prof.cutoff}.',flush=True)


if __name__ == '__main__':
    for argument in sys.argv[1:] or ['3','4','5','6','7','8','9']:
        verify(int(argument))
