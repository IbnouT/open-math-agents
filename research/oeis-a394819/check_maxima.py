"""Check maximum counts independently of the short-width and phase partition algorithms.

Usage: python3 check_maxima.py 8 9 10
The upper bound uses position profiles from all_widths. The lower bound
generates the actual words by the original operations at just one width.
"""
from functools import cache
from math import factorial
import sys

from all_widths import Profiles, period_word


def direct_count(n, width):
    def canonical(word):
        order = bytes(dict.fromkeys(word))
        return word.translate(bytes.maketrans(order, bytes(range(len(order)))))

    @cache
    def words(size):
        if size == 1:
            return {bytes(width)}
        outputs = set()
        for left in range(1, size):
            right = size - left
            move = bytes.maketrans(bytes(range(right)), bytes(range(left, size)))
            right_words = [w.translate(move) for w in words(right)]
            for a in words(left):
                for b in right_words:
                    outputs.add(a + b)
                    chunk, rem = divmod(max(left, right), min(left, right))
                    if rem:
                        continue
                    if left <= right:
                        mixed = b''.join(a[i:i+1] + b[i*chunk:(i+1)*chunk] for i in range(len(a)))
                    else:
                        mixed = b''.join(a[i*chunk:(i+1)*chunk] + b[i:i+1] for i in range(len(b)))
                    outputs.add(canonical(mixed))
        return outputs

    return len(words(n))


def verify_maximum(n):
    p = Profiles(n)
    ids = {}
    labels = [ids.setdefault(period_word(row), len(ids)) for row in p.phase_ids]
    upper = len({tuple(sorted(labels[i] for i in form)) for form in p.forms})
    lower = direct_count(n, n - 1)
    assert lower == upper, (n, lower, upper)
    print(f'{n} blocks: {lower} actual words at width {n-1}, {upper} global classes, '
          f'maximum {factorial(n)*upper}.', flush=True)


if __name__ == '__main__':
    for argument in sys.argv[1:] or ['8','9']:
        verify_maximum(int(argument))
