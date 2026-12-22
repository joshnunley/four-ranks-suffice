"""Construct the nine hulls directly from Appendix D. No scores are exported."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path
import json
import sys


def vertices(k):
    extra = int(k <= 5)
    n = k + extra
    v = {}
    for s in range(extra + 1):
        for i in range(1, k + 1):
            z = [F(j <= k+s) + F(12, i) * (j <= i) for j in range(1, n+1)]
            z.append(F(s + 1 - extra))
            v[10*i+s] = tuple(x / (12+k+s) for x in z)
    return v


def hulls():
    def cut(i, j, left, right):
        return tuple((left*x + right*y)/(left+right) for x, y in zip(v[i], v[j]))

    v = vertices(4)
    v[0] = cut(30, 40, 4, 3)
    if v[0] != tuple(F(x, 7) for x in (2, 2, 2, 1, 0, 0)):
        raise ValueError("Q is inconsistent with its split")
    u, w = cut(10, 40, 1, 3), cut(20, 40, 1, 3)
    shared = {i: v[i] for i in (0, 11, 21, 31, 41)}
    yield shared | {10: v[10], 20: v[20], 30: v[30]}
    yield shared | {10: v[10], 20: v[20], 40: u}
    yield shared | {10: u, 20: v[20], 40: w}
    yield shared | {10: u, 20: w, 40: v[40]}
    v = vertices(5)
    midpoint = cut(40, 50, 1, 1)
    yield v | {40: midpoint}
    yield v | {50: midpoint}
    for k in range(6, 9):
        yield vertices(k)


def lines(data):
    if type(data) is not list or len(data) != 9:
        raise ValueError("expected nine hulls")
    for v, rows in zip(hulls(), data):
        keys = sorted(v)
        n = len(v[keys[0]]) - 1
        den = lcm(*(x.denominator for y in v.values() for x in y))
        yield [len(v), n, den]
        for i in keys:
            yield [x.numerator * (den // x.denominator) for x in v[i]]
        pairs = list(combinations_with_replacement(keys, 2))
        if type(rows) is not list or len(rows) != len(pairs):
            raise ValueError("wrong number of winning vectors")
        for row in rows:
            if type(row) is not list or len(row) != n or any(type(x) is not int or x < 0 for x in row):
                raise ValueError("invalid natural-number vector")
        table = dict(zip(pairs, rows))
        for i in keys:
            for j in keys:
                yield table[min(i, j), max(i, j)]


def write(target, data):
    with Path(target).open("w", encoding="ascii") as f:
        for row in lines(data):
            print(*row, file=f)


if __name__ == "__main__":
    write(sys.argv[1], json.loads(Path(__file__).with_name("three.json").read_text()))

