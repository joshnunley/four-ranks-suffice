"""Exact certificate for three reported places. Python 3.10+, stdlib only.

Run from any directory beside three.json. Uses integers for every Bernstein
coefficient test. The first stage is a rational quadratic calculation.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import lcm
from pathlib import Path
import json

def quadratic(g, h, allowed):
    # Maximize the tail numerator on all subfaces of the specified face.
    r = F(1, 12)
    H = [[F(int(i != j), 1 + min(i,j)) for j in range(g+1)] for i in range(g+1)]
    d = [sum((r/(j+1) for j in range(i)), F(0)) for i in range(g+1)]
    if h:
        H[g][g] = F(h-1, 2*h)
        d[g] += r*(h-1)/4
    best = F(-1)
    for n in range(1, len(allowed)+1):
        for S in combinations(allowed, n):
            # Hx+d = mu 1,  sum x = 1
            A = [[H[i][j] for j in S] + [F(-1), -d[i]] for i in S]
            A.append([F(1)]*n + [F(0), F(1)])
            for j in range(n+1):
                i = next((i for i in range(j, n+1) if A[i][j]), None)
                if i is None:
                    break
                A[j], A[i] = A[i], A[j]
                A[j] = [u/A[j][j] for u in A[j]]
                for i in range(n+1):
                    if i != j:
                        A[i] = [u-A[i][j]*v for u,v in zip(A[i], A[j])]
            else:
                if all(a[-1] >= 0 for a in A[:-1]):
                    best = max(best,(A[-1][-1]+sum(d[i]*a[-1] for i,a in zip(S,A)))/2)
    return best / (1+r*(g+h))

def screen():
    assert F(1,4*9*10)+F(1,48) < F(2,7*12)
    failures = []
    for h in range(10):
        for g in range(4):
            for b in range(1 << g):
                S = [i for i in range(g) if (b >> i) & 1]
                k = h + len(S)
                if k == 0:
                    continue
                value = quadratic(g,h,S+([g] if h else []))
                if value >= F(2,7):
                    failures.append((g,h,tuple(i+1 for i in range(g) if i not in S)))
                    assert 4 <= k <= 8
    assert all(h < 9 for g,h,S in failures)
    print("Exceptional (displayed, omitted, inactive positions)", failures)

def hulls():
    # Vertices include the additional outsider weight as their last coordinate.
    for k in range(4,9):
        e = int(k <= 5)
        base = {}
        for i in range(1,k+1):
            for s in range(1+e):
                x = [F(1 + F(12,i)*(a<i),12+k+s)
                     for a in range(k)] + [F(s,12+k+s)]*e
                base[10*i+s] = x+[F(s if e else 1,12+k+s)]
        def mix(a,b,t):
            return [t*y+(1-t)*z for y,z in zip(base[a],base[b])]
        if k == 4:
            base[0] = [F(v,7) for v in [2,2,2,1,0,0]]
            yield k, {i:z for i,z in base.items() if i!=40}
            x = {i:z for i,z in base.items() if i!=30}
            u,v = (mix(i,40,F(1,4)) for i in (10,20))
            yield k, x | {40:u}
            yield k, x | {10:u,40:v}
            yield k, x | {10:u,20:v}
        elif k == 5:
            w = mix(40,50,F(1,2))
            yield k, base | {40:w}
            yield k, base | {50:w}
        else:
            yield k, base

def prefixes(n):
    # -1 is a distinct outsider at its maximum weight. Any omitted slots
    # are additional blank names (zero in both vectors) at the end.
    for g in range(4):
        for b in range(g+1):
            for positions in combinations(range(g),b):
                for ids in permutations(range(n),b):
                    I = [-1]*g
                    for j,a in zip(positions,ids):
                        I[j] = a
                    yield tuple(I)

def test(k,H,data):
    keys = sorted(H)
    n = len(H[keys[0]])-1
    den = lcm(*(v.denominator for x in H.values() for v in x))
    assert all(sum(x[:-1])==1 and min(x)>=0 for x in H.values())
    Q = {j:[int(u*den) for u in H[j]] for j in keys}
    pairs = list(combinations_with_replacement(keys,2))
    assert len(pairs)==len(data)
    P = {}
    for (i,j),row in zip(pairs,data):
        assert len(row)==n and all(type(t) is int and t>=0 for t in row)
        if i == j:
            assert sum(row)>0
        P[i,j] = row+[0]
    words = list(prefixes(n))
    count = equal = 0
    for T in combinations_with_replacement(keys,3):
        # U[a,b] is the sum of the three q_a p_b terms.
        U = [[0]*(n+1) for _ in range(n+1)]
        for j in range(3):
            q = Q[T[j]]
            p = P[T[:j]+T[j+1:]]
            for a,r in enumerate(q):
                for b,t in enumerate(p):
                    U[a][b] += r*t
        mass = sum(map(sum,U[:-1]))
        outsider = sum(U[-1])
        for I in words:
            M = mass + I.count(-1)*outsider
            tail = set(range(n)).difference(I)
            L = 3*sum(U[a][b] for a in tail for b in tail if a!=b)
            for i,a in enumerate(I):
                L += (12//(i+1)) * sum(v for b,v in enumerate(U[a]) if b not in I[:i+1])
            assert 7*L<=24*M,(k,T,I,L,M)
            if 7*L == 24*M:
                equal += 1
                assert T[1]==0, (k,T,I)
            count += 1
    print("k =",k, "pairs",len(data), "triples times prefixes",count,"equalities",equal)
    return count

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    screen()
    data = json.loads(Path(__file__).with_name("three.json").read_text())
    assert len(data)==len(list(hulls()))
    print("Total tested",sum(test(k,H,rows) for (k,H),rows in zip(hulls(),data)))
