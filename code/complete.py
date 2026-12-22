"""From a core (B, s, Q) to the least start n = U B D built on it.

With p = 10^k s, D has k digits, U is any zero-free prefix, and P(U) P(D) = 10^k s / Q.
Reads lines "length t s B Q" (output of cores.cpp) on stdin; prints the 25 least starts.
Usage: python3 complete.py < ../data/five_term_cores_t_9_to_14.txt
"""
import sys
from math import prod
from itertools import combinations_with_replacement as cwr
P = lambda n: prod(map(int, str(n)))
def mini(v, k=None):
    """Least zero-free digit string with product v (exactly k digits if k is given), or None."""
    if v == 1 and k is None: return ""
    d = []
    for c in range(9, 1, -1):
        while v % c == 0: d.append(c); v //= c
    if v != 1: return None
    if k is not None:
        if len(d) > k: return None
        d += [1]*(k - len(d))
    return "".join(map(str, sorted(d)))
def divs(v):
    out = [1]
    for q in (2, 3, 5, 7):
        e = 0
        while v % q == 0: v //= q; e += 1
        out = [a*q**i for a in out for i in range(e+1)]
    return out
def length(n):
    p = P(n); k = 1
    while P(n + k*p) == p: k += 1
    return k
def starts(s, B, Q, L, kmax=14):
    best = None
    for k in range(kmax):
        if 10**k*s % Q: continue
        v = 10**k*s//Q
        w = v
        for q in (2, 3, 5, 7):
            while w % q == 0: w //= q
        if w != 1: continue
        for u in divs(v):
            D = mini(v//u, k) if k else ("" if v//u == 1 else None)
            U = mini(u)
            if D is None or U is None: continue
            n = int(U + str(B) + D)
            if best is None or n < best:
                p = P(n)
                assert p == 10**k*s
                if length(n) >= L: best = n
    return best
if __name__ == "__main__":
    r = []
    for l in sys.stdin:
        L, t, s, B, Q = map(int, l.split()[:5])
        n = starts(s, B, Q, L)
        r.append((n or 0, L, t, s, B, Q))
    r.sort(key=lambda x: (x[0] == 0, x[0]))
    for x in r[:25]: print(*x)
    print(len(r), "cores")
