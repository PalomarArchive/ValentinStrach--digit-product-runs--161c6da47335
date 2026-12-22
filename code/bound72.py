"""Finite checks behind the bound L <= 72 (Theorem 4 of the note).

A run with product p = 10^k s (s not a multiple of 10) gives N_i = floor(n / 10^k) + i s with
N_0 >= s, no zero digit, and a constant digit product.
"""
from math import prod

def zero_free(x, m):
    """No zero among the last m digits of x (leading zeros count)."""
    return all(x // 10**j % 10 for j in range(m))

def longest(m, steps):
    """Longest progression b, b + s, ... whose last m digits never vanish, for steps s mod 10^m."""
    M = 10**m
    ok = [zero_free(x, m) for x in range(M)]
    best = (0, 0, 0)
    for s in steps:
        for b in range(M):
            if ok[b - s]:
                continue  # start only after a forbidden term
            l, x = 0, b
            while ok[x]:
                l += 1
                x = (x + s) % M
            best = max(best, (l, s, b))
    return best

v5 = lambda s: next(j for j in range(9) if s % 5**(j + 1))
if __name__ == "__main__":
    print("gcd(s, 10) = 1  :", longest(1, [1, 3, 7, 9]))
    print("v2(s) = 1       :", longest(2, [s for s in range(2, 100, 4) if s % 5]))
    print("v2(s) >= 2      :", longest(2, [s for s in range(4, 100, 4) if s % 5]))
    print("v5(s) = 1       :", longest(2, [s for s in range(5, 100, 10) if v5(s) == 1]))
    print("v5(s) = 2       :", longest(3, [s for s in range(25, 1000, 50) if v5(s) == 2]))
    print("v5(s) >= 3      :", longest(4, range(125, 10**4, 250)))
    # numbers too short for the digits used above: s <= N < 1000, equal nonzero products
    P = lambda n: prod(map(int, str(n)))
    best = (0, 0, 0)
    for N in range(1, 1000):
        for s in range(1, N + 1):
            if s % 10 and P(N):
                l = 1
                while P(N + l * s) == P(N):
                    l += 1
                best = max(best, (l, N, s))
    print("s <= N < 1000   :", best)
