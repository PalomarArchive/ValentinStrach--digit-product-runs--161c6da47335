"""Runs n, n + p, ..., n + (L-1)p whose terms all have digit product p.

runs(p, L, m) gives all starts n with at most m digits, for a fixed product p.
all_runs(L, m) tries every possible product p: the search is exhaustive.
Short and slow on purpose: meant to be read. Use minimum_check.cpp for large m.
"""

def P(n):
    product = 1
    for c in str(n):
        product *= int(c)
    return product

def runs(p, L, m):
    found = []

    def extend(position, n, carries, left):
        # digits chosen from right to left; left[i] is the product still needed from term n + i*p
        if all(r == 1 for r in left) and P(n) == p and all(P(n + i * p) == p for i in range(L)):
            found.append(n)
        if position == m:
            return
        for d in range(1, 10):
            r2, q2 = [], []
            for i in range(L):
                total = d + carries[i] + i * (p // 10**position % 10)
                c = total % 10
                if c == 0 or left[i] % c or left[i] // c > 9**(m - position):
                    break
                r2.append(total // 10)
                q2.append(left[i] // c)
            else:
                extend(position + 1, n + d * 10**position, r2, q2)

    extend(0, 0, [0] * L, [p] * L)
    return sorted(found)

def all_runs(L, m):
    products = [1]
    for q in (2, 3, 5, 7):
        products = [x * q**e for x in products for e in range(4 * m) if x * q**e <= 9**m]
    return sorted((n, p) for p in products for n in runs(p, L, m))
