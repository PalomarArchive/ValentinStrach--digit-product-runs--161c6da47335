"""Checks a run of six terms: n, n + p, ..., n + 5p all have digit product p, and n + 6p does not.
Also checks the core it comes from, a second run with 50 digits, and that writing ones in front keeps the
property. Plain integer arithmetic, no dependency."""


def digit_product(n):
    p = 1
    for c in str(n):
        p *= int(c)
    return p


def is_run_of_six(n, p):
    return [digit_product(n + i * p) == p for i in range(-1, 7)] == [False] + [True] * 6 + [False]


n, p = 355555557718363769724543983115779999999, 1594922521797752112000000000
s, B, Q = 1594922521797752112, 18363769724543983115, 592568524800
assert p == s * 10**9 == 2**13 * 3**25 * 5**9 * 7**6 and len(str(n)) == 39
assert str(n) == "3555555577" + str(B) + "779999999"
assert all(digit_product(B + i * s) == Q for i in range(6))
assert is_run_of_six(n, p)
assert is_run_of_six(55555555555555647635957891618816165555555555557777, 1696058545166015625 * 10**16)  # found first
for m in range(1, 21):
    assert all(digit_product(int("1" * m + str(n)) + i * p) == p for i in range(6))
for i in range(6):
    print(i + 1, n + i * p)
print("p =", p, "OK")
