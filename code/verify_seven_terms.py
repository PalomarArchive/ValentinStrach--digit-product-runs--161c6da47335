"""Checks a run of seven terms: n, n + p, ..., n + 6p all have digit product p, and n - p, n + 7p do not.
Also checks the core it comes from and that writing ones in front keeps the property.
Plain integer arithmetic, no dependency. Usage: python3 verify_seven_terms.py"""


def digit_product(n):
    p = 1
    for c in str(n):
        p *= int(c)
    return p


s = 736220301950602607519802064896          # step of the core, t = 30 digits
B = 4517232625412376936856327398955         # start of the core
Q = 8063672485478400000                     # common digit product of the core
assert s == 2**48 * 3**27 * 7**3 and len(str(s)) == 30
assert [digit_product(B + i * s) for i in range(8)] == [Q] * 7 + [digit_product(B + 7 * s)] != [Q] * 8

n = int("2" + "8" * 11 + "9" + str(B) + "9" * 5)
p = s * 10**5
assert n == 2888888888889451723262541237693685632739895599999 and len(str(n)) == 49
assert p == 73622030195060260751980206489600000 == 2**53 * 3**27 * 5**5 * 7**3
assert [digit_product(n + i * p) == p for i in range(-1, 8)] == [False] + [True] * 7 + [False]
B2 = 4517232627412376936856325398955        # second core of the same step: two digits exchanged
n2 = int("2" + "8" * 11 + "9" + str(B2) + "9" * 5)
assert [digit_product(n2 + i * p) == p for i in range(-1, 8)] == [False] + [True] * 7 + [False] and n < n2
for m in range(1, 21):
    assert all(digit_product(int("1" * m + str(n)) + i * p) == p for i in range(7))
for i in range(7):
    print(i + 1, n + i * p)
print("p =", p, "OK")
