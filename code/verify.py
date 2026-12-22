"""Quick checks of the claims with exact integers. Usage (from this folder): python3 verify.py"""
from math import prod
from pathlib import Path
from runs import runs, all_runs

P = lambda n: prod(map(int, str(n)))
def length(n):
    p, l = P(n), 0
    while p and P(n + l * p) == p:
        l += 1
    return l

assert P(677492519734578) == 22404211200 == 2**9 * 3**6 * 5**2 * 7**4
least = {2: 28, 3: 262713, 4: 4832865179, 5: 677492519734578}
for L, n in least.items():
    assert length(n) == L
assert all_runs(2, 3)[0][0] == 28 and all_runs(3, 6)[0][0] == 262713
assert runs(22404211200, 5, 15)[0] == 677492519734578
assert all(length(int("1" * r + "677492519734578")) == 5 for r in range(1, 40))
n, p = 677492519734578, 22404211200                      # Kim's rule for growing steps
for _ in range(20):
    n, p = 10 * (25 * 10**len(str(n)) + n) + 1, 10 * p
    assert P(n) == p and length(n) == 5
data = Path(__file__).parent.parent / "data"
five = [list(map(int, l.split())) for l in open(data / "five_term_starts_below_1e15.txt")]
assert len(five) == 20 and min(five, key=lambda x: x[1])[1] == least[5]
assert all(length(n) == l == 5 and P(n) == p for l, n, p in five)
four = [list(map(int, l.split())) for l in open(data / "four_term_starts_below_1e11.txt")]
assert len(four) == 411 and sum(n < 10**10 for n, _ in four) == 24
assert all(length(n) == 4 and P(n) == p for n, p in four)
cores = [list(map(int, l.split())) for l in open(data / "five_term_cores_t_9_to_14.txt")]
assert len(cores) == 1022
for l, t, s, B, Q in cores:
    assert len(str(s)) == t and s % 10 and [P(B + i * s) for i in range(5)] == [Q] * 5 != P(B + 5 * s)
print("all checks passed")
