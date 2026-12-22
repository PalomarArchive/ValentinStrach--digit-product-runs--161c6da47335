// Second program for the core search of cores.cpp, written separately and with exact keys (no hashing).
// For each step s (7-smooth, not a multiple of 10, t digits) it finds all B < 10^(t+1), B >= s, such that
// B, B+s, ..., B+(L-1)s have the same nonzero digit product Q, with v3(Q) <= v3(s) and v7(Q) <= v7(s).
// Low and high halves are enumerated digit by digit; the exponent vectors of 2, 3, 5, 7 in term i minus
// those in term 0 must cancel between the halves. They are packed exactly in 128 bits (L <= 6).
// Build: g++ -O3 -march=native -o cores_exact cores_exact.cpp
// Usage: ./cores_exact L t [part nb [file]]   one line "length t s B Q" per core on stdout, summary on
// stderr. With a file of steps (one per line, any order), only these steps are searched.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
typedef unsigned __int128 u128;
typedef __int128 i128;

const int EXP2[10] = {0, 0, 1, 0, 2, 0, 1, 0, 3, 0};
const int EXP3[10] = {0, 0, 0, 1, 0, 0, 1, 0, 0, 2};
const int EXP5[10] = {0, 0, 0, 0, 0, 1, 0, 0, 0, 0};
const int EXP7[10] = {0, 0, 0, 0, 0, 0, 0, 1, 0, 0};

int L, T, max3, max7;
int step_digit[24];

// Exponent vector of digit c, packed as v2 + 2^7 v3 + 2^13 v5 + 2^18 v7. A sum of differences of such
// vectors over t+1 <= 20 digits has |v2| <= 60, |v3| <= 40, |v5| <= 20, |v7| <= 20, so it is zero as an
// integer only if all four exponents are zero; and it stays below 2^24, the spacing used between terms.
i128 unit(int c) {
    return EXP2[c] + ((i128)EXP3[c] << 7) + ((i128)EXP5[c] << 13) + ((i128)EXP7[c] << 18);
}
i128 weight[6][10];

struct State {
    int carry[6];
    int e3[6], e7[6];
    i128 key;
};
struct Low {
    i128 key;
    int64_t value;
    bool operator<(const Low& o) const { return key < o.key; }
};

map<vector<int>, vector<Low>> lows;

void low_half(int pos, int h, int64_t value, int64_t pow10, const State& st) {
    if (pos == h) {
        lows[vector<int>(st.carry, st.carry + L)].push_back({st.key, value});
        return;
    }
    for (int d = 1; d < 10; d++) {  // term 0 has digit d itself, so d = 0 is impossible
        State nx = st;
        bool ok = true;
        for (int i = 0; i < L && ok; i++) {
            int v = d + st.carry[i] + i * step_digit[pos];
            int c = v % 10;
            nx.carry[i] = v / 10;
            nx.e3[i] += EXP3[c];
            nx.e7[i] += EXP7[c];
            nx.key += weight[i][c];
            ok = c != 0 && nx.e3[i] <= max3 && nx.e7[i] <= max7;
        }
        if (ok) low_half(pos + 1, h, value + d * pow10, pow10 * 10, nx);
    }
}

i128 digit_product(i128 n) {
    i128 p = 1;
    for (; n; n /= 10) p *= (int)(n % 10);
    return p;
}
void put(i128 x) {
    if (x > 9) put(x / 10);
    putchar('0' + (int)(x % 10));
}

int valuation(i128 x, int q) { int v = 0; while (x % q == 0) { x /= q; v++; } return v; }

i128 S;
uint64_t found = 0, visited = 0;
size_t biggest = 0;

void check(int64_t high, int64_t shift, const vector<Low>& list, i128 key) {
    visited++;
    auto range = equal_range(list.begin(), list.end(), Low{-key, 0});
    for (auto it = range.first; it != range.second; ++it) {
        i128 B = (i128)high * shift + it->value, Q = digit_product(B);
        if (!Q) continue;
        int len = 1;
        while (digit_product(B + len * S) == Q) len++;
        if (len < L) { fprintf(stderr, "inconsistent match\n"); exit(1); }
        if (valuation(Q, 3) > max3 || valuation(Q, 7) > max7) continue;  // each half passed, the whole does not
        found++;
        printf("%d %d ", len, T); put(S); putchar(' '); put(B); putchar(' '); put(Q); putchar('\n');
    }
}

// done[i]: term i already ended (a leading zero was read); then only zeros may follow.
void high_half(int pos, int n, int64_t high, int64_t pow10, int64_t shift, const State& st, int done, const vector<Low>& list) {
    if (pos == n) {
        for (int i = 0; i < L; i++) if (st.carry[i]) return;  // would need more than t+1 digits
        check(high, shift, list, st.key);
        return;
    }
    for (int d = 0; d < 10; d++) {
        State nx = st;
        int dn = done;
        bool ok = true;
        for (int i = 0; i < L && ok; i++) {
            int v = d + st.carry[i] + i * step_digit[pos];
            int c = v % 10;
            nx.carry[i] = v / 10;
            if (c == 0) { dn |= 1 << i; continue; }
            nx.e3[i] += EXP3[c];
            nx.e7[i] += EXP7[c];
            nx.key += weight[i][c];
            ok = !(done >> i & 1) && nx.e3[i] <= max3 && nx.e7[i] <= max7;
        }
        if (ok) high_half(pos + 1, n, high + d * pow10, pow10 * 10, shift, nx, dn, list);
    }
}

int main(int argc, char** argv) {
    L = atoi(argv[1]); T = atoi(argv[2]);
    int part = argc > 3 ? atoi(argv[3]) : 0, nb = argc > 4 ? atoi(argv[4]) : 1;
    if (L < 2 || L > 6) return 2;
    // key = sum over i >= 1 of 2^(24 (i-1)) * (vector of term i - vector of term 0)
    for (int c = 1; c < 10; c++) {
        i128 total = 0;
        for (int i = 1; i < L; i++) {
            weight[i][c] = unit(c) * ((i128)1 << (24 * (i - 1)));
            total += weight[i][c];
        }
        weight[0][c] = -total;
    }
    i128 hi = 1;
    for (int i = 0; i < T; i++) hi *= 10;
    vector<i128> steps;
    for (i128 a = 1; a < hi; a *= 7) for (i128 b = a; b < hi; b *= 3) {
        for (i128 c = b; c < hi; c *= 2) if (c >= hi / 10) steps.push_back(c);
        for (i128 c = b * 5; c < hi; c *= 5) if (c >= hi / 10) steps.push_back(c);
    }
    sort(steps.begin(), steps.end());
    if (argc > 5) {
        steps.clear();
        FILE* f = fopen(argv[5], "r");
        char line[64];
        while (f && fscanf(f, "%63s", line) == 1) {
            i128 v = 0;
            for (char* q = line; *q; q++) v = v * 10 + (*q - '0');
            steps.push_back(v);
        }
    }
    int n = T + 1, h = (n + 1) / 2;
    int64_t shift = 1;
    for (int i = 0; i < h; i++) shift *= 10;
    for (size_t j = part; j < steps.size(); j += nb) {
        S = steps[j];
        max3 = valuation(S, 3); max7 = valuation(S, 7);
        i128 x = S;
        for (int i = 0; i < 24; i++) { step_digit[i] = (int)(x % 10); x /= 10; }
        lows.clear();
        State zero = {};
        low_half(0, h, 0, 1, zero);
        for (auto& entry : lows) {
            vector<Low>& list = entry.second;
            biggest = max(biggest, list.size());
            sort(list.begin(), list.end());
            State st = {};
            for (int i = 0; i < L; i++) st.carry[i] = entry.first[i];
            high_half(h, n, 0, 1, shift, st, 0, list);
        }
        fflush(stdout);
    }
    fprintf(stderr, "L=%d t=%d part %d/%d steps=%zu max_low=%zu high=%llu cores=%llu done\n", L, T, part, nb,
            steps.size(), biggest, (unsigned long long)visited, (unsigned long long)found);
}
