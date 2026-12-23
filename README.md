# Runs of integers with a constant digit product

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25548798.svg)](https://doi.org/10.5281/zenodo.25548798)

Archived on Zenodo: version 1.1.0 (seven terms, 46 digits), DOI [10.5281/zenodo.25557351](https://doi.org/10.5281/zenodo.25557351); version 1.0.0, DOI [10.5281/zenodo.25548799](https://doi.org/10.5281/zenodo.25548799); all versions, DOI [10.5281/zenodo.25548798](https://doi.org/10.5281/zenodo.25548798).

Let `P(n)` be the product of the decimal digits of `n`, and iterate `n -> n + P(n)`. A **run of length L** is a sequence of `L` successive terms with the same nonzero digit product `p`; it is then an arithmetic progression `n, n + p, ..., n + (L-1)p`.

Two-term and three-term runs are OEIS [A327750](https://oeis.org/A327750) and [A340907](https://oeis.org/A340907). In A340907 (2021) Bernard Schott asked whether longer runs exist. This repository contains runs of five, six and seven terms, the least starts for lengths 2 to 5, a proof that no run has more than 72 terms, and a Lean 4 formalisation.

| term | digit product |
|---:|---:|
| 677492519734578 | 22404211200 |
| 677514923945778 | 22404211200 |
| 677537328156978 | 22404211200 |
| 677559732368178 | 22404211200 |
| 677582136579378 | 22404211200 |
| 677604540790578 | 0 |

| term | digit product |
|---:|---:|
| 355555557718363769724543983115779999999 | 1594922521797752112000000000 |
| 355555557719958692246341735227779999999 | 1594922521797752112000000000 |
| 355555557721553614768139487339779999999 | 1594922521797752112000000000 |
| 355555557723148537289937239451779999999 | 1594922521797752112000000000 |
| 355555557724743459811734991563779999999 | 1594922521797752112000000000 |
| 355555557726338382333532743675779999999 | 1594922521797752112000000000 |
| 355555557727933304855330495787779999999 | 0 |

| term | digit product |
|---:|---:|
| 2677888888882692839931678715536226581992467999 | 250519408302635609503265980416000 |
| 2677888888882943359339981351145729847972883999 | 250519408302635609503265980416000 |
| 2677888888883193878748283986755233113953299999 | 250519408302635609503265980416000 |
| 2677888888883444398156586622364736379933715999 | 250519408302635609503265980416000 |
| 2677888888883694917564889257974239645914131999 | 250519408302635609503265980416000 |
| 2677888888883945436973191893583742911894547999 | 250519408302635609503265980416000 |
| 2677888888884195956381494529193246177874963999 | 250519408302635609503265980416000 |
| 2677888888884446475789797164802749443855379999 | 0 |

## Results and how each one is supported

| Statement | Support |
|---|---|
| There is a run of five terms, a run of six terms and a run of seven terms | proof by evaluation, **Lean** |
| For five, six and seven terms, there are infinitely many runs, with arbitrarily large starts, and with arbitrarily large steps | proof, **Lean** |
| In a run of five terms or more, `p` is a multiple of 10, so the last digit is constant | proof, **Lean** |
| A run has at most 72 terms (so there are no arbitrarily long runs) | proof with a finite check, **Lean** |
| Least starts for lengths 2, 3, 4, 5: 28, 262713, 4832865179, 677492519734578 | exhaustive computation, two separate programs; not in Lean |
| 24 starts of length four below 10^10, 411 below 10^11; 20 starts of length five below 10^15 | exhaustive computation; not in Lean |
| The least start of a run of six terms has between 28 and 39 digits: there is no core of length six for `t` up to 18, the six cores with `t = 19` (three steps) give no start shorter than the example, and no start has at most 27 digits when `t` is 20 to 26 | exhaustive computation (`cores.cpp` up to 16 digits, `cores_exact.cpp` from 17 to 19; for 20 to 26, two separately written programs: `code/codex_bound/` and `code/six_term_bound.cpp`); not in Lean |
| The run of seven terms comes from a core of `t = 30` digits: s = 250519408302635609503265980416 = 2^44 3^25 7^5, B = 2692839931678715536226581992467, seven terms with digit product Q = 34835065137266688000; completed to 46 digits, the least start for this core. An earlier core of the same length, s = 736220301950602607519802064896 = 2^48 3^27 7^3, gave a run of 49 digits starting at 2888888888889451723262541237693685632739895599999 | search `code/seven_term_cores.cpp`, not exhaustive; cores and completions checked by `code/verify_seven_terms.py` |

**Open:** is there a run of eight terms? What is the maximal length (it lies between 7 and 72)? What are the least starts of runs of six and of seven terms?

To our knowledge no run of five, six or seven terms had been published before. See [PRIOR_WORK.md](PRIOR_WORK.md) for what was searched and what could not be. The work has not been peer reviewed.

## Contents

- [`note/digit-product-runs.pdf`](note/digit-product-runs.pdf): the note, with all proofs (5 pages).
- `Challenge.lean`: the statements, with definitions, to be read on their own. `Solution.lean`, `DigitProduct.lean`: the proofs. Core Lean only, no Mathlib.
- `code/`: search and checking programs. `data/`: their output.
- [JOURNAL.md](JOURNAL.md): dated history of the results.

## Reproduce

```sh
lake build                      # Lean 4.36.0, about 30 s
lake comparator                 # compares Solution with Challenge, checks the axioms (needs bubblewrap)

cd code
python3 verify.py               # checks every number quoted here, about 1 min
python3 verify_six_terms.py     # the run of six terms, with a minimal self-contained script
python3 verify_seven_terms.py   # the run of seven terms, same kind of script
python3 bound72.py              # the finite checks behind the bound 72, 1 s
g++ -O3 -march=native -o cores cores.cpp
./cores 5 9                     # the core of the five-term run, under 1 s
g++ -O3 -march=native -o minimum_check minimum_check.cpp
./minimum_check 5 15            # the minimum for five terms, exhaustive (split with "part nb")
g++ -O3 -march=native -o cores_exact cores_exact.cpp
echo 1594922521797752112 > step
./cores_exact 6 19 0 1 step     # the core of the six-term run, under 1 min (the full search at 19 digits takes hours)
```

The full five-term minimum takes about half an hour of CPU time in total, and the search for cores of length six with `cores_exact` about 40 minutes for `t = 17` and longer for `t = 18`.

## How the Lean proof goes

The runs of five, six and seven terms are evaluated by the kernel. The infinite families come from two rules on decimal blocks: writing ones in front, and writing `25` in front and `1` behind (the second rule is due to Sehoon Kim). For the bound, write `p = 10^k s` with `s` not divisible by ten and drop the last `k` digits, which are constant. The remaining numbers form a progression of step `s` without any zero digit, and with a constant digit product. According to whether 25 or 125 divides `s`, the kernel checks that one of the last four digits vanishes within 73 terms; the few numbers too short for this are checked directly. The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Contributions and use of AI

**Valentin Strach** (Progresser en maths) chose and directed the work, asked for the infinite family and for a proof of minimality, confirmed the four-term minimum, the count 24 and the digit products of the five-term run with separately written programs, and made a separate bibliographic search. He is responsible for this repository.

**Claude Opus 5.6** (Anthropic), working as an agent under his direction, designed and wrote the search programs, found the runs of five and six terms, and wrote the proofs, the Lean code and the texts. It wrote `code/six_term_bound.cpp`, the second check of the 28-digit bound. It wrote `code/seven_term_cores.cpp`, a parallel version of Codex's search program, and the ranking of the steps to try; the run of seven terms was found with it on Valentin Strach's computer.

**Codex** (OpenAI), working as an agent for Valentin Strach, reproduced the six products and the six cores with `t = 19` with its own programs, and first proved by computation that no six-term start has at most 27 digits (`code/codex_bound/`). Its meet-in-the-middle search for cores, in four blocks, is the method of `code/seven_term_cores.cpp`.

Earlier work this builds on: Bernard Schott, David A. Corneth, Amiram Eldar and Michel Marcus (OEIS A327750, A340907); Sehoon Kim, [digit-product-chains](https://github.com/sehoon-prolly/digit-product-chains) (runs of four terms, the rule for growing steps, Lean proof).

An article in French for a general audience: <https://progresser-en-maths.com/produit-des-chiffres/>.

## Licence

Apache-2.0 for the whole repository (see [LICENSE](LICENSE)). To cite, see [CITATION.cff](CITATION.cff).
