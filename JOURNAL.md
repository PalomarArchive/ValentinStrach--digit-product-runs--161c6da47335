# Dated history

Times are UTC, 22 December 2026. The commit dates of this repository are later than the results: the work was first recorded in a private repository.

| Time | Step |
|---|---|
| before 18:40 | Direct scan: least starts 28, 262713, 4832865179; 24 four-term starts below 10^10, 411 below 10^11, no five-term start |
| 18:40 | Valentin Strach confirms the four-term minimum and the count 24 with a separately written program |
| about 18:43 | Core method: five-term run starting at 677492519734578 |
| 18:45 | Valentin Strach confirms the five terms |
| 18:57 | All cores of length five with at most 14 digits enumerated: least start 677492519734578 |
| 19:00 | Second exhaustive program, without the theory: 20 starts below 10^15, same minimum |
| 19:01 | Article published: <https://progresser-en-maths.com/produit-des-chiffres/> |
| 19:01 | No core of length six with 15 digits |
| 19:03 | First Lean version: five terms, infinity, multiple of 10, at most 100 terms |
| 19:12 | No core of length six with 16 digits: a six-term start has at least 18 digits |
| 19:15 | Bound lowered from 100 to 72, proved in Lean; unbounded steps added |
| 20:19 | No core of length six with 17 or 18 digits (`data/six_term_cores_t_17_18.log`): a six-term start has at least 20 digits |
| 20:52 | **First run of six terms.** The search at `t = 19` gives the core s = 1696058545166015625, B = 64763595789161881616, Q = 4740548198400, completed to n = 55555555555555647635957891618816165555555555557777 (50 digits), p = 16960585451660156250000000000000000 (`code/verify_six_terms.py`) |
| 20:54 | A second step at `t = 19`: s = 1594922521797752112, B = 18363769724543983115, Q = 592568524800, completed with k = 9 to n = 355555557718363769724543983115779999999 (39 digits), p = 1594922521797752112000000000 |
| 20:57 | Lean: existence of the run of six terms, infinity, unbounded steps |
| 22:12 | Search at `t = 19` complete (`data/six_term_cores_t_19.log`): six cores, three steps; none gives a start shorter than 39 digits. The least six-term start has between 21 and 39 digits |
| 23 Dec, 00:53 | Codex (OpenAI, for Valentin Strach) hands over a computation excluding every six-term start of at most 27 digits (`code/codex_bound/`) |
| 23 Dec, 01:25 | A separately written program (`code/six_term_bound.cpp`, Claude) confirms it (`data/six_term_bound/`). The least six-term start has between 28 and 39 digits |
| 22 Dec, 23:11 | Submitted to the Palomar registry by Valentin Strach (commit ed7bcdb) |
| 23 Dec, 01:34 | Problem "seven terms" submitted to Left to Solve by Valentin Strach (reference P-0127, under review) |
| 23 Dec, 01:39 | Release v1.0.0 by Valentin Strach, archived on Zenodo: DOI 10.5281/zenodo.25548799 (all versions 10.5281/zenodo.25548798) |
| 23 Dec, 02:39 | **First run of seven terms**, on Valentin Strach's computer, with `code/seven_term_cores.cpp`: core s = 736220301950602607519802064896 (t = 30), B = 4517232627412376936856325398955, Q = 8063672485478400000, completed to n = 2888888888889451723262741237693685632539895599999 (49 digits), p = 73622030195060260751980206489600000 |
| 23 Dec, 02:55 | Checked by a second, separately written script; Lean: existence, infinity and unbounded steps for seven terms (`seven_terms`, `infinitely_many_seven`, `unbounded_steps_seven`), accepted by the comparator |
| 23 Dec, 03:05 | A second core for the same step, B = 4517232625412376936856327398955 (two digits exchanged), gives a smaller start n = 2888888888889451723262541237693685632739895599999 (49 digits); it replaces the first one in the statements |
| 23 Dec, 04:57 | A third core, for another step of `t = 30` digits: s = 250519408302635609503265980416 = 2^44 3^25 7^5, B = 2692839931678715536226581992467, Q = 34835065137266688000, found on Valentin Strach's computer; completed to n = 2677888888882692839931678715536226581992467999 (**46 digits**), p = 250519408302635609503265980416000. Checked by two separately written scripts; it replaces the 49-digit run in the Lean statements (`seven_terms`, `infinitely_many_seven`, `unbounded_steps_seven`), accepted by the comparator |
| 23 Dec, 08:55 | Release v1.1.0 (tag on 63c635c) archived on Zenodo, DOI 10.5281/zenodo.25557351; README and CITATION.cff updated |
