/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Runs of integers with a constant digit product: statements

For a positive integer `n` let `P n` be the product of its decimal digits, and iterate
`n ↦ n + P n`. If two successive terms have the same digit product, the iteration locally
follows an arithmetic progression: a *run* of `L` terms is a progression
`n, n + p, …, n + (L - 1) p` whose terms all have digit product `p > 0`, `p` being also the step.

Runs of three terms are the subject of OEIS A340907 (Bernard Schott, 2021), where the existence
of longer runs was asked. Runs of four terms were given by Sehoon Kim in 2026.

This file states facts about longer runs:

* `five_terms`: a run of five terms exists;
* `infinitely_many_five`: there are runs of five terms with arbitrarily large start
  (they all have the same step);
* `unbounded_steps_five`: there are runs of five terms with arbitrarily large step, by a rule due
  to Sehoon Kim;
* `six_terms`, `infinitely_many_six`, `unbounded_steps_six`: the same three facts for six terms;
* `seven_terms`, `infinitely_many_seven`, `unbounded_steps_seven`: the same three facts for seven
  terms;
* `Run.ten_dvd`: in a run of five terms or more, the digit product is a multiple of ten, so all
  the terms end with the same digit;
* `Run.length_le`: a run has at most 72 terms.

The theorems `P_zero` and `P_step` are only there to pin down the definition of `P`.
Whether a run of eight terms exists is not settled here.
-/

@[expose] public section

namespace DigitProduct

/-- Auxiliary recursion for `P`: the product of the decimal digits of `n`, computed with `fuel`
recursive calls. The empty product (`n = 0`, or no fuel left) is `1`. -/
def prodAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n = 0 then 1 else (n % 10) * prodAux fuel (n / 10)

/-- `P n` is the product of the decimal digits of `n`, written without leading zeros.
`n` recursive calls are always enough, so `P` is characterised by `P_zero` (the number zero is
given the empty product `1`; it is never used as a term of a run) and `P_step` (split off the
last digit). -/
def P (n : Nat) : Nat := prodAux n n

/-- `Run L n p`: the `L` integers `n, n + p, …, n + (L - 1) * p` are positive and all have digit
product `p`, with `p > 0`. Equivalently, `L` successive terms of the iteration `n ↦ n + P n`,
started at `n`, have the same positive digit product `p`. -/
def Run (L n p : Nat) : Prop := 0 < n ∧ 0 < p ∧ ∀ i, i < L → P (n + i * p) = p

/-- Convention for zero, which has no significant digit. -/
theorem P_zero : P 0 = 1 := by sorry

/-- `P` splits off the last decimal digit. With `P_zero`, this determines `P`. -/
theorem P_step (n : Nat) (h : n ≠ 0) : P n = (n % 10) * P (n / 10) := by sorry

/-- **A run of five terms.** The integers `677492519734578 + i * 22404211200`, for
`i = 0, 1, 2, 3, 4`, all have digit product `22404211200 = 2^9 * 3^6 * 5^2 * 7^4`. -/
theorem five_terms : Run 5 677492519734578 22404211200 := by sorry

/-- **There are infinitely many runs of five terms**: beyond any bound `N`, some `n` starts a run
of five terms (with digit product `22404211200`). -/
theorem infinitely_many_five : ∀ N, ∃ n, N < n ∧ Run 5 n 22404211200 := by sorry

/-- **The steps of runs of five terms are unbounded.** -/
theorem unbounded_steps_five : ∀ N, ∃ n p, N < p ∧ Run 5 n p := by sorry

/-- **A run of six terms.** The integers
`355555557718363769724543983115779999999 + i * 1594922521797752112000000000`, for
`i = 0, …, 5`, all have digit product `1594922521797752112000000000`, that is
`2^13 * 3^25 * 5^9 * 7^6`. -/
theorem six_terms : Run 6 355555557718363769724543983115779999999
    1594922521797752112000000000 := by sorry

/-- **There are infinitely many runs of six terms**: beyond any bound `N`, some `n` starts a run
of six terms (with the same digit product as above). -/
theorem infinitely_many_six :
    ∀ N, ∃ n, N < n ∧ Run 6 n 1594922521797752112000000000 := by sorry

/-- **The steps of runs of six terms are unbounded.** -/
theorem unbounded_steps_six : ∀ N, ∃ n p, N < p ∧ Run 6 n p := by sorry

/-- **A run of seven terms.** The integers
`2888888888889451723262541237693685632739895599999 + i * 73622030195060260751980206489600000`,
for `i = 0, …, 6`, all have digit product `73622030195060260751980206489600000`, that is
`2^53 * 3^27 * 5^5 * 7^3`. -/
theorem seven_terms : Run 7 2888888888889451723262541237693685632739895599999
    73622030195060260751980206489600000 := by sorry

/-- **There are infinitely many runs of seven terms**: beyond any bound `N`, some `n` starts a
run of seven terms (with the same digit product as above). -/
theorem infinitely_many_seven :
    ∀ N, ∃ n, N < n ∧ Run 7 n 73622030195060260751980206489600000 := by sorry

/-- **The steps of runs of seven terms are unbounded.** -/
theorem unbounded_steps_seven : ∀ N, ∃ n p, N < p ∧ Run 7 n p := by sorry

/-- **In a run of at least five terms, the digit product is a multiple of ten.** -/
theorem Run.ten_dvd {L n p : Nat} (h : Run L n p) (hL : 5 ≤ L) : p % 10 = 0 := by sorry

/-- **A run has at most 72 terms.** In particular there are no arbitrarily long runs. -/
theorem Run.length_le {L n p : Nat} (h : Run L n p) : L ≤ 72 := by sorry

end DigitProduct
