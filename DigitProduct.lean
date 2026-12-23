/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Runs of integers with a constant digit product: proofs

Core Lean 4 only, no Mathlib. The statements of record are in `Challenge.lean`.
See `README.md` for the informal account.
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

theorem prodAux_eq : ∀ f g n, n ≤ f → n ≤ g → prodAux f n = prodAux g n := by
  intro f
  induction f with
  | zero => intro g n h _; have : n = 0 := by omega
            subst this; cases g <;> simp [prodAux]
  | succ f ih =>
    intro g n h1 h2
    cases g with
    | zero => have : n = 0 := by omega
              subst this; simp [prodAux]
    | succ g =>
      by_cases hn : n = 0
      · simp [prodAux, hn]
      · simp only [prodAux, hn, ite_false]
        rw [ih g (n / 10) (by omega) (by omega)]

theorem P_zero : P 0 = 1 := rfl

/-- Recursion on the last digit. -/
theorem P_step (n : Nat) (h : n ≠ 0) : P n = (n % 10) * P (n / 10) := by
  unfold P
  cases n with
  | zero => exact absurd rfl h
  | succ m =>
    simp only [prodAux, h, ite_false]
    rw [prodAux_eq m ((m + 1) / 10) ((m + 1) / 10) (by omega) (Nat.le_refl _)]

/-- The last digit divides the digit product. -/
theorem last_dvd (n : Nat) (h : n ≠ 0) : n % 10 ∣ P n := ⟨_, P_step n h⟩

/-- Writing `a` in front of a number `m` with exactly `k + 1` digits multiplies the digit products. -/
theorem P_append (a : Nat) : ∀ k m, 10 ^ k ≤ m → m < 10 ^ (k + 1) → P (a * 10 ^ (k + 1) + m) = P a * P m := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2
    simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one] at *
    rw [P_step (a * 10 + m) (by omega), P_step m (by omega)]
    rw [show (a * 10 + m) % 10 = m by omega, show (a * 10 + m) / 10 = a by omega,
      show m % 10 = m by omega, show m / 10 = 0 by omega, P_zero, Nat.mul_one, Nat.mul_comm]
  | succ k ih =>
    intro m h1 h2
    have e1 : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have e2 : 10 ^ (k + 1 + 1) = 10 * 10 ^ (k + 1) := by rw [Nat.pow_succ 10 (k + 1), Nat.mul_comm]
    have hp : 0 < 10 ^ k := Nat.pow_pos (by decide)
    have e3 : a * 10 ^ (k + 1 + 1) = 10 * (a * 10 ^ (k + 1)) := by rw [e2, Nat.mul_left_comm]
    generalize a * 10 ^ (k + 1) = A at *
    rw [P_step (a * 10 ^ (k + 1 + 1) + m) (by omega), P_step m (by omega)]
    rw [show (a * 10 ^ (k + 1 + 1) + m) % 10 = m % 10 by omega,
      show (a * 10 ^ (k + 1 + 1) + m) / 10 = A + m / 10 by omega,
      ih (m / 10) (by omega) (by omega), Nat.mul_left_comm]

/-- The run of five terms. -/
theorem five_terms : Run 5 677492519734578 22404211200 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

/-- The repunit `11…1` with `r` ones. -/
def ones : Nat → Nat
  | 0 => 0
  | r + 1 => 10 * ones r + 1

theorem P_ones : ∀ r, P (ones r) = 1 := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ones, P_step _ (by omega), show (10 * ones r + 1) % 10 = 1 by omega,
      show (10 * ones r + 1) / 10 = ones r by omega, ih]

theorem le_ones : ∀ r, r ≤ ones r := by
  intro r
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => rw [ones]; omega

/-- A run all of whose terms have exactly `k + 1` digits stays a run after writing `r` ones in front. -/
theorem Run.ones_append {L n p k : Nat} (h : Run L n p)
    (h1 : 10 ^ k ≤ n) (h2 : ∀ i, i < L → n + i * p < 10 ^ (k + 1)) (r : Nat) :
    Run L (ones r * 10 ^ (k + 1) + n) p := by
  refine ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_left _ _), h.2.1, fun i hi => ?_⟩
  rw [Nat.add_assoc, P_append (ones r) k (n + i * p) (Nat.le_trans h1 (Nat.le_add_right _ _)) (h2 i hi),
    P_ones, Nat.one_mul]
  exact h.2.2 i hi

/-- There are arbitrarily large starts of runs of five terms: infinitely many such runs. -/
theorem infinitely_many_five : ∀ N, ∃ n, N < n ∧ Run 5 n 22404211200 := by
  intro N
  refine ⟨ones (N + 1) * 10 ^ (14 + 1) + 677492519734578,
    ?_, five_terms.ones_append (k := 14) (by decide) (fun i hi => by omega) (N + 1)⟩
  have := le_ones (N + 1)
  omega

/-- Writing `25` before and `1` after a number of `k + 1` digits multiplies its digit product
by ten. This is Sehoon Kim's rule for growing steps. -/
theorem P_wrap {k m : Nat} (h1 : 10 ^ k ≤ m) (h2 : m < 10 ^ (k + 1)) :
    P (10 * (25 * 10 ^ (k + 1) + m) + 1) = 10 * P m := by
  have a := P_append (25 * 10 ^ (k + 1) + m) 0 1 (by decide) (by decide)
  have b := P_append 25 k m h1 h2
  have c : P 1 = 1 := rfl
  have d : P 25 = 10 := rfl
  rw [b, c, d, Nat.mul_one] at a
  rw [Nat.mul_comm 10 (25 * 10 ^ (k + 1) + m)]
  simpa using a

/-- A run of `L` terms of `k + 1` digits yields, by repeated wrapping, runs of `L` terms with
arbitrarily large step. -/
theorem Run.unbounded_steps {L n₀ p₀ k₀ : Nat} (h₀ : Run (L + 1) n₀ p₀)
    (h1₀ : 10 ^ k₀ ≤ n₀) (h2₀ : n₀ + L * p₀ < 10 ^ (k₀ + 1)) :
    ∀ N, ∃ n p, N < p ∧ Run (L + 1) n p := by
  have main : ∀ N, ∃ k n p, N < p ∧ 10 ^ k ≤ n ∧ n + L * p < 10 ^ (k + 1) ∧ Run (L + 1) n p := by
    intro N
    induction N with
    | zero => exact ⟨k₀, n₀, p₀, h₀.2.1, h1₀, h2₀, h₀⟩
    | succ N ih =>
      obtain ⟨k, n, p, hN, h1, h2, hn, hp, hr⟩ := ih
      have e2 : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have e3 : 10 ^ (k + 3) = 1000 * 10 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
      have e4 : 10 ^ (k + 4) = 10000 * 10 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
      have e5 : L * (10 * p) = 10 * (L * p) := Nat.mul_left_comm _ _ _
      refine ⟨k + 3, 10 * (25 * 10 ^ (k + 1) + n) + 1, 10 * p, by omega, by omega,
        by rw [show k + 3 + 1 = k + 4 by omega]; omega, by omega, by omega, ?_⟩
      intro i hi
      have hip : i * p ≤ L * p := Nat.mul_le_mul_right p (by omega)
      have e : 10 * (25 * 10 ^ (k + 1) + n) + 1 + i * (10 * p)
          = 10 * (25 * 10 ^ (k + 1) + (n + i * p)) + 1 := by
        rw [Nat.mul_left_comm i 10 p]; omega
      rw [e, P_wrap (by omega) (by omega), hr i hi]
  intro N
  obtain ⟨_, n, p, h, _, _, r⟩ := main N
  exact ⟨n, p, h, r⟩

/-- **Runs of five terms with arbitrarily large step.** -/
theorem unbounded_steps_five : ∀ N, ∃ n p, N < p ∧ Run 5 n p :=
  five_terms.unbounded_steps (k₀ := 14) (by decide) (by decide)

/-- The run of six terms. -/
theorem six_terms : Run 6 355555557718363769724543983115779999999
    1594922521797752112000000000 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

/-- There are arbitrarily large starts of runs of six terms: infinitely many such runs. -/
theorem infinitely_many_six :
    ∀ N, ∃ n, N < n ∧ Run 6 n 1594922521797752112000000000 := by
  intro N
  refine ⟨ones (N + 1) * 10 ^ (38 + 1) + 355555557718363769724543983115779999999,
    ?_, six_terms.ones_append (k := 38) (by decide) (fun i hi => by omega) (N + 1)⟩
  have := le_ones (N + 1)
  omega

/-- **Runs of six terms with arbitrarily large step.** -/
theorem unbounded_steps_six : ∀ N, ∃ n p, N < p ∧ Run 6 n p :=
  six_terms.unbounded_steps (k₀ := 38) (by decide) (by decide)

/-- The run of seven terms. -/
theorem seven_terms : Run 7 2888888888889451723262541237693685632739895599999
    73622030195060260751980206489600000 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl

/-- There are arbitrarily large starts of runs of seven terms: infinitely many such runs. -/
theorem infinitely_many_seven :
    ∀ N, ∃ n, N < n ∧ Run 7 n 73622030195060260751980206489600000 := by
  intro N
  refine ⟨ones (N + 1) * 10 ^ (48 + 1) + 2888888888889451723262541237693685632739895599999,
    ?_, seven_terms.ones_append (k := 48) (by decide) (fun i hi => by omega) (N + 1)⟩
  have := le_ones (N + 1)
  omega

/-- **Runs of seven terms with arbitrarily large step.** -/
theorem unbounded_steps_seven : ∀ N, ∃ n p, N < p ∧ Run 7 n p :=
  seven_terms.unbounded_steps (k₀ := 48) (by decide) (by decide)

/-- The common product of a run of at least two terms is even. -/
theorem Run.even {L n p : Nat} (h : Run L n p) (hL : 2 ≤ L) : p % 2 = 0 := by
  have h0 := h.2.2 0 (by omega)
  have h1 := h.2.2 1 (by omega)
  have hp := h.2.1
  have hn := h.1
  have d0 := last_dvd (n + 0 * p) (by omega)
  have d1 := last_dvd (n + 1 * p) (by omega)
  rw [h0] at d0
  rw [h1] at d1
  rcases Nat.mod_two_eq_zero_or_one p with e | e
  · exact e
  · exfalso
    obtain ⟨a, ha⟩ := d0
    obtain ⟨b, hb⟩ := d1
    have o0 : ((n + 0 * p) % 10) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one ((n + 0 * p) % 10) with z | z
      · have : p % 2 = 0 := by rw [ha, Nat.mul_mod, z, Nat.zero_mul]
        omega
      · exact z
    have o1 : ((n + 1 * p) % 10) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one ((n + 1 * p) % 10) with z | z
      · have : p % 2 = 0 := by rw [hb, Nat.mul_mod, z, Nat.zero_mul]
        omega
      · exact z
    omega

theorem digit_zero_or_five : ∀ a r : Fin 10, r.val % 2 = 0 → r.val ≠ 0 →
    ∃ i : Fin 5, (a.val + i.val * r.val) % 10 = 0 ∨ (a.val + i.val * r.val) % 10 = 5 := by decide

/-- The common product of a run of at least five terms is a multiple of ten. -/
theorem Run.ten_dvd {L n p : Nat} (h : Run L n p) (hL : 5 ≤ L) : p % 10 = 0 := by
  have ev := h.even (by omega)
  have hp := h.2.1
  have hn := h.1
  have key : ∀ i, i < 5 → (n + i * p) % 10 ≠ 0 ∧ ((n + i * p) % 10 = 5 → p % 5 = 0) := by
    intro i hi
    have d := last_dvd (n + i * p) (by omega)
    rw [h.2.2 i (by omega)] at d
    constructor
    · intro z; rw [z] at d; have := Nat.eq_zero_of_zero_dvd d; omega
    · intro z; rw [z] at d; exact Nat.mod_eq_zero_of_dvd d
  by_cases z : p % 10 = 0
  · exact z
  · exfalso
    obtain ⟨i, hi⟩ := digit_zero_or_five ⟨n % 10, by omega⟩ ⟨p % 10, by omega⟩
      (show p % 10 % 2 = 0 by omega) z
    have e : (n + i.val * p) % 10 = (n % 10 + i.val * (p % 10)) % 10 := by
      simp [Nat.add_mod, Nat.mul_mod]
    have k := key i.val i.isLt
    rw [e] at k
    rcases hi with hi | hi
    · exact k.1 hi
    · have := k.2 hi
      omega

/-- Hence the last digit is the same in all terms. -/
theorem Run.last_digit {L n p : Nat} (h : Run L n p) (hL : 5 ≤ L) (i : Nat) : (n + i * p) % 10 = n % 10 := by
  have := h.ten_dvd hL
  rw [Nat.add_mod, Nat.mul_mod, this, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

/-- A zero digit below the leading digit makes the digit product vanish. -/
theorem P_zero_digit : ∀ T n, (n / 10 ^ T) % 10 = 0 → n / 10 ^ T ≠ 0 → P n = 0 := by
  intro T
  induction T with
  | zero =>
    intro n h1 h2
    rw [Nat.pow_zero, Nat.div_one] at *
    rw [P_step n h2, h1, Nat.zero_mul]
  | succ T ih =>
    intro n h1 h2
    have e : n / 10 ^ (T + 1) = n / 10 / 10 ^ T := by rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [e] at h1 h2
    have hn : n ≠ 0 := by
      intro z; subst z; exact h2 (by simp)
    rw [P_step n hn, ih (n / 10) h1 h2, Nat.mul_zero]


theorem mul_le_nine {d m : Nat} (h : d < 10) : d * m ≤ 9 * m := Nat.mul_le_mul_right m (by omega)

/-- The digit product of a positive integer is at most the integer. -/
theorem P_le : ∀ n, 0 < n → P n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rw [P_step n (by omega)]
    by_cases h : n < 10
    · rw [show n / 10 = 0 by omega, P_zero]; omega
    · have a := ih (n / 10) (by omega) (by omega)
      have b := mul_le_nine (d := n % 10) (m := P (n / 10)) (by omega)
      omega

/-- Every positive integer is `10^k * s` with `s` not divisible by ten. -/
theorem exists_core (p : Nat) (hp : 0 < p) : ∃ k s, p = s * 10 ^ k ∧ s % 10 ≠ 0 := by
  induction p using Nat.strongRecOn with
  | _ p ih =>
    by_cases h : p % 10 = 0
    · obtain ⟨k, s, h1, h2⟩ := ih (p / 10) (by omega) (by omega)
      refine ⟨k + 1, s, ?_, h2⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← h1]; omega
    · exact ⟨0, p, by simp, h⟩

/-- Product of the `k` last digits (leading zeros included). -/
def low : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (x % 10) * low k (x / 10)

theorem P_split : ∀ k n, n / 10 ^ k ≠ 0 → P n = low k n * P (n / 10 ^ k) := by
  intro k
  induction k with
  | zero => intro n _; rw [low, Nat.pow_zero, Nat.div_one, Nat.one_mul]
  | succ k ih =>
    intro n h
    have e : n / 10 ^ (k + 1) = n / 10 / 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [e] at h ⊢
    have hn : n ≠ 0 := by intro z; subst z; exact h (by simp)
    rw [P_step n hn, ih (n / 10) h, low, Nat.mul_assoc]

theorem low_add : ∀ k n m, low k (n + m * 10 ^ k) = low k n := by
  intro k
  induction k with
  | zero => intro n m; rfl
  | succ k ih =>
    intro n m
    have e : m * 10 ^ (k + 1) = 10 * (m * 10 ^ k) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    rw [e, low, low, show (n + 10 * (m * 10 ^ k)) % 10 = n % 10 by omega,
      show (n + 10 * (m * 10 ^ k)) / 10 = n / 10 + m * 10 ^ k by omega, ih]

/-! ### Finite checks (evaluated by the kernel) -/

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec {f : Nat → Bool} : ∀ {n}, allBelow f n = true → ∀ m, m < n → f m = true := by
  intro n
  induction n with
  | zero => intro _ m hm; omega
  | succ n ih =>
    intro h m hm
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : m = n
    · subst e; exact h.1
    · exact ih h.2 m (by omega)

/-- `x` has a zero among its last two digits. -/
def z2 (x : Nat) : Bool := Nat.beq (x % 10) 0 || Nat.beq (x / 10 % 10) 0

/-- Some `z (b + j * s)` with `i ≤ j < i + f` holds. -/
def hitsFrom (z : Nat → Bool) (s b : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, i => z (b + i * s) || hitsFrom z s b f (i + 1)

theorem hitsFrom_spec {z : Nat → Bool} {s b : Nat} : ∀ {f i}, hitsFrom z s b f i = true →
    ∃ j, j < i + f ∧ z (b + j * s) = true := by
  intro f
  induction f with
  | zero => intro i h; exact absurd h (by simp [hitsFrom])
  | succ f ih =>
    intro i h
    rw [hitsFrom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨i, by omega, h⟩
    · obtain ⟨j, h1, h2⟩ := ih h
      exact ⟨j, by omega, h2⟩

/-- Step not divisible by 25: a zero appears among the last two digits. -/
def c2 : Bool := allBelow (fun s => Nat.beq (s % 10) 0 || Nat.beq (s % 25) 0 ||
  allBelow (fun b => hitsFrom z2 s b 73 0) 100) 100
/-- Step `25 * u`, `u` odd and not divisible by 5: the hundreds digit vanishes. -/
def c3 : Bool := allBelow (fun j => Nat.beq (j % 5) 2 ||
  allBelow (fun q => hitsFrom (fun m => Nat.ble (m % 40) 3) (2 * j + 1) q 73 0) 40) 20
/-- Step `125 * u`, `u` odd: the thousands digit vanishes. -/
def c4 : Bool := allBelow (fun j =>
  allBelow (fun q => hitsFrom (fun m => Nat.ble (m % 80) 7) (2 * j + 1) q 73 0) 80) 40

/-- The numbers `n, n + s, n + 2s, n + 3s` have four equal nonzero digit products. -/
def fourEqual (n s : Nat) : Bool := !(Nat.beq (P n) 0) && Nat.beq (P (n + s)) (P n) &&
  Nat.beq (P (n + 2 * s)) (P n) && Nat.beq (P (n + 3 * s)) (P n)
/-- The few pairs with `s ≤ n < 1000` that the checks on the last digits do not cover. -/
def c6 : Bool := allBelow (fun n => allBelow (fun s => Nat.beq (s % 10) 0 || !(fourEqual n s)) 10) 10
def c7 : Bool := allBelow (fun n => allBelow (fun j => Nat.beq (25 * j % 10) 0 || !(fourEqual n (25 * j))) 4) 100
def c8 : Bool := allBelow (fun n => allBelow (fun j => Nat.beq (125 * j % 10) 0 || !(fourEqual n (125 * j))) 8) 1000

theorem c2_true : c2 = true := by decide +kernel
theorem c3_true : c3 = true := by decide +kernel
theorem c4_true : c4 = true := by decide +kernel
theorem c6_true : c6 = true := by decide +kernel
theorem c7_true : c7 = true := by decide +kernel
theorem c8_true : c8 = true := by decide +kernel

theorem fourEqual_of {n s : Nat} (h0 : P n ≠ 0) (h1 : P (n + s) = P n) (h2 : P (n + 2 * s) = P n)
    (h3 : P (n + 3 * s) = P n) : fourEqual n s = true := by
  unfold fourEqual
  rw [h1, h2, h3]
  have a : Nat.beq (P n) 0 = false := by
    cases e : Nat.beq (P n) 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h0
  simp [a]

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-- **A run has at most 72 terms.** -/
theorem Run.length_le {L n p : Nat} (h : Run L n p) : L ≤ 72 := by
  by_cases hL : L ≤ 72
  · exact hL
  exfalso
  obtain ⟨hn, hp, hr⟩ := h
  obtain ⟨k, s, hps, hs⟩ := exists_core p hp
  have h10 : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hpn : p ≤ n := by
    have := hr 0 (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at this
    rw [← this]; exact P_le n hn
  -- `N + i * s` is the `i`-th term without its last `k` digits
  generalize hN : n / 10 ^ k = N
  have hsN : s ≤ N := by
    rw [← hN, Nat.le_div_iff_mul_le h10, ← hps]; exact hpn
  have term : ∀ i, n + i * p = n + (i * s) * 10 ^ k := by intro i; rw [hps, Nat.mul_assoc]
  have quot : ∀ i, (n + i * p) / 10 ^ k = N + i * s := by
    intro i; rw [term, Nat.add_mul_div_right _ _ h10, hN]
  -- no digit of a term vanishes
  have nz : ∀ i T, i < 73 → (N + i * s) / 10 ^ T ≠ 0 → (N + i * s) / 10 ^ T % 10 ≠ 0 := by
    intro i T hi h1 h2
    have e : (n + i * p) / 10 ^ (k + T) = (N + i * s) / 10 ^ T := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, quot]
    have := P_zero_digit (k + T) (n + i * p) (by rw [e]; exact h2) (by rw [e]; exact h1)
    rw [hr i (by omega)] at this
    omega
  -- the products of the parts above the last `k` digits agree
  have four : fourEqual N s = true := by
    have sp : ∀ i, i < 73 → p = low k n * P (N + i * s) := by
      intro i hi
      have q := P_split k (n + i * p) (by rw [quot]; omega)
      rw [hr i (by omega), quot, term, low_add] at q
      exact q
    have q0 := sp 0 (by omega)
    rw [Nat.zero_mul, Nat.add_zero] at q0
    have lp : 0 < low k n := by
      rcases Nat.eq_zero_or_pos (low k n) with z | z
      · rw [z, Nat.zero_mul] at q0; omega
      · exact z
    have eq : ∀ i, i < 73 → P (N + i * s) = P N := by
      intro i hi
      have := sp i hi
      rw [q0] at this
      exact (Nat.eq_of_mul_eq_mul_left lp this).symm
    have e1 := eq 1 (by omega)
    rw [Nat.one_mul] at e1
    refine fourEqual_of ?_ e1 (eq 2 (by omega)) (eq 3 (by omega))
    intro z; rw [z, Nat.mul_zero] at q0; omega
  by_cases d25 : s % 25 = 0
  · by_cases d125 : s % 125 = 0
    · by_cases big : N < 1000
      · -- finitely many small cases
        have c := allBelow_spec c8_true N big
        have c' := allBelow_spec c (s / 125) (by omega)
        rw [show 125 * (s / 125) = s by omega, four, beq_false hs] at c'
        exact absurd c' (by decide)
      · have c := allBelow_spec c4_true (s / 250 % 40) (by omega)
        have c' := allBelow_spec c (N / 125 % 80) (by omega)
        obtain ⟨i, hi, hz⟩ := hitsFrom_spec c'
        have hz' : (N / 125 % 80 + i * (2 * (s / 250 % 40) + 1)) % 80 ≤ 7 := Nat.le_of_ble_eq_true hz
        have key : (N / 125 + i * (s / 125)) % 80 ≤ 7 := by
          have e : (2 * (s / 250 % 40) + 1) % 80 = (s / 125) % 80 := by omega
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, e, ← Nat.mul_mod, ← Nat.add_mod] at hz'
          exact hz'
        have e : N + i * s = 125 * (N / 125 + i * (s / 125)) + N % 125 := by
          have : i * s = 125 * (i * (s / 125)) := by
            rw [Nat.mul_left_comm, show 125 * (s / 125) = s by omega]
          omega
        have := nz i 3 (by omega) (by rw [show (10 : Nat) ^ 3 = 1000 by decide]; generalize i * s = X; omega)
        rw [show (10 : Nat) ^ 3 = 1000 by decide, e] at this
        omega
    · by_cases big : N < 100
      · have c := allBelow_spec c7_true N big
        have c' := allBelow_spec c (s / 25) (by omega)
        rw [show 25 * (s / 25) = s by omega, four, beq_false hs] at c'
        exact absurd c' (by decide)
      · have c := allBelow_spec c3_true (s / 50 % 20) (by omega)
        rw [beq_false (by omega), Bool.false_or] at c
        have c' := allBelow_spec c (N / 25 % 40) (by omega)
        obtain ⟨i, hi, hz⟩ := hitsFrom_spec c'
        have hz' : (N / 25 % 40 + i * (2 * (s / 50 % 20) + 1)) % 40 ≤ 3 := Nat.le_of_ble_eq_true hz
        have key : (N / 25 + i * (s / 25)) % 40 ≤ 3 := by
          have e : (2 * (s / 50 % 20) + 1) % 40 = (s / 25) % 40 := by omega
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, e, ← Nat.mul_mod, ← Nat.add_mod] at hz'
          exact hz'
        have e : N + i * s = 25 * (N / 25 + i * (s / 25)) + N % 25 := by
          have : i * s = 25 * (i * (s / 25)) := by
            rw [Nat.mul_left_comm, show 25 * (s / 25) = s by omega]
          omega
        have := nz i 2 (by omega) (by rw [show (10 : Nat) ^ 2 = 100 by decide]; generalize i * s = X; omega)
        rw [show (10 : Nat) ^ 2 = 100 by decide, e] at this
        omega
  · by_cases big : N < 10
    · have c := allBelow_spec c6_true N big
      have c' := allBelow_spec c s (by omega)
      rw [four, beq_false hs] at c'
      exact absurd c' (by decide)
    · have c := allBelow_spec c2_true (s % 100) (by omega)
      rw [beq_false (by omega), beq_false (by omega), Bool.false_or, Bool.false_or] at c
      have c' := allBelow_spec c (N % 100) (by omega)
      obtain ⟨i, hi, hz⟩ := hitsFrom_spec c'
      have key : (N % 100 + i * (s % 100)) % 100 = (N + i * s) % 100 := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have a0 := nz i 0 (by omega) (by rw [Nat.pow_zero, Nat.div_one]; omega)
      have a1 := nz i 1 (by omega) (by rw [Nat.pow_one]; generalize i * s = X; omega)
      rw [Nat.pow_zero, Nat.div_one] at a0
      rw [Nat.pow_one] at a1
      rw [z2, Bool.or_eq_true] at hz
      rcases hz with hz | hz
      · have := Nat.eq_of_beq_eq_true hz
        omega
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- A run of four terms (the least one, by exhaustive computation outside Lean). -/
theorem four_terms : Run 4 4832865179 2903040 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

end DigitProduct

