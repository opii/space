/-
Primes, the logarithm and congruences (lesson `primes_logarithm_congruences`).

* Counting: `prime_count` (`π(10) = 4`, `π(100) = 25`), the primes do not stop
  (`primes_unbounded`), the sum of their reciprocals diverges (Mathlib).
* The curve: the prime number theorem in Chebyshev's forms `θ(x) ~ x`, `ψ(x) ~ x` and in the
  form `π(x) ~ x / ln x` (Mathlib, restated); `ψ(n) = ln lcm(1, …, n)`.
* Congruences: Fermat, Euler, Wilson, the Chinese remainder theorem, worked examples.
* The logarithm modulo a prime: `primitive_root_seven`, `index_law`.
* Primes among the residues: `prime_in_unit_class`, Dirichlet's theorem and the prime number
  theorem in progressions (Mathlib), the count modulo 4 up to 100.
-/
import Mathlib

namespace Primes

open Nat Filter Asymptotics Chebyshev
open scoped Nat.Prime Chebyshev Topology

/-! ## Counting primes -/

/-- There is a prime beyond every bound (Euclid). -/
theorem primes_unbounded (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := Nat.exists_infinite_primes n

/-- Every number is the product of its prime factors. -/
theorem factorization {n : ℕ} (hn : n ≠ 0) :
    n.primeFactorsList.prod = n ∧ ∀ p ∈ n.primeFactorsList, p.Prime :=
  ⟨Nat.prod_primeFactorsList hn, fun _ hp => Nat.prime_of_mem_primeFactorsList hp⟩

/-- The worked example: `2520 = 2³ · 3² · 5 · 7`. -/
theorem factor_2520 : (2520 : ℕ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num

/-- Euclid's number built on the primes up to 13 is not prime, but its prime factors are new. -/
theorem euclid_number : 2 * 3 * 5 * 7 * 11 * 13 + 1 = 30031 ∧ 30031 = 59 * 509 := by norm_num

/-- The count of primes up to 10, 100 and 1000. -/
theorem prime_count : π 10 = 4 ∧ π 100 = 25 ∧ π 1000 = 168 := by
  decide +kernel

/-- The sum of the reciprocals of the primes diverges (Mathlib). -/
theorem reciprocals_diverge :
    ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)) :=
  _root_.not_summable_one_div_on_primes

/-! ## The curve the primes follow -/

/-- Chebyshev's function `θ` is the logarithm of the product of the primes up to `x`. -/
theorem theta_is_log (x : ℝ) : θ x = Real.log (primorial ⌊x⌋₊) := theta_eq_log_primorial x

/-- Chebyshev's function `ψ` is the logarithm of the least common multiple of `1, …, n`. -/
theorem psi_is_log (n : ℕ) : ψ n = Real.log (lcmUpto n) :=
  psi_eq_log_lcmUpto n

/-- The least common multiple of `1, …, 10` is `2520`, the denominator of the harmonic sum
`H₁₀` of lesson `logarithm_inverse_exponential`. -/
theorem lcm_ten : lcmUpto 10 = 2520 := by decide +kernel

/-- Chebyshev's bound: `θ(x) ≤ x ln 4`. -/
theorem chebyshev_bound {x : ℝ} (hx : 0 ≤ x) : θ x ≤ Real.log 4 * x := theta_le_log4_mul_x hx

/-- The prime number theorem in Chebyshev's forms (Mathlib): `θ(x)/x → 1` and `ψ(x)/x → 1`. -/
theorem pnt_chebyshev :
    Tendsto (fun x => θ x / x) atTop (𝓝 1) ∧ Tendsto (fun x => ψ x / x) atTop (𝓝 1) :=
  ⟨tendsto_theta_div_atTop, tendsto_psi_div_atTop⟩

/-- **The prime number theorem** (Mathlib): `π(x) ~ x / ln x`. -/
theorem prime_number_theorem :
    (fun x : ℝ => (π ⌊x⌋₊ : ℝ)) ~[atTop] (fun x => x / Real.log x) :=
  Nat.isEquivalent_primeCounting

/-- A consequence (Mathlib): for every `ε > 0` and every large `x` there is a prime in
`(x, (1 + ε) x]`. -/
theorem prime_in_short_interval {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc x ((1 + ε) * x) :=
  Nat.eventually_exists_prime_mem_Ioc hε

/-! ## Congruences -/

/-- Fermat's little theorem. -/
theorem fermat {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) : a ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one ha

/-- Euler's theorem: `a^φ(n) ≡ 1` for `a` coprime to `n`. -/
theorem euler {a n : ℕ} (h : a.Coprime n) : a ^ φ n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h

/-- Wilson's theorem, a test for primes: `n` is prime exactly when `(n - 1)! ≡ -1`. -/
theorem wilson {n : ℕ} (h : n ≠ 1) : n.Prime ↔ ((n - 1)! : ZMod n) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one h

/-- Values of Euler's function. -/
theorem totient_values : φ 10 = 4 ∧ φ 12 = 4 ∧ φ 7 = 6 ∧ φ 100 = 40 := by decide

/-- For a prime, `φ(p) = p - 1`. -/
theorem totient_prime {p : ℕ} (hp : p.Prime) : φ p = p - 1 := Nat.totient_prime hp

/-- The worked example: the last two digits of `7¹⁰⁰` are `01`, because `φ(100) = 40` and
`7⁴ ≡ 1`. -/
theorem seven_pow_hundred : 7 ^ 100 ≡ 1 [MOD 100] := by decide

/-- The worked example: the inverse of `3` modulo `7` is `5`. -/
theorem inverse_example : (3 : ZMod 7) * 5 = 1 ∧ (3 : ZMod 7)⁻¹ = 5 := by
  have h : (3 : ZMod 7) * 5 = 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ⟨h, inv_eq_of_mul_eq_one_right h⟩

/-- The worked example of Euclid's algorithm: `8 · 100 - 47 · 17 = 1`, so the inverse of `17`
modulo `100` is `-47 = 53`. -/
theorem inverse_by_euclid : (8 : ℤ) * 100 - 47 * 17 = 1 ∧ (17 : ZMod 100) * 53 = 1 := by decide

/-- Machine arithmetic on a clock of `256` hours: the inverse of `3` is `171`, and dividing `12`
by `3` is multiplying by `171`. -/
theorem machine_inverse : (3 : ZMod 256) * 171 = 1 ∧ (171 : ZMod 256) * 12 = 4 := by decide

/-- The converse of Fermat's theorem fails: `2³⁴⁰ ≡ 1` modulo `341 = 11 · 31`. -/
theorem fermat_converse_fails : 2 ^ 340 ≡ 1 [MOD 341] ∧ 341 = 11 * 31 := by decide +kernel

/-- The Chinese remainder theorem: for coprime moduli the residues modulo `mn` are the pairs of
residues (Mathlib). -/
noncomputable def chinese {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- The worked example of Sunzi: remainders `2, 3, 2` modulo `3, 5, 7` give `23` modulo `105`. -/
theorem sunzi : ∀ x < 105, (x % 3 = 2 ∧ x % 5 = 3 ∧ x % 7 = 2) ↔ x = 23 := by decide

/-! ## The logarithm modulo a prime -/

/-- `3` is a primitive root modulo `7`: its powers run through all the non-zero residues. -/
theorem primitive_root_seven : ∀ a : ZMod 7, a ≠ 0 → ∃ k < 6, (3 : ZMod 7) ^ k = a := by decide

/-- The table of the powers of `3` modulo `7`. -/
theorem powers_of_three :
    ((3 : ZMod 7) ^ 1, (3 : ZMod 7) ^ 2, (3 : ZMod 7) ^ 3, (3 : ZMod 7) ^ 4, (3 : ZMod 7) ^ 5,
      (3 : ZMod 7) ^ 6) = (3, 2, 6, 4, 5, 1) := by decide

/-- `2` is not a primitive root modulo `7`: its powers close up after three steps. -/
theorem two_not_primitive : (2 : ZMod 7) ^ 3 = 1 := by decide

/-- The period of the decimal expansion of `1/7`: `10 ≡ 3` modulo `7`, and
`10⁶ - 1 = 7 · 142857`. -/
theorem decimal_period : (10 : ZMod 7) = 3 ∧ 10 ^ 6 - 1 = 7 * 142857 := by decide

/-- The worked example of a key exchange modulo `23` with the base `5`: the secret exponents `4`
and `3` give the public numbers `4` and `10`, and both sides reach `18`. -/
theorem key_exchange : (5 : ZMod 23) ^ 4 = 4 ∧ (5 : ZMod 23) ^ 3 = 10 ∧
    (10 : ZMod 23) ^ 4 = 18 ∧ (4 : ZMod 23) ^ 3 = 18 := by decide

/-- The law of the index: exponents add, and they count modulo `p - 1`. -/
theorem index_law {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) (i j : ℕ) :
    g ^ (i + j) = g ^ i * g ^ j ∧ g ^ (i + (p - 1)) = g ^ i := by
  refine ⟨pow_add g i j, ?_⟩
  rw [pow_add, ZMod.pow_card_sub_one_eq_one hg, mul_one]

/-- Modulo a prime the non-zero residues form a cyclic group: a primitive root exists (Mathlib). -/
theorem primitive_root_exists {p : ℕ} (hp : p.Prime) : IsCyclic (ZMod p)ˣ :=
  ZMod.isCyclic_units_prime hp

/-! ## Primes among the residues -/

/-- A prime that does not divide `q` lies in a class coprime to `q`. -/
theorem prime_in_unit_class {p q : ℕ} (hp : p.Prime) (h : ¬ p ∣ q) :
    (p % q).Coprime q := by
  rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 h

/-- Dirichlet's theorem (Mathlib): every class coprime to `q` holds primes beyond every bound. -/
theorem dirichlet (n : ℕ) {q a : ℕ} (hq : q ≠ 0) (h : a.Coprime q) :
    ∃ p > n, p.Prime ∧ p ≡ a [MOD q] :=
  Nat.forall_exists_prime_gt_and_modEq n hq h

/-- The prime number theorem in progressions (Mathlib): each of the `φ(q)` classes coprime to `q`
gets the same share, `π(x; q, a) ~ x / (φ(q) ln x)`. -/
theorem pnt_progressions {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x : ℝ => (((Finset.Ioc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card : ℝ))
      ~[atTop] fun x => x / (φ q * Real.log x) :=
  Nat.isEquivalent_card_prime_modEq ha

/-- Fermat's theorem on two squares (Mathlib): a prime that is not `3` modulo `4` is a sum of two
squares. -/
theorem two_squares {p : ℕ} [Fact p.Prime] (hp : p % 4 ≠ 3) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  Nat.Prime.sq_add_sq hp

/-- A number that is `3` modulo `4` is not a sum of two squares. -/
theorem not_two_squares (a b : ℕ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  have ha : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> decide

/-- Up to 100 there are eleven primes of the form `4k + 1` and thirteen of the form `4k + 3`. -/
theorem primes_mod_four :
    ((Finset.range 101).filter fun p => p.Prime ∧ p % 4 = 1).card = 11 ∧
    ((Finset.range 101).filter fun p => p.Prime ∧ p % 4 = 3).card = 13 := by decide

end Primes
