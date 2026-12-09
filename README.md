# Erdős Problem 373 from the abc conjecture (Lean 4)

This repository proves, in Lean 4 with Mathlib, that the abc conjecture implies that

  n! = a₁! a₂! ⋯ a_k!,  with n − 1 > a₁ ≥ a₂ ≥ ⋯ ≥ a_k ≥ 2,

has only finitely many solutions (Erdős Problem 373, conditional on abc):

| Theorem (in `Challenge.lean` / `Solution.lean`) | Statement |
|---|---|
| `Erdos373.erdos_373.variants.of_abc` | the set `Erdos373.S` of nontrivial solutions is finite |

The hypothesis `habc` is the statement of formal-conjectures' `ABC.abc`, written out, and `Erdos373.S`
is copied verbatim from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/373.lean`, commit `201c9bd9bc22d19467c3c8c980ab5b27c527f964`,
unchanged on main at `3461ccd`). The abc conjecture is **not** proved here; it is an explicit
hypothesis. The unconditional problem and Hickerson's conjecture (that `16! = 14! 5! 2!` is the largest
solution) remain open. Luca (Math. Proc. Cambridge Philos. Soc. 143 (2007), 533–542) proved the same
conditional statement on paper; the argument formalized here is a separate one.

## How the proof goes

Write `a = a₁`, `A = a₂`, `m = n − a ≥ 2` and `Δ = (a+1)(a+2)⋯n = n!/a! = a₂! ⋯ a_k!`.

* `Erdos373Abc/Basic.lean`:
  * every prime factor of `Δ` is at most `A`, and `A! ∣ Δ`; so `(a, n]` contains no prime, and
    Bertrand's postulate gives `n < 2a`;
  * `A! ≤ n^m`;
  * `Δ = m! · C(n, m)` and `p^(v_p C(n, m)) ≤ n` give `(a+1)^m ≤ m^m · n^π(A)`;
  * the product of the radicals of `a+1, …, n` is at most `m! · primorial(A)` (each prime `q ≤ A`
    divides at most `⌊m/q⌋ + 1` of them), so two of them, `x < y`, have
    `rad(x)^(m−1), rad(y)^(m−1) ≤ m! · primorial(A)`;
  * the abc inequality (exponent `3/2`) applied to `(n−1) + 1 = n` gives `n ≤ K · 8^A`, and applied
    to `x + (y−x) = y` (after dividing by the gcd) gives `a + 1 ≤ K · (rad(x) rad(y) m)^(3/2)`.
* `Erdos373Abc/Analysis.lean`: with `L = log n`, `ℓ = log m`:
  * if `20ℓ ≤ L`: the first abc bound makes `A` large, `A! ≤ n^m` then gives `A ≤ mL/34`, and the
    second abc bound gives `L − log 2 ≤ log K + 0.62 L`, false for large `n`;
  * if `20ℓ > L`: `A! ≤ n^m` gives `A ≤ 20m`, the prime number theorem
    (`Nat.isEquivalent_primeCounting`) gives `π(A) ≤ 40m/ℓ`, so `a + 1 < e^800 m`; but the prime
    number theorem in short intervals (`Nat.eventually_exists_prime_mem_Ioc_sub`) puts a prime in
    `((1 − 1/(1+e^800)) n, n]`, which lies inside `(a, n]` — a contradiction for large `n`.
* `Erdos373Abc/Main.lean`: a solution with `n < N` is a list of length at most `N!` with entries
  below `N`, so there are finitely many.
* `Erdos373Abc/Bridge.lean`: from `ABC.abc` at a fixed `ε > 0`, the exceptional triples are finite, so
  with `K` one more than their largest `c`, every coprime `a + b = c` has `c ≤ K · rad(abc)^(1+ε)`.

## Build

```
lake exe cache get
lake build
```

Lean `v4.36.0`, Mathlib `v4.36.0`. `#print axioms Erdos373.erdos_373.variants.of_abc` gives
`[propext, Classical.choice, Quot.sound]`.

## Authorship

Mark Vladimir Prizmic (maintainer). The argument and the Lean code were written by an AI agent
(Claude Opus 5.5) and checked by the Lean kernel; there was no line-by-line human review.

## License

MIT.
