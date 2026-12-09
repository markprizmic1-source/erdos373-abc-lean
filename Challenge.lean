module

public import Mathlib

/-!
# Erdős Problem 373 under the abc conjecture

Erdős Problem 373 asks to show that `n! = a₁! a₂! ⋯ a_k!` with `n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ a_k ≥ 2`
has only finitely many solutions (formal-conjectures: `Erdos373.erdos_373`, open). Known solutions
include `9! = 7! 3! 3! 2!`, `10! = 7! 6! = 7! 5! 3!` and `16! = 14! 5! 2!`.

The theorem below proves finiteness under the abc conjecture, taken as the explicit hypothesis
`habc`: the statement of formal-conjectures' `ABC.abc`, word for word. `ABC.radical` and the set
`Erdos373.S` are copied verbatim from formal-conjectures at commit
201c9bd9bc22d19467c3c8c980ab5b27c527f964 (`FormalConjectures/Wikipedia/ABC.lean` and
`FormalConjectures/ErdosProblems/373.lean`).
-/

@[expose] public section

namespace ABC

/-- The radical of `n`: the product of the distinct primes dividing `n`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/-- **Erdős Problem 373 under abc.** If the abc conjecture holds, in the form of formal-conjectures'
`ABC.abc`, then `n! = a₁! ⋯ a_k!` with `n - 1 > a₁ ≥ ⋯ ≥ a_k ≥ 2` has only finitely many
solutions. -/
theorem erdos_373.variants.of_abc
    (habc : ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite) :
    S.Finite := by
  sorry

end Erdos373
