module

public import Erdos373Abc

/-!
# Proof of the statement in `Challenge.lean`

The proof is in `Erdos373Abc/`: `Bridge.lean` turns the abc conjecture into abc constants,
`Basic.lean` proves what a solution forces, `Analysis.lean` shows that no solution has large `n`,
and `Main.lean` concludes finiteness.
-/

@[expose] public section

open scoped Nat

namespace Erdos373

theorem erdos_373.variants.of_abc
    (habc : ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite) :
    S.Finite :=
  Erdos373Abc.finite_of_abc habc

end Erdos373
