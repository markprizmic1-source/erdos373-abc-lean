module

public import Mathlib

/-!
# The abc conjecture of formal-conjectures, and explicit abc constants

`AbcConsequences.AbcConjecture` is the statement of formal-conjectures' `ABC.abc`
(`FormalConjectures/Wikipedia/ABC.lean`), word for word, with `ABC.radical` copied verbatim.

The main result of this file, `AbcConsequences.exists_abcConstants`, turns it into the form used by
the proofs in this package: a function `T : ℕ → ℕ` with `T n > 0` and
`c ≤ T n · rad(abc)^(1 + 1/(n+1))` for all coprime `a, b > 0` with `a + b = c`. The constant at
`ε` is one more than the largest `c` among the finitely many exceptional triples for `ε`.
-/

@[expose] public section

namespace ABC

/-- The radical of `n`: the product of the distinct primes dividing `n`. Verbatim from
formal-conjectures (`FormalConjectures/Wikipedia/ABC.lean`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

namespace AbcConsequences

/-- The statement of formal-conjectures' `ABC.abc`: for every `ε > 0` there are only finitely many
triples of pairwise coprime positive integers `a + b = c` with `c > rad(abc)^(1+ε)`. -/
def AbcConjecture : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

/-- The radical, written as a product over the prime factors. -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma naturalRadical_eq_radical (m : ℕ) : naturalRadical m = ABC.radical m := rfl

lemma naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- The abc inequality with exponent `1 + ε` and constant `K`. -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- A function of abc constants: `T n > 0`, and the abc inequality holds at `ε = 1/(n+1)` with
constant `T n`. -/
def AbcConstants (T : ℕ → ℕ) : Prop :=
  (∀ n, 0 < T n) ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (T n : ℕ)

lemma coprime_triple {a b : ℕ} (h : a.Coprime b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr h
  have hbc : b.Coprime (a + b) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst hx <;> subst hy <;>
    first
    | exact absurd rfl hxy
    | exact h
    | exact h.symm
    | exact hac
    | exact hac.symm
    | exact hbc
    | exact hbc.symm

/-- The abc conjecture at a fixed `ε > 0` gives a constant: there is a natural number `K > 0` with
`c ≤ K rad(abc)^(1+ε)` for all coprime `a, b > 0` with `a + b = c`. -/
theorem exists_const (habc : AbcConjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ NaturalInequalityAt ε K := by
  have hfin := habc ε hε
  set S := {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c} with hS
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t ∈ S, t.2.2 ≤ M :=
    ⟨hfin.toFinset.sup (fun t => t.2.2), fun t ht =>
      Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) (hfin.mem_toFinset.mpr ht)⟩
  refine ⟨M + 1, Nat.succ_pos M, fun a b c ha hb hab hsum => ?_⟩
  have hc : 0 < c := by omega
  have hK : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hrad1 : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := by
    exact_mod_cast naturalRadical_pos _
  have hpow1 : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow hrad1 (by linarith)
  by_cases hmem : (a, b, c) ∈ S
  · have hcM : (c : ℝ) ≤ M := by exact_mod_cast hM _ hmem
    have hM1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hM1] at hK ⊢
    nlinarith
  · have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      subst hsum
      exact coprime_triple hab
    have hnot : ¬ ((ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c) :=
      fun hlt => hmem ⟨ha, hb, hc, hpair, hsum, hlt⟩
    have hle : (c : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by
      rw [naturalRadical_eq_radical]
      exact le_of_not_gt hnot
    nlinarith

/-- **abc constants from the abc conjecture.** -/
theorem exists_abcConstants (habc : AbcConjecture) : ∃ T : ℕ → ℕ, AbcConstants T := by
  have h : ∀ n : ℕ, ∃ K : ℕ, 0 < K ∧ NaturalInequalityAt (1 / (n + 1)) K := fun n =>
    exists_const habc _ (by positivity)
  choose T hTpos hT using h
  exact ⟨T, hTpos, hT⟩

end AbcConsequences
