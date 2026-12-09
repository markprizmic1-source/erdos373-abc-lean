module

public import Erdos373Abc.Analysis

/-!
# Erdős Problem 373 under abc: finiteness

From `eventually_not_sol`, every solution has `n < N` for some `N`. A solution with `n < N` is a
list of length at most `N!` (each `aᵢ! ≥ 2`, so `2^k ≤ n!`) with entries below `N`, and there are
finitely many such lists.
-/

@[expose] public section

open Finset Filter
open scoped Nat

namespace Erdos373Abc

open AbcConsequences

lemma two_pow_length_le {l : List ℕ} (h : ∀ a ∈ l, 1 < a) :
    2 ^ l.length ≤ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.length_cons, pow_succ, List.map_cons, List.prod_cons, mul_comm (2 ^ t.length) 2]
    exact Nat.mul_le_mul ((Nat.succ_le_of_lt (h b (by simp))).trans (Nat.self_le_factorial b))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- **Erdős Problem 373 under abc.** If the abc conjecture holds, in the form of formal-conjectures'
`ABC.abc`, then `n! = a₁! a₂! ⋯ a_k!` with `n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ a_k ≥ 2` has only finitely many
solutions. -/
theorem finite_of_abc (habc : AbcConjecture) : Erdos373.S.Finite := by
  obtain ⟨K, hK, hab⟩ := exists_const habc (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_not_sol hK hab)
  have hmem : ∀ n l, (n, l) ∈ Erdos373.S → n < N ∧ (∀ a ∈ l, a < N) ∧ l.length ≤ N ! := by
    intro n l h
    have hn : n < N := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, A, hsol⟩ := sol_of_mem h
      exact hN n hcon a A hsol
    simp only [Erdos373.S, Set.mem_ofPred_eq] at h
    obtain ⟨hfac, hsort, hhead, hgt⟩ := h
    refine ⟨hn, ?_, ?_⟩
    · intro a ha
      have : a ≤ l.headI := by
        cases l with
        | nil => simp at ha
        | cons b t =>
          simp only [List.headI_cons]
          rcases List.mem_cons.mp ha with rfl | ha
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsort).1 a ha
      omega
    · have h1 := two_pow_length_le hgt
      rw [← hfac] at h1
      have h2 : l.length < 2 ^ l.length := Nat.lt_two_pow_self
      have h3 : n ! ≤ N ! := Nat.factorial_le hn.le
      omega
  refine Set.Finite.subset ((Set.finite_Iio N).prod
    ((List.finite_length_le (Fin N) (N !)).image (List.map Fin.val))) ?_
  rintro ⟨n, l⟩ h
  obtain ⟨hn, hl, hlen⟩ := hmem n l h
  refine ⟨hn, l.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) hl, ?_, ?_⟩
  · simpa [List.length_pmap] using hlen
  · simp [List.map_pmap]

end Erdos373Abc
