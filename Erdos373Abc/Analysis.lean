module

public import Erdos373Abc.Basic

/-!
# Erdős Problem 373 under abc: large solutions are impossible

Let `(n, a, A)` come from a solution (`Sol n a A`), put `m = n - a`, `L = log n`, `ℓ = log m`, and
use the abc inequality with exponent `3/2` and constant `K`. The facts proved in `Basic.lean` give

* (abc on `(n-1) + 1 = n`) `L ≤ log K + (3/2) A log 4`;
* (`A! ≤ n^m`) `A (log A - 1) ≤ m L`;
* (`(a+1)^m ≤ m^m n^π(A)`) `m log(a+1) ≤ m ℓ + π(A) L`;
* (abc inside the block) `(m-1) log R ≤ 2 (m ℓ + A log 4)` and `log(a+1) ≤ log K + (3/2)(log R + ℓ)`;
* (no prime in `(a, n]`) with the prime number theorem in the form
  `Nat.eventually_exists_prime_mem_Ioc_sub`, `m < n / (1 + e^800)` for large `n`.

If `20 ℓ ≤ L` (so `m ≤ n^(1/20)`), the first fact makes `A` large, the second then gives
`A ≤ m L / 34`, and the abc bound inside the block gives `L - log 2 ≤ log K + 0.62 L`, false for
large `L`. If `20 ℓ > L`, the second fact gives `A ≤ 20 m`, the prime number theorem gives
`π(A) ≤ π(20m) ≤ 40 m / ℓ`, and the third fact gives `a + 1 < e^800 m`, contradicting
`m < n / (1 + e^800)`.
-/

@[expose] public section

open Finset Filter
open scoped Nat

namespace Erdos373Abc

open AbcConsequences

/-- From the prime number theorem (`Nat.isEquivalent_primeCounting`): `π(y) ≤ 2y / log y` for all
large natural numbers `y`. -/
lemma exists_primeCounting_le :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ y : ℕ, X ≤ y → (Nat.primeCounting y : ℝ) ≤ 2 * y / Real.log y := by
  have h := Nat.isEquivalent_primeCounting.isLittleO.bound (c := 1) one_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨max X 2, by have := le_max_right X 2; linarith, fun y hy => ?_⟩
  have hyX : X ≤ (y : ℝ) := (le_max_left _ _).trans hy
  obtain ⟨h1, h2⟩ := hX y hyX
  simp only [Pi.sub_apply, Nat.floor_natCast] at h1
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hv : 0 ≤ (y : ℝ) / Real.log y := div_nonneg (by linarith) hlog.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv, one_mul] at h1
  have h3 := (abs_le.mp h1).2
  have h4 : (2 : ℝ) * y / Real.log y = 2 * ((y : ℝ) / Real.log y) := by ring
  linarith

/-! ### The two cases, as statements about real numbers -/

/-- The case `20 ℓ ≤ L` (`m ≤ n^(1/20)`). Here `κ = log K`, `lA = log A`, `lR = log R`,
`la = log(a+1)`, `c2 = log 2`, `c4 = log 4`. -/
lemma small_case_real {L ℓ κ A m lA lR la c2 c4 : ℝ}
    (hκ0 : 0 ≤ κ) (hL2 : κ + 3 * Real.exp 35 ≤ L) (hL3 : 4 * κ + 4 ≤ L)
    (hcase : 20 * ℓ ≤ L) (hm : 2 ≤ m) (hA : 0 < A)
    (hc2 : c2 < 0.6932) (hc4 : 0 < c4) (hc4' : c4 < 1.3863)
    (hlA : Real.exp 35 < A → 35 < lA)
    (hF3 : A * lA - A ≤ m * L) (hF2 : L ≤ κ + 3 / 2 * (A * c4))
    (hF5a : (m - 1) * lR ≤ 2 * (m * ℓ + A * c4)) (hlR : 0 ≤ lR)
    (hF5b : la ≤ κ + 3 / 2 * (lR + ℓ)) (hlow : L - c2 ≤ la) : False := by
  have hL0 : 0 < L := by linarith
  have hAc4 : A * c4 < A * 2 := mul_lt_mul_of_pos_left (by linarith) hA
  have hAexp : Real.exp 35 < A := by linarith
  have hlA' := hlA hAexp
  have h35 : A * 35 ≤ A * lA := mul_le_mul_of_nonneg_left hlA'.le hA.le
  have hAm : A ≤ m * L / 34 := by linarith
  have hm2 : 0 ≤ (m - 2) * lR := mul_nonneg (by linarith) hlR
  have hAc : A * c4 ≤ m * L / 34 * c4 := mul_le_mul_of_nonneg_right hAm hc4.le
  have hm0 : 0 < m := by linarith
  have hlR2 : lR ≤ 4 * ℓ + 4 / 34 * (c4 * L) := by
    have : m * lR ≤ m * (4 * ℓ + 4 / 34 * (c4 * L)) := by linarith
    exact le_of_mul_le_mul_left this hm0
  have h4L : c4 * L ≤ 1.3863 * L := mul_le_mul_of_nonneg_right hc4'.le hL0.le
  linarith

/-- In the case `L < 20 ℓ`, `A ≤ 20 m` (`c20 = log 20`). -/
lemma A_le_real {L ℓ A m lA c20 : ℝ} (hcase : L < 20 * ℓ) (hℓ0 : 0 < ℓ) (hc20 : 1 < c20)
    (hA : 0 < A) (hm : 0 < m) (hF3 : A * lA - A ≤ m * L) (hlA : 20 * m < A → c20 + ℓ < lA) :
    A ≤ 20 * m := by
  by_contra hcon
  push Not at hcon
  have hlA' := hlA hcon
  have h1 : 0 < A * (lA - 1 - ℓ) := mul_pos hA (by linarith)
  have h2 : 20 * m * ℓ < A * ℓ := mul_lt_mul_of_pos_right hcon hℓ0
  have h3 : m * L < m * (20 * ℓ) := mul_lt_mul_of_pos_left hcase hm
  linarith

/-- In the case `L < 20 ℓ`: from `m log(a+1) ≤ m ℓ + π(A) L` and `π(A) ≤ 40 m / ℓ`,
`log(a+1) < ℓ + 800`. -/
lemma large_case_real {L ℓ m la P : ℝ} (hcase : L < 20 * ℓ) (hℓ0 : 0 < ℓ) (hL0 : 0 < L)
    (hm : 0 < m) (hP : P ≤ 40 * m / ℓ) (hF4 : m * la ≤ m * ℓ + P * L) : la < ℓ + 800 := by
  have h1 : P * L ≤ 40 * m / ℓ * L := mul_le_mul_of_nonneg_right hP hL0.le
  have h2 : 40 * m / ℓ * L < 800 * m := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hℓ0]
    have : 40 * m * L < 40 * m * (20 * ℓ) := mul_lt_mul_of_pos_left hcase (by linarith)
    linarith
  have : m * la < m * (ℓ + 800) := by linarith
  exact lt_of_mul_lt_mul_left this hm.le

/-- **For large `n` there is no solution.** -/
theorem eventually_not_sol {K : ℕ} (hK : 0 < K) (hab : NaturalInequalityAt (1 / 2) (K : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ a A : ℕ, ¬ Sol n a A := by
  obtain ⟨X, hX1, hX⟩ := exists_primeCounting_le
  have hη : (0 : ℝ) < 1 / (1 + Real.exp 800) := by positivity
  have hpnt : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧
      (p : ℝ) ∈ Set.Ioc ((1 - 1 / (1 + Real.exp 800)) * n) n :=
    tendsto_natCast_atTop_atTop.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hη)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hκ0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogev : ∀ᶠ n : ℕ in atTop,
      max (20 * Real.log X) (max (Real.log K + 3 * Real.exp 35) (4 * Real.log K + 4)) ≤
        Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hpnt, hlogev] with n hpn hL a A hsol
  have hn2 := hsol.two_le
  have hlt := hsol.lt_two_mul
  have hA2 := hsol.two_le_A
  have hL1 : 20 * Real.log X ≤ Real.log n := (le_max_left _ _).trans hL
  have hL2 : Real.log K + 3 * Real.exp 35 ≤ Real.log n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : 4 * Real.log K + 4 ≤ Real.log n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  clear hL
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hAR : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
  -- the facts of `Basic.lean`, with `m = n - a`
  have hfact := hsol.factorial_le
  have hpow := hsol.pow_le
  have habc1 := hsol.abc_first (ε := 1 / 2) (K := K) (by norm_num) (by positivity) hab
  obtain ⟨R, hR1, hRpow, hRabc⟩ :=
    hsol.abc_second (ε := 1 / 2) (K := K) (by norm_num) (by positivity) hab
  have hpa : ∀ p : ℕ, p.Prime → p ≤ n → p ≤ a := by
    intro p hp hpn
    by_contra hcon
    push Not at hcon
    exact hsol.not_prime (mem_Ioc.mpr ⟨hcon, hpn⟩) hp
  have hnam : (n : ℝ) = a + ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsol.a_le]; ring
  have hlow' : n ≤ 2 * (a + 1) := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = n - a := ⟨_, rfl⟩
  rw [← hm] at hfact hpow hRpow hRabc hnam
  have hm2 : 2 ≤ m := by omega
  clear hsol hm hlt
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hℓ0 : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hL0 : 0 < Real.log (n : ℝ) := by linarith
  have hlog2 : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hlog4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  -- `A log A - A ≤ m L`, from `A! ≤ n^m` and `A^A / A! ≤ e^A`
  have hF3 : (A : ℝ) * Real.log A - A ≤ m * Real.log n := by
    have h1 : ((A ! : ℕ) : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast hfact
    have h2 : (A : ℝ) ^ A / (A ! : ℝ) ≤ Real.exp A :=
      Real.pow_div_factorial_le_exp (A : ℝ) (by positivity) A
    have hfpos : (0 : ℝ) < (A ! : ℝ) := by exact_mod_cast Nat.factorial_pos A
    have h3 : (A : ℝ) ^ A ≤ Real.exp A * (A ! : ℝ) := by
      rw [div_le_iff₀ hfpos] at h2; exact h2
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (Real.exp_pos _).ne' hfpos.ne', Real.log_exp, Real.log_pow] at h4
    have h5 := Real.log_le_log hfpos h1
    rw [Real.log_pow] at h5
    linarith
  -- abc on `(n - 1) + 1 = n`
  have hF2 : Real.log n ≤ Real.log K + 3 / 2 * (A * Real.log 4) := by
    have hpos : (0 : ℝ) < ((4 : ℝ) ^ A) ^ (1 + (1 : ℝ) / 2) := by positivity
    have h' := Real.log_le_log hnR habc1
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_rpow (by positivity), Real.log_pow] at h'
    linarith
  -- `m log(a+1) ≤ m ℓ + π(A) L`
  have hF4 : (m : ℝ) * Real.log ((a : ℝ) + 1) ≤
      m * Real.log m + (Nat.primeCounting A : ℝ) * Real.log n := by
    have h' : ((a : ℝ) + 1) ^ m ≤ (m : ℝ) ^ m * (n : ℝ) ^ (Nat.primeCounting A) := by
      exact_mod_cast hpow
    have h'' := Real.log_le_log (by positivity) h'
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at h''
    exact h''
  -- abc inside the block
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hRR
  have hF5a : ((m : ℝ) - 1) * Real.log R ≤ 2 * (m * Real.log m + A * Real.log 4) := by
    have h1 : R ^ (m - 1) ≤ (m ^ m * 4 ^ A) ^ 2 :=
      hRpow.trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.factorial_le_pow m) (primorial_le_four_pow A)) 2)
    have h2 : (R : ℝ) ^ (m - 1) ≤ ((m : ℝ) ^ m * 4 ^ A) ^ 2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at h3
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h3
    push_cast at h3
    linarith
  have hF5b : Real.log ((a : ℝ) + 1) ≤ Real.log K + 3 / 2 * (Real.log R + Real.log m) := by
    have hpos : (0 : ℝ) < ((R : ℝ) * (m : ℝ)) ^ (1 + (1 : ℝ) / 2) := by positivity
    have h := Real.log_le_log (by positivity) hRabc
    push_cast at h
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    linarith
  -- no prime in `(a, n]`, prime number theorem
  obtain ⟨p, hp, hp1, hp2⟩ := hpn
  have hF6 : (1 - 1 / (1 + Real.exp 800)) * (n : ℝ) < a :=
    hp1.trans_le (by exact_mod_cast hpa p hp (by exact_mod_cast hp2))
  by_cases hcase : 20 * Real.log m ≤ Real.log n
  · -- `m ≤ n^(1/20)`
    have hlow : Real.log n - Real.log 2 ≤ Real.log ((a : ℝ) + 1) := by
      have h1 : (n : ℝ) / 2 ≤ (a : ℝ) + 1 := by
        have : (n : ℝ) ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast hlow'
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hnR.ne' (by norm_num)] at h2
      linarith
    exact small_case_real hκ0 hL2 hL3 hcase hmR (by linarith) hlog2 hlog4pos hlog4
      (fun h => (Real.lt_log_iff_exp_lt (by positivity)).mpr h) hF3 hF2 hF5a hlR hF5b hlow
  · -- `m > n^(1/20)`
    push Not at hcase
    have hmX : X < (m : ℝ) := by
      have : Real.log X < Real.log m := by linarith
      exact (Real.log_lt_log_iff (by linarith) (by linarith)).mp this
    have hlog20 : 1 < Real.log 20 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hA20 : (A : ℝ) ≤ 20 * m := A_le_real hcase hℓ0 hlog20 (by linarith) hm0 hF3 (by
      intro h
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_lt_log (by positivity) h)
    have hA20' : A ≤ 20 * m := by exact_mod_cast hA20
    have hpiA : (Nat.primeCounting A : ℝ) ≤ 40 * m / Real.log m := by
      have h1 : Nat.primeCounting A ≤ Nat.primeCounting (20 * m) :=
        Nat.monotone_primeCounting hA20'
      have h2 := hX (20 * m) (by push_cast; linarith)
      have hlog20m : Real.log m < Real.log ((20 * m : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity)]
        linarith
      have h3 : 2 * ((20 * m : ℕ) : ℝ) / Real.log ((20 * m : ℕ) : ℝ) ≤ 40 * m / Real.log m := by
        have hpos : (0 : ℝ) < Real.log ((20 * m : ℕ) : ℝ) := hℓ0.trans hlog20m
        rw [div_le_div_iff₀ hpos hℓ0]
        push_cast
        have h40 : (0 : ℝ) ≤ 40 * m := by positivity
        have := mul_le_mul_of_nonneg_left hlog20m.le h40
        push_cast at this
        linarith
      calc (Nat.primeCounting A : ℝ) ≤ Nat.primeCounting (20 * m) := by exact_mod_cast h1
        _ ≤ _ := h2
        _ ≤ _ := h3
    have h800 := large_case_real hcase hℓ0 hL0 hm0 hpiA hF4
    have hexp : (a : ℝ) + 1 < m * Real.exp 800 := by
      have := Real.exp_lt_exp.mpr h800
      rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log (by positivity)] at this
      exact this
    have he : 0 < Real.exp 800 := Real.exp_pos _
    have h1e : (0 : ℝ) < 1 + Real.exp 800 := by positivity
    have hkey : Real.exp 800 * m < a := by
      rw [hnam] at hF6
      have e : (1 - 1 / (1 + Real.exp 800)) = Real.exp 800 / (1 + Real.exp 800) := by
        field_simp; ring
      rw [e, div_mul_eq_mul_div, div_lt_iff₀ h1e] at hF6
      linarith
    linarith

end Erdos373Abc
