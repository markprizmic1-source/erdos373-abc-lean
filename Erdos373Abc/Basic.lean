module

public import Erdos373Abc.Bridge

/-!
# Erdős Problem 373 under abc: what a solution forces

Let `n! = a₁! a₂! ⋯ a_k!` with `n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ a_k ≥ 2`. Put `a = a₁`, `A = a₂` and
`Δ = (a+1)(a+2)⋯n = n!/a!`, so `Δ = a₂! ⋯ a_k!`. This file proves the facts used later:

* every prime factor of `Δ` is at most `A`, and `A! ∣ Δ` (`sol_of_mem`, the structure `Sol`);
* there is no prime in `(a, n]`, and `n < 2a` by Bertrand's postulate;
* `A! ≤ n^(n-a)`;
* `(a+1)^(n-a) ≤ (n-a)^(n-a) · n^π(A)`, from `Δ = (n-a)! · C(n, n-a)` and the bound
  `p^(v_p C(n,k)) ≤ n`;
* the product of the radicals of `a+1, …, n` is at most `(n-a)! · primorial A`;
* two applications of the abc inequality: to `(n-1) + 1 = n`, and to `x + (y-x) = y` for two
  elements `x < y` of `(a, n]` whose radicals are small (they exist by the bound on the product of
  the radicals).
-/

@[expose] public section

open Finset
open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`. Verbatim from formal-conjectures
(`FormalConjectures/ErdosProblems/373.lean`).
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

end Erdos373

namespace Erdos373Abc

open AbcConsequences

/-! ### Products over intervals -/

lemma prod_Ioc_zero (n : ℕ) : ∏ x ∈ Ioc 0 n, x = n ! := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_Ioc_succ_top (Nat.zero_le k), ih, Nat.factorial_succ, mul_comm]

lemma factorial_eq_mul_prod {a n : ℕ} (h : a ≤ n) : n ! = a ! * ∏ x ∈ Ioc a n, x := by
  rw [← prod_Ioc_zero n, ← prod_Ioc_zero a, Finset.prod_Ioc_consecutive _ (Nat.zero_le a) h]

/-- The number of multiples of `q` in `(a, n]` is at most `(n - a)/q + 1`. -/
lemma card_filter_dvd_Ioc_le {a n q : ℕ} (han : a ≤ n) (hq : 0 < q) :
    #((Ioc a n).filter (q ∣ ·)) ≤ (n - a) / q + 1 := by
  have hunion : Ioc 0 n = Ioc 0 a ∪ Ioc a n :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) han).symm
  have hdisj : Disjoint (Ioc 0 a) (Ioc a n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Ioc] at hx1 hx2
    omega
  have hcard : #((Ioc 0 n).filter (q ∣ ·)) =
      #((Ioc 0 a).filter (q ∣ ·)) + #((Ioc a n).filter (q ∣ ·)) := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have h1 : n / q ≤ a / q + (n - a) / q + 1 := by
    have := Nat.add_div (a := a) (b := n - a) hq
    rw [Nat.add_sub_cancel' han] at this
    split_ifs at this <;> omega
  omega

/-! ### Radicals -/

/-- If every prime factor of `m` divides `M > 0`, then `rad m ≤ M`. -/
lemma rad_le_of_primes_dvd {m M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ M) : naturalRadical m ≤ M := by
  have hsub : m.primeFactors ⊆ M.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hM.ne'⟩
  unfold naturalRadical
  exact Nat.le_of_dvd hM
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))

lemma dvd_rad {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ∣ m) : p ∣ naturalRadical m :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hm⟩)

/-- **abc without a coprimality hypothesis.** If `A + B = C` with `A, B ≥ 1` and every prime
factor of `A * C` divides `P`, then `C ≤ K (P B)^{1+ε}`. (Divide by `g = gcd(A, C)`: the radical of
the reduced triple is at most `P · B / g`, and the factor `g` cancels.) -/
lemma abc_gcd {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hab : NaturalInequalityAt ε K)
    {A B C P : ℕ} (hA : 0 < A) (hB : 0 < B) (hsum : A + B = C) (hP : 0 < P)
    (hPdiv : ∀ p, p.Prime → p ∣ A * C → p ∣ P) :
    (C : ℝ) ≤ K * ((P : ℝ) * B) ^ (1 + ε) := by
  have hC : 0 < C := by omega
  set g := Nat.gcd A C with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A C
  have hgC : g ∣ C := Nat.gcd_dvd_right A C
  have hgB : g ∣ B := by
    have : B = C - A := by omega
    rw [this]; exact Nat.dvd_sub hgC hgA
  obtain ⟨a, ha⟩ := hgA
  obtain ⟨b, hb⟩ := hgB
  obtain ⟨c, hc⟩ := hgC
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have habc : a + b = c := by
    have : g * (a + b) = g * c := by rw [mul_add, ← ha, ← hb, ← hc, hsum]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hcop : Nat.Coprime a c := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := C) (by rw [← hg]; exact hg0)
    rw [← hg, ha, hc, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
    exact this
  have hcopab : Nat.Coprime a b := by
    rw [← habc] at hcop
    exact Nat.coprime_add_self_right.mp (by rwa [add_comm] at hcop)
  have key := hab a b c ha0 hb0 hcopab habc
  have hrad : naturalRadical (a * b * c) ≤ P * b := by
    apply rad_le_of_primes_dvd (Nat.mul_pos hP hb0)
    intro p hp hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_right (ha ▸ Dvd.dvd.mul_left h2 g) C)) b
      · exact Dvd.dvd.mul_left h2 P
    · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_left (hc ▸ Dvd.dvd.mul_left h1 g) A)) b
  have hradR : (naturalRadical (a * b * c) : ℝ) ≤ (P : ℝ) * b := by exact_mod_cast hrad
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have h1 : (c : ℝ) ≤ K * ((P : ℝ) * b) ^ (1 + ε) :=
    key.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR (by linarith)) hK)
  have hCR : (C : ℝ) = g * c := by rw [hc]; push_cast; ring
  have hBR : (B : ℝ) = g * b := by rw [hb]; push_cast; ring
  rw [hCR, hBR]
  have hpos : (0 : ℝ) ≤ (P : ℝ) * b := by positivity
  calc (g : ℝ) * c ≤ g * (K * ((P : ℝ) * b) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * ((g : ℝ) * ((P : ℝ) * b) ^ (1 + ε)) := by ring
    _ ≤ K * ((g : ℝ) ^ (1 + ε) * ((P : ℝ) * b) ^ (1 + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos _)
        calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hgR (by linarith)
    _ = K * ((P : ℝ) * (g * b)) ^ (1 + ε) := by
        rw [← Real.mul_rpow (by positivity) hpos]; ring_nf

/-! ### Products of radicals over a block of consecutive integers -/

/-- Exchanging the two products: `∏_{q ∈ P} q^{#{x ∈ B : q ∣ x}} = ∏_{x ∈ B} ∏_{q ∈ P, q ∣ x} q`. -/
lemma prod_pow_card_filter_eq (P B : Finset ℕ) :
    ∏ q ∈ P, q ^ #(B.filter (q ∣ ·)) = ∏ x ∈ B, ∏ q ∈ P.filter (· ∣ x), q := by
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]

lemma prod_filter_dvd_le {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {x : ℕ} (hx : x ≠ 0) :
    ∏ q ∈ P.filter (· ∣ x), q ≤ x := by
  have hsub : P.filter (· ∣ x) ⊆ x.primeFactors := by
    intro q hq
    rw [mem_filter] at hq
    exact Nat.mem_primeFactors.mpr ⟨hP q hq.1, hq.2, hx⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx)
    ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd x))

lemma prod_filter_dvd_eq_rad {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {x : ℕ} (hx : x ≠ 0)
    (hxP : ∀ q, q.Prime → q ∣ x → q ∈ P) :
    ∏ q ∈ P.filter (· ∣ x), q = naturalRadical x := by
  have : P.filter (· ∣ x) = x.primeFactors := by
    ext q
    rw [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hP q h1, h2, hx⟩
    · rintro ⟨h1, h2, _⟩
      exact ⟨hxP q h1 h2, h2⟩
  rw [this]
  rfl

/-- **The product of the radicals of a block.** If every prime factor of every element of
`(a, n]` is at most `A`, then `∏_{a < x ≤ n} rad x ≤ (n - a)! · primorial A`. -/
lemma prod_rad_le {a n A : ℕ} (han : a ≤ n)
    (hprime : ∀ x ∈ Ioc a n, ∀ p, p.Prime → p ∣ x → p ≤ A) :
    ∏ x ∈ Ioc a n, naturalRadical x ≤ (n - a) ! * primorial A := by
  set P := (range (A + 1)).filter Nat.Prime with hPdef
  have hP : ∀ q ∈ P, q.Prime := fun q hq => (mem_filter.mp hq).2
  have hmemP : ∀ x ∈ Ioc a n, ∀ q, q.Prime → q ∣ x → q ∈ P := by
    intro x hx q hq hqx
    rw [hPdef, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (hprime x hx q hq hqx), hq⟩
  have hx0 : ∀ x ∈ Ioc a n, x ≠ 0 := fun x hx => by rw [mem_Ioc] at hx; omega
  -- the product of radicals as a product over primes
  have h1 : ∏ x ∈ Ioc a n, naturalRadical x = ∏ q ∈ P, q ^ #((Ioc a n).filter (q ∣ ·)) := by
    rw [prod_pow_card_filter_eq]
    exact Finset.prod_congr rfl fun x hx =>
      (prod_filter_dvd_eq_rad hP (hx0 x hx) (hmemP x hx)).symm
  -- the same expression over `(0, n - a]` is at most `(n - a)!`
  have h2 : ∏ q ∈ P, q ^ ((n - a) / q) ≤ (n - a) ! := by
    have : ∏ q ∈ P, q ^ ((n - a) / q) = ∏ q ∈ P, q ^ #((Ioc 0 (n - a)).filter (q ∣ ·)) :=
      Finset.prod_congr rfl fun q _ => by rw [Nat.Ioc_filter_dvd_card_eq_div]
    rw [this, prod_pow_card_filter_eq, ← prod_Ioc_zero]
    apply Finset.prod_le_prod
    intro x hx
    rw [mem_Ioc] at hx
    exact prod_filter_dvd_le hP (by omega)
  have h3 : ∀ q ∈ P, q ^ #((Ioc a n).filter (q ∣ ·)) ≤ q ^ ((n - a) / q) * q := by
    intro q hq
    have hq1 : 1 ≤ q := (hP q hq).one_lt.le
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hq1 (card_filter_dvd_Ioc_le han hq1)
  calc ∏ x ∈ Ioc a n, naturalRadical x = ∏ q ∈ P, q ^ #((Ioc a n).filter (q ∣ ·)) := h1
    _ ≤ ∏ q ∈ P, (q ^ ((n - a) / q) * q) :=
        Finset.prod_le_prod h3
    _ = (∏ q ∈ P, q ^ ((n - a) / q)) * ∏ q ∈ P, q := Finset.prod_mul_distrib
    _ ≤ (n - a) ! * primorial A := by
        apply Nat.mul_le_mul h2
        rfl

/-- **Pigeonhole.** If `#B ≥ 2`, all `f x ≥ 1` and `∏_{x ∈ B} f x ≤ Q`, then two distinct
elements `x < y` of `B` have `f x ^ (#B - 1) ≤ Q` and `f y ^ (#B - 1) ≤ Q`. -/
lemma exists_two_small {B : Finset ℕ} {f : ℕ → ℕ} {Q : ℕ} (hB : 2 ≤ #B)
    (hf : ∀ x ∈ B, 1 ≤ f x) (hprod : ∏ x ∈ B, f x ≤ Q) :
    ∃ x ∈ B, ∃ y ∈ B, x < y ∧ f x ^ (#B - 1) ≤ Q ∧ f y ^ (#B - 1) ≤ Q := by
  set T := B.filter (fun x => f x ^ (#B - 1) ≤ Q) with hT
  have hTcard : 1 < #T := by
    by_contra hcon
    push Not at hcon
    have hsd : #(B \ T) = #B - #T := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hlarge : ∀ x ∈ B \ T, Q + 1 ≤ f x ^ (#B - 1) := by
      intro x hx
      rw [mem_sdiff, hT, mem_filter] at hx
      push Not at hx
      exact hx.2 hx.1
    have hA : (Q + 1) ^ #(B \ T) ≤ (∏ x ∈ B \ T, f x) ^ (#B - 1) := by
      rw [← Finset.prod_pow]
      exact Finset.pow_card_le_prod _ _ _ hlarge
    have hB' : ∏ x ∈ B \ T, f x ≤ Q :=
      (Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
        (fun x hx _ => hf x hx)).trans hprod
    have hC : (Q + 1) ^ (#B - 1) ≤ (Q + 1) ^ #(B \ T) :=
      Nat.pow_le_pow_right (Nat.succ_pos Q) (by omega)
    have hD : (∏ x ∈ B \ T, f x) ^ (#B - 1) ≤ Q ^ (#B - 1) := Nat.pow_le_pow_left hB' _
    have hE : Q ^ (#B - 1) < (Q + 1) ^ (#B - 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self Q) (by omega)
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hTcard
  rw [hT, mem_filter] at hx hy
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, hx.1, y, hy.1, h, hx.2, hy.2⟩
  · exact ⟨y, hy.1, x, hx.1, h, hy.2, hx.2⟩

/-! ### Solutions -/

/-- What a nontrivial solution `n! = a! · A! ⋯` with `n - 1 > a ≥ A ≥ ⋯ ≥ 2` gives: with
`Δ = ∏_{a < x ≤ n} x = n!/a!`, every prime factor of `Δ` is at most `A`, and `A! ∣ Δ`. -/
structure Sol (n a A : ℕ) : Prop where
  two_le : a + 2 ≤ n
  two_le_A : 2 ≤ A
  A_le : A ≤ a
  prime_le : ∀ p : ℕ, p.Prime → p ∣ ∏ x ∈ Ioc a n, x → p ≤ A
  fact_dvd : A ! ∣ ∏ x ∈ Ioc a n, x

theorem sol_of_mem {n : ℕ} {l : List ℕ} (h : (n, l) ∈ Erdos373.S) : ∃ a A, Sol n a A := by
  simp only [Erdos373.S, Set.mem_ofPred_eq] at h
  obtain ⟨hfac, hsort, hhead, hgt⟩ := h
  cases l with
  | nil =>
    exfalso
    simp only [List.map_nil, List.prod_nil, List.headI_nil] at hfac hhead
    have := Nat.factorial_eq_one.mp hfac
    omega
  | cons a t =>
    simp only [List.headI_cons] at hhead
    have ha2 : a + 2 ≤ n := by omega
    have hΔ : ∏ x ∈ Ioc a n, x = (t.map Nat.factorial).prod := by
      rw [List.map_cons, List.prod_cons, factorial_eq_mul_prod (by omega : a ≤ n)] at hfac
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) hfac
    cases t with
    | nil =>
      exfalso
      simp only [List.map_nil, List.prod_nil] at hΔ
      have hn : n ∣ ∏ x ∈ Ioc a n, x := Finset.dvd_prod_of_mem _ (by rw [mem_Ioc]; omega)
      rw [hΔ] at hn
      have := Nat.le_of_dvd one_pos hn
      omega
    | cons A u =>
      have hs := List.pairwise_cons.mp hsort
      have hs2 := List.pairwise_cons.mp hs.2
      have hAa : A ≤ a := hs.1 A (by simp)
      have hA2 : 2 ≤ A := hgt A (by simp)
      have hle : ∀ b ∈ A :: u, b ≤ A := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_rfl
        · exact hs2.1 b hb
      refine ⟨a, A, ha2, hA2, hAa, ?_, ?_⟩
      · intro p hp hpd
        rw [hΔ] at hpd
        obtain ⟨y, hy, hpy⟩ := (Prime.dvd_prod_iff hp.prime).mp hpd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact ((Nat.Prime.dvd_factorial hp).mp hpy).trans (hle b hb)
      · rw [hΔ, List.map_cons, List.prod_cons]
        exact Dvd.intro _ rfl

namespace Sol

variable {n a A : ℕ}

lemma a_le (h : Sol n a A) : a ≤ n := by have := h.two_le; omega

lemma two_le_a (h : Sol n a A) : 2 ≤ a := h.two_le_A.trans h.A_le

lemma not_prime (h : Sol n a A) {x : ℕ} (hx : x ∈ Ioc a n) : ¬ x.Prime := by
  intro hp
  have h1 := h.prime_le x hp (Finset.dvd_prod_of_mem _ hx)
  have h2 := h.A_le
  rw [mem_Ioc] at hx
  omega

/-- By Bertrand's postulate there is a prime in `(a, 2a]`; it is not in `(a, n]`, so `n < 2a`. -/
lemma lt_two_mul (h : Sol n a A) : n < 2 * a := by
  have ha : a ≠ 0 := by have := h.two_le_a; omega
  obtain ⟨p, hp, hap, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul a ha
  by_contra hcon
  exact h.not_prime (mem_Ioc.mpr ⟨hap, by omega⟩) hp

lemma prime_le_of_mem (h : Sol n a A) {x : ℕ} (hx : x ∈ Ioc a n) {p : ℕ} (hp : p.Prime)
    (hpx : p ∣ x) : p ≤ A :=
  h.prime_le p hp (hpx.trans (Finset.dvd_prod_of_mem _ hx))

lemma prod_pos (h : Sol n a A) : 0 < ∏ x ∈ Ioc a n, x :=
  Finset.prod_pos fun x hx => by rw [mem_Ioc] at hx; omega

/-- `A! ≤ Δ ≤ n^(n-a)`. -/
lemma factorial_le (h : Sol n a A) : A ! ≤ n ^ (n - a) := by
  calc A ! ≤ ∏ x ∈ Ioc a n, x := Nat.le_of_dvd h.prod_pos h.fact_dvd
    _ ≤ n ^ #(Ioc a n) := Finset.prod_le_pow_card _ _ _ (fun x hx => (mem_Ioc.mp hx).2)
    _ = n ^ (n - a) := by rw [Nat.card_Ioc]

lemma prod_eq_descFactorial (h : Sol n a A) : ∏ x ∈ Ioc a n, x = n.descFactorial (n - a) := by
  have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
  rw [Nat.sub_sub_self h.a_le, factorial_eq_mul_prod h.a_le] at h1
  exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) h1).symm

/-- `C(n, n-a) ≤ n^π(A)`: every prime power `p^(v_p C)` is at most `n`, and only primes `p ≤ A`
occur. -/
lemma choose_le (h : Sol n a A) : n.choose (n - a) ≤ n ^ Nat.primeCounting A := by
  set C := n.choose (n - a) with hCdef
  have hn : 0 < n := by have := h.two_le; omega
  have hC0 : C ≠ 0 := (Nat.choose_pos (Nat.sub_le n a)).ne'
  have hCdvd : C ∣ ∏ x ∈ Ioc a n, x := by
    rw [h.prod_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.intro_left _ rfl
  have hC : C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hC0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hsub : C.primeFactors ⊆ Nat.primesBelow (A + 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le (h.prime_le p hpp ((Nat.dvd_of_mem_primeFactors hp).trans hCdvd)),
      hpp⟩
  have hcard : #C.primeFactors ≤ Nat.primeCounting A := by
    have := Finset.card_le_card hsub
    rwa [Nat.primesBelow_card_eq_primeCounting'] at this
  calc C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := hC
    _ ≤ n ^ #C.primeFactors :=
        Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_factorization_choose_le hn)
    _ ≤ n ^ Nat.primeCounting A := Nat.pow_le_pow_right hn hcard

/-- `(a+1)^(n-a) ≤ (n-a)^(n-a) · n^π(A)`. -/
lemma pow_le (h : Sol n a A) :
    (a + 1) ^ (n - a) ≤ (n - a) ^ (n - a) * n ^ Nat.primeCounting A := by
  have h1 := Nat.pow_sub_le_descFactorial n (n - a)
  have h2 : n + 1 - (n - a) = a + 1 := by have := h.a_le; omega
  rw [h2, Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.mul_le_mul (Nat.factorial_le_pow _) h.choose_le)

/-- **abc applied to `(n - 1) + 1 = n`.** Both `n - 1` and `n` lie in `(a, n]`, so their prime
factors are at most `A` and divide `primorial A ≤ 4^A`. -/
lemma abc_first (h : Sol n a A) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hab : NaturalInequalityAt ε K) :
    (n : ℝ) ≤ K * ((4 : ℝ) ^ A) ^ (1 + ε) := by
  have hn2 := h.two_le
  have key := abc_gcd hε hK hab (A := n - 1) (B := 1) (C := n) (P := primorial A)
    (by omega) one_pos (by omega) (primorial_pos A) (by
      intro p hp hpd
      have hp' : p ≤ A := by
        rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
        · exact h.prime_le_of_mem (mem_Ioc.mpr ⟨by omega, by omega⟩) hp h1
        · exact h.prime_le_of_mem (mem_Ioc.mpr ⟨by omega, le_rfl⟩) hp h1
      unfold primorial
      apply Finset.dvd_prod_of_mem
      rw [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le hp', hp⟩)
  have hpr : ((primorial A : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ A := by
    have := primorial_le_four_pow A
    rw [Nat.cast_one, mul_one]
    exact_mod_cast this
  exact key.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hpr (by linarith)) hK)

/-- **abc applied inside the block.** Two elements `x < y` of `(a, n]` with
`rad(x)^(n-a-1), rad(y)^(n-a-1) ≤ (n-a)! · primorial A` exist; abc applied to `x + (y - x) = y`
gives `a + 1 ≤ y ≤ K (R (n - a))^(1+ε)` with `R = rad(x) rad(y)`. -/
lemma abc_second (h : Sol n a A) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hab : NaturalInequalityAt ε K) :
    ∃ R : ℕ, 1 ≤ R ∧ R ^ (n - a - 1) ≤ ((n - a) ! * primorial A) ^ 2 ∧
      ((a + 1 : ℕ) : ℝ) ≤ K * ((R : ℝ) * (n - a : ℕ)) ^ (1 + ε) := by
  have hn2 := h.two_le
  have hcard : #(Ioc a n) = n - a := Nat.card_Ioc a n
  obtain ⟨x, hx, y, hy, hxy, hxr, hyr⟩ := exists_two_small (f := naturalRadical)
    (Q := (n - a) ! * primorial A) (B := Ioc a n) (by omega)
    (fun x _ => naturalRadical_pos x) (prod_rad_le h.a_le fun x hx p hp hpx =>
      h.prime_le_of_mem hx hp hpx)
  rw [hcard] at hxr hyr
  rw [mem_Ioc] at hx hy
  refine ⟨naturalRadical x * naturalRadical y,
    Nat.mul_pos (naturalRadical_pos x) (naturalRadical_pos y), ?_, ?_⟩
  · rw [mul_pow, sq]
    exact Nat.mul_le_mul hxr hyr
  · have key := abc_gcd hε hK hab (A := x) (B := y - x) (C := y)
      (P := naturalRadical x * naturalRadical y) (by omega) (by omega) (by omega)
      (Nat.mul_pos (naturalRadical_pos x) (naturalRadical_pos y)) (by
        intro p hp hpd
        rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
        · exact Dvd.dvd.mul_right (dvd_rad hp (by omega) h1) _
        · exact Dvd.dvd.mul_left (dvd_rad hp (by omega) h1) _)
    have hy' : ((a + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ y)
    have hd : ((y - x : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : y - x ≤ n - a)
    refine hy'.trans (key.trans (mul_le_mul_of_nonneg_left ?_ hK))
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    push_cast
    exact mul_le_mul_of_nonneg_left hd (by positivity)

end Sol

end Erdos373Abc
