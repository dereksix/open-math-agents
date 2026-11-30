import OMAStatements.S_oeis_a341322
import Mathlib

open OMA.S_oeis_a341322

theorem OMA.solution : type_of% @OMA.S_oeis_a341322.main := by
  rintro ⟨C, hC⟩
  set D := max C 1
  have hD : 1 ≤ D := le_max_right _ _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp <|
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (16 * D ^ 2)))
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply (Set.finite_Iio ⌈max X 3⌉₊).subset
  rintro _ ⟨k, rfl, hk⟩
  rw [Set.mem_Iio]; by_contra! hle
  set p := P k; set q := P (k + 1); set r := P (k + 2)
  have hpq : p < q := hm (Nat.lt_succ_self k)
  have hqr : q < r := hm (Nat.lt_succ_self (k + 1))
  obtain ⟨d, hd⟩ : ∃ d, r = p + d := ⟨r - p, by omega⟩
  have hnat : 2 * p < d ^ 2 + d := by
    have hmod := Nat.div_add_mod (p * r) (p + r)
    set j := p * r / (p + r)
    rw [hk, hd] at hmod
    have : 4 * j + 3 ≤ 2 * p + d := by nlinarith
    nlinarith
  set L := Real.log p
  have hx : max X 3 ≤ (p : ℝ) := Nat.ceil_le.mp hle
  have hx3 : 3 ≤ (p : ℝ) := (le_max_right _ _).trans hx
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_d9])
  have hsmall : 16 * D ^ 2 * L ^ 4 < p := by
    have := hX p ((le_max_left _ _).trans hx)
    rw [one_mul, add_zero, div_lt_div_iff₀ (by positivity) (by positivity)] at this
    linarith
  have hD1 (n) : ((P (n + 1) : ℝ) - P n) ≤ D * Real.log (P n) ^ 2 :=
    (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have g1 : (q : ℝ) - p ≤ D * L ^ 2 := hD1 k
  have hL2 : L ^ 2 ≤ L ^ 4 := by
    have : 1 ≤ L ^ 2 := by nlinarith
    nlinarith [sq_nonneg L]
  have hDL : D * L ^ 2 ≤ D ^ 2 * L ^ 4 := mul_le_mul (by nlinarith) hL2 (sq_nonneg L) (sq_nonneg D)
  have hlogq : Real.log q ≤ 2 * L := by
    simpa [Real.log_pow] using Real.log_le_log
      (by exact_mod_cast (Nat.prime_nth_prime (k + 1)).pos) (by nlinarith : (q : ℝ) ≤ (p : ℝ) ^ 2)
  have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime (k + 1)).one_lt.le)
  have hdR : (d : ℝ) ≤ 5 * D * L ^ 2 := by
    have h2 : (r : ℝ) - q ≤ D * Real.log q ^ 2 := hD1 (k + 1)
    have hrR : (r : ℝ) = p + d := by exact_mod_cast hd
    have : Real.log q ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    nlinarith
  have hbd : 2 * (p : ℝ) < (d : ℝ) ^ 2 + d := by exact_mod_cast hnat
  have : (d : ℝ) ^ 2 ≤ (5 * D * L ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hdR 2
  nlinarith
