import OMAStatements.S_oeis_a061078
import Mathlib

open OMA.S_oeis_a061078

lemma low_ge : ∀ k m, 10 ^ k ≤ m → 0 ∉ Nat.digits 10 m → 10 ^ k ≤ 9 * (m % 10 ^ k) + 1
  | 0, _, _, _ => by simp
  | k + 1, m, hm, h => by
    have hm10 : 10 ≤ m := (Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)).trans hm
    rw [Nat.digits_def' (by decide) (by omega), List.mem_cons, not_or] at h
    have := low_ge k (m / 10) (by rw [Nat.le_div_iff_mul_le (by decide)]; simpa [pow_succ] using hm) h.2
    rw [pow_succ', Nat.mod_mul]; omega

lemma fives_eq : ∀ r, 9 * fives r + 5 = 5 * 10 ^ r
  | 0 => rfl
  | r + 1 => by have := fives_eq r; simp [fives, List.replicate_succ, Nat.ofDigits_cons, pow_succ] at *; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a061078.main := by
  intro a b p ha h2 _ j hj
  have hp : 0 < p := Nat.pos_of_ne_zero fun e => h2 (e ▸ dvd_zero 2)
  set r := min (a - 1) b
  set N := 5 ^ a * 2 ^ b * p
  have hN : 1 ≤ N := Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hp
  obtain ⟨q, hq⟩ : 10 ^ (r + 1) ∣ 2 * N := by
    rw [show (10 : ℕ) ^ (r + 1) = 5 ^ (r + 1) * 2 ^ (r + 1) by rw [← mul_pow]; rfl,
        show 2 * N = 5 ^ a * 2 ^ (b + 1) * p by dsimp [N]; ring]
    exact (mul_dvd_mul (pow_dvd_pow 5 (by omega)) (pow_dvd_pow 2 (by omega))).mul_right p
  have hf := fives_eq r
  have hp10 : 10 ^ (r + 1) = 10 ^ r * 10 := pow_succ 10 r
  unfold partialSum
  rw [show N + j = (N - 1) + (j + 1) by omega, Finset.sum_range_add, add_eq_left]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_range] at hx
  by_contra h
  have h0 : 0 ∉ Nat.digits 10 (2 * (N - 1 + x + 1)) := fun m => h (List.prod_eq_zero m)
  have e : 2 * (N - 1 + x + 1) = 10 ^ (r + 1) * q + 2 * x := by omega
  have hle : 10 ^ (r + 1) ≤ 10 ^ (r + 1) * q + 2 * x := by
    rcases q with _ | q <;> [omega; nlinarith]
  have := low_ge (r + 1) _ (e ▸ hle) (e ▸ h0)
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this
  omega
