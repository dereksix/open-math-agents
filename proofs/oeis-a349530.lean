import OMAStatements.S_oeis_a349530
import Mathlib

open OMA.S_oeis_a349530

lemma g5 : ∀ x y : ZMod 5, x * (x ^ 4 + 1) - y * (y ^ 4 + 1) = 0 → x = y := by decide
lemma c5 : ∀ y : ZMod 5, 5 * y ^ 4 + 1 ≠ 0 := by decide
lemma g11 : ∀ y t : ZMod 11, (y + 4 * t) * ((y + 4 * t) ^ 4 + 1) - y * (y ^ 4 + 1) = 0 →
    t = 0 ∨ t = 5 ∨ t = 6 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349530.main) := by
  intro h
  have hD := (h.2.2 (5 ^ 9 + 1) 9 (by norm_num) (by decide)).1 (by norm_num) (by norm_num)
  have hle : D (5 ^ 9 + 1) ≤ 11 * 5 ^ 8 := Nat.sInf_le ⟨by norm_num, fun a ha b hb heq => by
    simp only [Finset.coe_Icc, Set.mem_Icc, one_mul, pow_one] at ha hb heq
    set S : ℤ := (b : ℤ) ^ 4 + (b : ℤ) ^ 3 * a + (b : ℤ) ^ 2 * a ^ 2 + (b : ℤ) * a ^ 3 + (a : ℤ) ^ 4 + 1
    have hdvd : (11 * 5 ^ 8 : ℤ) ∣ ((b : ℤ) - a) * S := by
      have hm := Nat.modEq_iff_dvd.mp (show a * (a ^ 4 + 1) ≡ b * (b ^ 4 + 1) [MOD 11 * 5 ^ 8] from heq)
      push_cast at hm
      rwa [show (b : ℤ) * ((b : ℤ) ^ 4 + 1) - a * ((a : ℤ) ^ 4 + 1) = (b - a) * S by ring] at hm
    have h5 : (5 : ℤ) ^ 8 ∣ ((b : ℤ) - a) * S := dvd_trans ⟨11, by ring⟩ hdvd
    have hxy5 : (b : ZMod 5) = (a : ZMod 5) := g5 _ _ <| by
      have : (5 : ℤ) ∣ (b : ℤ) * ((b : ℤ) ^ 4 + 1) - a * ((a : ℤ) ^ 4 + 1) := by
        rw [show (b : ℤ) * ((b : ℤ) ^ 4 + 1) - a * ((a : ℤ) ^ 4 + 1) = (b - a) * S by ring]
        exact dvd_trans ⟨5 ^ 7, by norm_num⟩ h5
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 this
      push_cast at hz; exact hz
    have hS5 : ¬ (5 : ℤ) ∣ S := fun hs => c5 a <| by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 hs
      dsimp [S] at this; push_cast at this; rw [hxy5] at this; convert this using 1; ring
    have hcop : IsCoprime ((5 : ℤ) ^ 8) S :=
      ((Int.prime_iff_natAbs_prime.2 (by decide : Nat.Prime (5 : ℤ).natAbs)).irreducible.coprime_iff_not_dvd.2 hS5).pow_left
    obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right h5
    have hx1 : (1 : ℤ) ≤ b := by exact_mod_cast hb.1
    have hx2 : (b : ℤ) ≤ 5 ^ 9 + 1 := by exact_mod_cast hb.2
    have hy1 : (1 : ℤ) ≤ a := by exact_mod_cast ha.1
    have hy2 : (a : ℤ) ≤ 5 ^ 9 + 1 := by exact_mod_cast ha.2
    have ht_bd : -5 ≤ t ∧ t ≤ 5 := ⟨by nlinarith, by nlinarith⟩
    have h11 : (11 : ℤ) ∣ (b : ℤ) * ((b : ℤ) ^ 4 + 1) - a * ((a : ℤ) ^ 4 + 1) := by
      rw [show (b : ℤ) * ((b : ℤ) ^ 4 + 1) - a * ((a : ℤ) ^ 4 + 1) = (b - a) * S by ring]
      exact dvd_trans ⟨5 ^ 8, by ring⟩ hdvd
    have hT := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).2 h11
    rw [show (b : ℤ) = a + 5 ^ 8 * t by linarith] at hT; push_cast at hT
    rw [show (390625 : ZMod 11) = 4 by decide] at hT
    rcases g11 _ _ hT with h0 | h5' | h6'
    · have : (11 : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).1 h0
      have : t = 0 := by omega
      exact_mod_cast (by linarith : (a : ℤ) = b)
    · have : (11 : ℤ) ∣ t - 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).1 (by push_cast; rw [h5']; decide)
      have : t = 5 := by omega
      obtain rfl : a = 1 := by exact_mod_cast (by linarith : (a : ℤ) = 1)
      obtain rfl : b = 5 ^ 9 + 1 := by exact_mod_cast (by linarith : (b : ℤ) = 5 ^ 9 + 1)
      norm_num at heq
    · have : (11 : ℤ) ∣ t + 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).1 (by push_cast; rw [h6']; decide)
      have : t = -5 := by omega
      obtain rfl : a = 5 ^ 9 + 1 := by exact_mod_cast (by linarith : (a : ℤ) = 5 ^ 9 + 1)
      obtain rfl : b = 1 := by exact_mod_cast (by linarith : (b : ℤ) = 1)
      norm_num at heq⟩
  omega
