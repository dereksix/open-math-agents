import OMAStatements.S_oeis_a290278
import Mathlib

open OMA.S_oeis_a290278

lemma d_step {b : ℕ} (q r : ℕ) (hb : 2 ≤ b) (hr : r < b) : d b (b * q + r) = d b q + r := by
  unfold d
  rcases eq_or_ne (r + q) 0 with h | h
  · simp [Nat.eq_zero_of_add_eq_zero_right h, Nat.eq_zero_of_add_eq_zero_left h]
  · rw [add_comm (b * q), Nat.digits_add b (by omega) r q hr (by omega)]; simp [add_comm]

lemma sdiv {m c n : ℕ} (hc : 0 < c) (hq : n / c < m) :
    c * m - 1 - n = c * (m - 1 - n / c) + (c - 1 - n % c) := by
  obtain ⟨w, rfl⟩ : ∃ w, m = n / c + 1 + w := ⟨m - 1 - n / c, by omega⟩
  have := Nat.div_add_mod n c
  have := Nat.mod_lt n hc
  rw [show n / c + 1 + w - 1 - n / c = w by omega,
      show c * (n / c + 1 + w) = c * (n / c) + c + c * w by ring]
  omega

lemma compl {b i : ℕ} (hb : 2 ≤ b) (hi : 0 < i) (hib : i ≤ b) :
    ∀ t x, x < i * b ^ t → d b x + d b (i * b ^ t - 1 - x) = t * (b - 1) + (i - 1)
  | 0, x, hx => by
    simp at hx ⊢
    have h1 := d_step 0 x hb (by omega); have h2 := d_step 0 (i - 1 - x) hb (by omega)
    simp [d] at h1 h2; unfold d; omega
  | t + 1, x, hx => by
    have hp : i * b ^ (t + 1) = b * (i * b ^ t) := by rw [pow_succ]; ring
    have hq : x / b < i * b ^ t := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
    have hr : x % b < b := Nat.mod_lt _ (by omega)
    have h1 : d b x = d b (x / b) + x % b := by conv_lhs => rw [← Nat.div_add_mod x b]; exact d_step _ _ hb hr
    rw [h1, hp, sdiv (by omega) hq, d_step _ _ hb (by omega), Nat.add_one_mul]
    have := compl hb hi hib t (x / b) hq; omega

lemma key {b i k n : ℕ} (hb : 2 ≤ b) (hi : i ∣ b) (hk : 0 < k) (hn : n ≤ b ^ k - 1) :
    d b (i * n) + d b (i * (b ^ k - 1 - n)) = k * (b - 1) := by
  obtain ⟨c, rfl⟩ := hi
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun e => by simp [e] at hb
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at hb
  set B := i * c
  have hp : B ^ (t + 1) = c * (i * B ^ t) := by rw [pow_succ]; dsimp [B]; ring
  have hpos : 0 < B ^ (t + 1) := pow_pos (by omega) _
  have hq : n / c < i * B ^ t := (Nat.div_lt_iff_lt_mul hc0).2 (by rw [mul_comm _ c, ← hp]; omega)
  have hr : n % c < c := Nat.mod_lt _ hc0
  have hd := Nat.div_add_mod n c
  have e1 : d B (i * n) = d B (n / c) + i * (n % c) := by
    rw [show i * n = B * (n / c) + i * (n % c) by dsimp [B]; nlinarith]
    exact d_step _ _ hb (Nat.mul_lt_mul_of_pos_left hr hi0)
  have e2 : d B (i * (B ^ (t + 1) - 1 - n)) = d B (i * B ^ t - 1 - n / c) + i * (c - 1 - n % c) := by
    rw [hp, sdiv hc0 hq, show i * (c * (i * B ^ t - 1 - n / c) + (c - 1 - n % c)) =
        B * (i * B ^ t - 1 - n / c) + i * (c - 1 - n % c) by dsimp [B]; ring]
    exact d_step _ _ hb (Nat.mul_lt_mul_of_pos_left (by omega) hi0)
  have hic : i ≤ B := Nat.le_mul_of_pos_right _ hc0
  have h3 := compl hb hi0 hic t (n / c) hq
  have he5 : i * (n % c) + i * (c - 1 - n % c) = B - i := by
    rw [← mul_add, show n % c + (c - 1 - n % c) = c - 1 by omega, Nat.mul_sub, mul_one]
  rw [e1, e2, Nat.add_one_mul]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a290278.main := fun _ _ _ _ _ hb hi hj hk hn => by
  have := key hb hi hk hn; have := key hb hj hk hn; omega
