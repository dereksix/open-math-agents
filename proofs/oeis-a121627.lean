import OMAStatements.S_oeis_a121627

open OMA.S_oeis_a121627 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121627.main := by
  have hre (j : ℕ) : (k (j + 1)).re = (j + 1) * ((k j).re - (k j).im) := by
    change ((j : ℤ) + 1) * (k j).re + -1 * ((j : ℤ) + 1) * (k j).im = _; ring
  have him (j : ℕ) : (k (j + 1)).im = (j + 1) * ((k j).re + (k j).im) := by
    change ((j : ℤ) + 1) * (k j).im + ((j : ℤ) + 1) * (k j).re = _; ring
  have inv (j : ℕ) :
      (j % 4 = 0 → (k j).im = 0 ∧ (k j).re ≠ 0) ∧
      (j % 4 = 1 → (k j).im = (k j).re ∧ (k j).re ≠ 0) ∧
      (j % 4 = 2 → (k j).re = 0 ∧ (k j).im ≠ 0) ∧
      (j % 4 = 3 → (k j).im = -(k j).re ∧ (k j).re ≠ 0) := by
    induction j with
    | zero => exact ⟨fun _ => ⟨rfl, one_ne_zero⟩, by decide, by decide, by decide⟩
    | succ j ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have hc : ((j : ℤ) + 1) ≠ 0 := by positivity
      rw [hre, him]
      exact ⟨fun h => by obtain ⟨e, x⟩ := h3 (by omega); exact ⟨by rw [e]; ring, mul_ne_zero hc (by omega)⟩,
             fun h => by obtain ⟨e, x⟩ := h0 (by omega); exact ⟨by rw [e]; ring, mul_ne_zero hc (by omega)⟩,
             fun h => by obtain ⟨e, x⟩ := h1 (by omega); exact ⟨by rw [e]; ring, mul_ne_zero hc (by omega)⟩,
             fun h => by obtain ⟨e, x⟩ := h2 (by omega); exact ⟨by rw [e]; ring, mul_ne_zero hc (by omega)⟩⟩
  intro n m _ hnm han ham hz
  dsimp [a] at *
  obtain ⟨h0, h1, h2, h3⟩ := inv n
  have : n % 4 ≠ 2 := fun h => han (h2 h).1
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3) with hr | hr | hr
  · obtain ⟨e, hx⟩ := h0 hr
    have hn1 : (k (n + 1)).re = (k n).re * (n + 1) := by rw [hre, e]; ring
    obtain rfl : m = n + 1 := by
      by_contra h; exact mul_ne_zero hx (by positivity) (hn1 ▸ hz (n + 1) (by omega) (by omega))
    rw [hn1, Nat.cast_add_one, Int.mul_ediv_cancel_left _ hx]
    exact ⟨dvd_mul_right _ _, dvd_rfl⟩
  · obtain ⟨e, hx⟩ := h1 hr
    have hz1 : (k (n + 1)).re = 0 := by rw [hre, e]; ring
    have hn2 : (k (n + 2)).re = (k n).re * (-(2 * (n + 1) * (n + 2))) := by
      rw [hre (n + 1), hz1, him, e]; push_cast; ring
    have hne : (k (n + 2)).re ≠ 0 := hn2 ▸ mul_ne_zero hx (neg_ne_zero.2 (by positivity))
    obtain rfl : m = n + 2 := by
      rcases (by omega : m = n + 1 ∨ m = n + 2 ∨ n + 2 < m) with rfl | rfl | h
      · exact (ham hz1).elim
      · rfl
      · exact (hne (hz (n + 2) (by omega) h)).elim
    rw [hn2, Int.mul_ediv_cancel_left _ hx]
    exact ⟨dvd_mul_right _ _, ⟨-2 * (n + 1), by push_cast; ring⟩⟩
  · obtain ⟨e, hx⟩ := h3 hr
    have hn1 : (k (n + 1)).re = (k n).re * (2 * (n + 1)) := by rw [hre, e]; ring
    obtain rfl : m = n + 1 := by
      by_contra h; exact mul_ne_zero hx (by positivity) (hn1 ▸ hz (n + 1) (by omega) (by omega))
    rw [hn1, Int.mul_ediv_cancel_left _ hx]
    exact ⟨dvd_mul_right _ _, ⟨2, by push_cast; ring⟩⟩
