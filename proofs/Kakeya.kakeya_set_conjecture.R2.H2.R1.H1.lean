import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
import Mathlib

open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1.H1 := by
  intro f hf
  by_contra hcon0
  have hcon : ∀ k : ℕ, f k ≤ ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) :=
    fun k => not_lt.mp (fun h => hcon0 ⟨k, h⟩)
  have hs : HasSum (fun k : ℕ => 1 / (4 * ((k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 24) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have h0 : ∑ i ∈ Finset.range 1, 1 / ((i : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [h0, sub_zero] at h1
    have h2 := h1.mul_left (1 / 4 : ℝ)
    have hfun : (fun k : ℕ => 1 / (4 * ((k : ℝ) + 1) ^ 2))
        = fun i : ℕ => 1 / 4 * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) := by
      funext k
      push_cast
      field_simp
    have hval : Real.pi ^ 2 / 24 = 1 / 4 * (Real.pi ^ 2 / 6) := by ring
    rw [hfun, hval]
    exact h2
  have hlt : Real.pi ^ 2 / 24 < 1 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hle : ∑' k, f k ≤ ENNReal.ofReal (Real.pi ^ 2 / 24) := by
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
    exact ENNReal.tsum_le_tsum hcon
  have h3 : (1 : ℝ≥0∞) < 1 := lt_of_le_of_lt (hf.trans hle)
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hlt)
  exact lt_irrefl _ h3
