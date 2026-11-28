import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2
import Mathlib

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1

def H1 : Prop := ∀ f : ℕ → ℝ≥0∞, 1 ≤ ∑' k, f k →
    ∃ k : ℕ, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) < f k

def H2 : Prop := ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (k : ℕ) (Y : Set (Fin m → ℝ)) (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)))
      (J : Finset ℕ) (x : ℕ → EuclideanSpace ℝ (Fin (m + 1))) (ρ : ℕ → ℝ),
      Y ⊆ Set.Icc 0 1 →
      ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) < volume Y →
      (∀ j ∈ J, (1 / 2 : ℝ) ^ (k + 1) < ρ j ∧ ρ j ≤ (1 / 2 : ℝ) ^ k) →
      (∀ y ∈ Y, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) <
        volume {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ ∃ j ∈ J,
          p y + s • (‖(WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ •
            (WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1))))
          ∈ Metric.closedBall (x j) (ρ j)}) →
      c ≤ (J.card : ℝ) * ((1 / 2 : ℝ) ^ k) ^ ((m : ℝ) + 1 - ε)

lemma exists_cover_lt {n : ℕ} {d : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : μH[d] K = 0) {r b : ℝ≥0∞} (hr : 0 < r) (hb : 0 < b) :
    ∃ t : ℕ → Set (EuclideanSpace ℝ (Fin n)), K ⊆ ⋃ k, t k ∧ (∀ k, ediam (t k) ≤ r) ∧
      ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d < b := by
  have h := (Measure.hausdorffMeasure_apply d K).symm.le
  rw [h0] at h
  have h1 := lt_of_le_of_lt ((le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
    ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ ⋃ k, t k) (_ : ∀ k, ediam (t k) ≤ r),
      ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d) r hr).trans h) hb
  simp only [iInf_lt_iff] at h1
  obtain ⟨t, hcov, hdiam, hsum⟩ := h1
  exact ⟨t, hcov, hdiam, hsum⟩

lemma core (h1 : H1) {m : ℕ} {d : ℝ} (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (hD : ∀ (k : ℕ) (Y : Set (Fin m → ℝ)) (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)))
      (J : Finset ℕ) (x : ℕ → EuclideanSpace ℝ (Fin (m + 1))) (ρ : ℕ → ℝ),
      Y ⊆ Set.Icc 0 1 →
      ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) < volume Y →
      (∀ j ∈ J, (1 / 2 : ℝ) ^ (k + 1) < ρ j ∧ ρ j ≤ (1 / 2 : ℝ) ^ k) →
      (∀ y ∈ Y, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) <
        volume {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ ∃ j ∈ J,
          p y + s • (‖(WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ •
            (WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1))))
          ∈ Metric.closedBall (x j) (ρ j)}) →
      c ≤ (J.card : ℝ) * ((1 / 2 : ℝ) ^ k) ^ d)
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : Kakeya.IsKakeya S) :
    μH[d] S ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)), ∀ y, u y =
      ‖(WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ •
        (WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ y : Fin m → ℝ,
      (WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by
    intro y h
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 1)) => z (Fin.last m)) h
    simp at h2
  have hunorm : ∀ y, ‖u y‖ = 1 := by
    intro y
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw y))]
  have hune : ∀ y, u y ≠ 0 := by
    intro y h
    have h2 := hunorm y
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have hseg : ∀ y, ∃ a, affineSegment ℝ a (a + u y) ⊆ S := fun y => hS (u y) (hunorm y)
  choose p hp using hseg
  have hpS : ∀ y (s : ℝ), 0 ≤ s → s ≤ 1 → p y + s • u y ∈ S := by
    intro y s hs0 hs1
    have h2 : p y + s • u y = AffineMap.lineMap (p y) (p y + u y) s := by
      simp [AffineMap.lineMap_apply, add_comm]
    rw [h2]
    exact hp y ⟨s, ⟨hs0, hs1⟩, rfl⟩
  obtain ⟨U, hUcov, hUdiam, hUsum⟩ := exists_cover_lt h0 (r := 1)
    (b := ENNReal.ofReal (c * (1 / 2 : ℝ) ^ d)) one_pos (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ∀ j, ρ j = (ediam (U j)).toReal := ⟨_, fun _ => rfl⟩
  have hUfin : ∀ j, ediam (U j) ≠ ∞ := fun j => ((hUdiam j).trans_lt ENNReal.one_lt_top).ne
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by rw [hρdef]; exact ENNReal.toReal_nonneg
  have hρ1 : ∀ j, ρ j ≤ 1 := fun j => by
    rw [hρdef]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hUdiam j)
  obtain ⟨x, hx⟩ : ∃ x : ℕ → EuclideanSpace ℝ (Fin (m + 1)), ∀ j, (U j).Nonempty → x j ∈ U j := by
    classical
    exact ⟨fun j => if h : (U j).Nonempty then h.some else 0, fun j h => by
      simp only [dif_pos h]
      exact h.some_mem⟩
  have hball : ∀ j, ∀ q ∈ U j, q ∈ closedBall (x j) (ρ j) := by
    intro j q hq
    rw [mem_closedBall, dist_edist, hρdef]
    exact ENNReal.toReal_mono (hUfin j) (edist_le_ediam_of_mem hq (hx j ⟨q, hq⟩))
  let Jc : ℕ → Set ℕ := fun k => {j | (1 / 2 : ℝ) ^ (k + 1) < ρ j ∧ ρ j ≤ (1 / 2 : ℝ) ^ k}
  have hclass : ∀ j, 0 < ρ j → ∃ k, j ∈ Jc k := by
    intro j hj
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hj (hρ1 j)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, hk1, hk2⟩
  let A : ℕ → (Fin m → ℝ) → Set ℝ := fun k y =>
    {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ ∃ j ∈ Jc k, p y + s • u y ∈ closedBall (x j) (ρ j)}
  have hline : ∀ y, ∃ k : ℕ, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) < volume (A k y) := by
    intro y
    apply h1
    have hZ : volume (⋃ j : ℕ, {s : ℝ | ρ j = 0 ∧ p y + s • u y ∈ U j}) = 0 := by
      refine measure_iUnion_null fun j => ?_
      apply Set.Subsingleton.measure_zero
      rintro s ⟨hρj, hs⟩ s' ⟨-, hs'⟩
      have hed : ediam (U j) = 0 := by
        have h2 := hρdef j
        rw [hρj] at h2
        rcases (ENNReal.toReal_eq_zero_iff _).mp h2.symm with h | h
        · exact h
        · exact absurd h (hUfin j)
      have heq : p y + s • u y = p y + s' • u y := by
        have h2 := edist_le_ediam_of_mem hs hs'
        rw [hed] at h2
        exact edist_le_zero.mp h2
      have h3 : (s - s') • u y = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel heq)
      rcases smul_eq_zero.mp h3 with h | h
      · linarith
      · exact absurd h (hune y)
    have hcovI : Icc (0 : ℝ) 1 ⊆
        (⋃ j : ℕ, {s : ℝ | ρ j = 0 ∧ p y + s • u y ∈ U j}) ∪ ⋃ k, A k y := by
      rintro s ⟨hs0, hs1⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hUcov (hpS y s hs0 hs1))
      rcases (hρ0 j).eq_or_lt with h | h
      · left
        exact mem_iUnion.mpr ⟨j, h.symm, hj⟩
      · right
        obtain ⟨k, hk⟩ := hclass j h
        exact mem_iUnion.mpr ⟨k, hs0, hs1, j, hk, hball j _ hj⟩
    calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ volume ((⋃ j : ℕ, {s : ℝ | ρ j = 0 ∧ p y + s • u y ∈ U j}) ∪ ⋃ k, A k y) :=
          measure_mono hcovI
      _ ≤ volume (⋃ j : ℕ, {s : ℝ | ρ j = 0 ∧ p y + s • u y ∈ U j}) + volume (⋃ k, A k y) :=
          measure_union_le _ _
      _ ≤ 0 + ∑' k, volume (A k y) := by
          rw [hZ]
          exact add_le_add le_rfl (measure_iUnion_le _)
      _ = ∑' k, volume (A k y) := zero_add _
  let Yk : ℕ → Set (Fin m → ℝ) := fun k =>
    {y | y ∈ Icc (0 : Fin m → ℝ) 1 ∧
      ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) < volume (A k y)}
  have hslope : ∃ k : ℕ, ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) < volume (Yk k) := by
    apply h1
    have hcovY : Icc (0 : Fin m → ℝ) 1 ⊆ ⋃ k, Yk k := by
      intro y hy
      obtain ⟨k, hk⟩ := hline y
      exact mem_iUnion.mpr ⟨k, hy, hk⟩
    calc (1 : ℝ≥0∞) = volume (Icc (0 : Fin m → ℝ) 1) := by simp [Real.volume_Icc_pi]
      _ ≤ volume (⋃ k, Yk k) := measure_mono hcovY
      _ ≤ ∑' k, volume (Yk k) := measure_iUnion_le _
  obtain ⟨k, hk⟩ := hslope
  have hb : (0 : ℝ) < ((1 / 2 : ℝ) ^ (k + 1)) ^ d := by positivity
  have hcard : ∀ t : Finset ℕ, (∀ j ∈ t, j ∈ Jc k) →
      (t.card : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ d < c * (1 / 2 : ℝ) ^ d := by
    intro t ht
    have hterm : ∀ j ∈ t, ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ d)
        ≤ ⨆ _ : (U j).Nonempty, ediam (U j) ^ d := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := ht j hj
      have hpos : 0 < ρ j := lt_trans (by positivity) hj1
      have hne : (U j).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have h2 := hρdef j
        rw [hempty, ediam_empty, ENNReal.toReal_zero] at h2
        linarith
      refine le_trans ?_ (le_iSup (fun _ : (U j).Nonempty => ediam (U j) ^ d) hne)
      calc ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ d) ≤ ENNReal.ofReal (ρ j ^ d) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hj1.le hd.le)
        _ = ediam (U j) ^ d := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (hρ0 j) hd.le, hρdef,
              ENNReal.ofReal_toReal (hUfin j)]
    have h2 : (t.card : ℝ≥0∞) * ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ d)
        < ENNReal.ofReal (c * (1 / 2 : ℝ) ^ d) := by
      calc (t.card : ℝ≥0∞) * ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ d)
          = t.card • ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 1)) ^ d) := by rw [nsmul_eq_mul]
        _ ≤ ∑ j ∈ t, ⨆ _ : (U j).Nonempty, ediam (U j) ^ d :=
            Finset.card_nsmul_le_sum _ _ _ hterm
        _ ≤ ∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ d := ENNReal.sum_le_tsum _
        _ < ENNReal.ofReal (c * (1 / 2 : ℝ) ^ d) := hUsum
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2
  have hfin : (Jc k).Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq
      (⌈c * (1 / 2 : ℝ) ^ d / ((1 / 2 : ℝ) ^ (k + 1)) ^ d⌉₊)
    have h3 := hcard t (fun j hj => ht (Finset.mem_coe.mpr hj))
    rw [htc] at h3
    have h4 := Nat.le_ceil (c * (1 / 2 : ℝ) ^ d / ((1 / 2 : ℝ) ^ (k + 1)) ^ d)
    rw [div_le_iff₀ hb] at h4
    linarith
  have hDk := hD k (Yk k) p hfin.toFinset x ρ (fun y hy => hy.1) hk
    (fun j hj => hfin.mem_toFinset.mp hj)
    (fun y hy => by
      have h2 : {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ ∃ j ∈ hfin.toFinset,
          p y + s • (‖(WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ •
            (WithLp.toLp 2 (Fin.snoc y (1 : ℝ)) : EuclideanSpace ℝ (Fin (m + 1))))
          ∈ Metric.closedBall (x j) (ρ j)} = A k y := by
        ext s
        simp only [A, mem_ofPred_eq, Set.Finite.mem_toFinset, hu]
      rw [h2]
      exact hy.2)
  have h5 := hcard hfin.toFinset (fun j hj => hfin.mem_toFinset.mp hj)
  have h6 : ((1 / 2 : ℝ) ^ (k + 1)) ^ d = ((1 / 2 : ℝ) ^ k) ^ d * (1 / 2 : ℝ) ^ d := by
    rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
  rw [h6] at h5
  have h7 : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
  have h8 := mul_le_mul_of_nonneg_right hDk h7.le
  rw [mul_assoc] at h8
  linarith

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R2.H2 := by
  intro h1 h2 N
  obtain ⟨m, hNm, hm⟩ := h2 N
  refine ⟨m + 1, by omega, fun S hS => ?_⟩
  apply ENNReal.le_of_forall_nnreal_lt
  intro d hd
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hdpos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
    have hdn : (d : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    push_cast at hdn
    obtain ⟨c, hc, hD⟩ := hm ((m : ℝ) + 1 - d) (by linarith)
    refine le_dimH_of_hausdorffMeasure_ne_zero
      (core h1 hdpos hc (fun k Y p J x ρ hY hvol hJ hsh => ?_) hS)
    have h3 := hD k Y p J x ρ hY hvol hJ hsh
    rwa [show (m : ℝ) + 1 - ((m : ℝ) + 1 - d) = d by ring] at h3

end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R1
