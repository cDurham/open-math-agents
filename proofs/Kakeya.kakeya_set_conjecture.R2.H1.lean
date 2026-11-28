import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2
import Mathlib

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace CylinderBound

lemma dist_le_drop_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dist x y ≤ dist (WithLp.toLp 2 (fun i : Fin n => x i.castSucc) : EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (fun i : Fin n => y i.castSucc)) + |x (Fin.last n) - y (Fin.last n)| := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp only [Real.dist_eq, sq_abs]
  have hA0 : 0 ≤ ∑ i : Fin n, (x i.castSucc - y i.castSucc) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hA0, Real.sqrt_nonneg (∑ i : Fin n, (x i.castSucc - y i.castSucc) ^ 2),
    abs_nonneg (x (Fin.last n) - y (Fin.last n)), sq_abs (x (Fin.last n) - y (Fin.last n)),
    mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, (x i.castSucc - y i.castSucc) ^ 2))
      (abs_nonneg (x (Fin.last n) - y (Fin.last n)))]

lemma exists_cover {n : ℕ} {d : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : μH[d] K = 0) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ t : ℕ → Set (EuclideanSpace ℝ (Fin n)), K ⊆ ⋃ k, t k ∧ (∀ k, ediam (t k) ≤ r) ∧
      ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d < 1 := by
  have h := (Measure.hausdorffMeasure_apply d K).symm.le
  rw [h0] at h
  have h1 := lt_of_le_of_lt ((le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
    ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ ⋃ k, t k) (_ : ∀ k, ediam (t k) ≤ r),
      ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d) r hr).trans h) zero_lt_one
  simp only [iInf_lt_iff] at h1
  obtain ⟨t, hcov, hdiam, hsum⟩ := h1
  exact ⟨t, hcov, hdiam, hsum⟩

lemma slab_bound {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) {d : ℝ} (hd : 0 < d)
    (h0 : μH[d] K = 0) (N : ℕ) :
    μH[d + 1] {x : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K ∧ |x (Fin.last n)| < N}
      ≤ ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * 2 := by
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr => ?_
  have hmin_ne_top : min r 1 ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  obtain ⟨r', hr'def⟩ : ∃ r' : ℝ, r' = (min r 1).toReal / 2 := ⟨_, rfl⟩
  have hr'pos : 0 < r' := by
    rw [hr'def]; exact half_pos (ENNReal.toReal_pos (lt_min hr one_pos).ne' hmin_ne_top)
  have hr'le : r' ≤ 1 := by
    have h1 : (min r 1).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right r 1)
    rw [hr'def]; linarith
  have h2r' : ENNReal.ofReal (2 * r') ≤ r := by
    rw [hr'def, mul_div_cancel₀ _ (two_ne_zero), ENNReal.ofReal_toReal hmin_ne_top]
    exact min_le_left _ _
  obtain ⟨U, hUcov, hUdiam, hUsum⟩ := exists_cover h0 (ENNReal.ofReal_pos.mpr hr'pos)
  obtain ⟨e, he_pos, he_sum⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero) ℕ
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, ∀ i, δ i = (ediam (U i)).toReal := ⟨_, fun _ => rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → ℝ, ∀ i, η i = min r' ((e i : ℝ) ^ d⁻¹) := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ∀ i, ρ i = max (δ i) (η i) := ⟨_, fun _ => rfl⟩
  have hUfin : ∀ i, ediam (U i) ≠ ∞ := fun i => ((hUdiam i).trans_lt ENNReal.ofReal_lt_top).ne
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => by rw [hδdef]; exact ENNReal.toReal_nonneg
  have hδr : ∀ i, δ i ≤ r' := fun i => by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUdiam i)
    rwa [ENNReal.toReal_ofReal hr'pos.le, ← hδdef] at h1
  have hηpos : ∀ i, 0 < η i := fun i => by
    rw [hηdef]
    exact lt_min hr'pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (he_pos i)) _)
  have hδρ : ∀ i, δ i ≤ ρ i := fun i => by rw [hρdef]; exact le_max_left _ _
  have hρpos : ∀ i, 0 < ρ i := fun i => by
    rw [hρdef]; exact lt_of_lt_of_le (hηpos i) (le_max_right _ _)
  have hρr : ∀ i, ρ i ≤ r' := fun i => by
    rw [hρdef]; exact max_le (hδr i) (by rw [hηdef]; exact min_le_left _ _)
  have hρpow : ∀ i, ρ i ^ d ≤ δ i ^ d + e i := fun i => by
    have h1 : 0 ≤ δ i ^ d := Real.rpow_nonneg (hδ0 i) d
    have h2 : η i ^ d ≤ e i := by
      calc η i ^ d ≤ ((e i : ℝ) ^ d⁻¹) ^ d :=
            Real.rpow_le_rpow (hηpos i).le (by rw [hηdef]; exact min_le_right _ _) hd.le
        _ = e i := Real.rpow_inv_rpow (e i).coe_nonneg hd.ne'
    rw [hρdef]
    rcases le_total (δ i) (η i) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [(e i).coe_nonneg]
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℕ, ∀ i, M i = ⌈2 * (N : ℝ) / ρ i⌉₊ := ⟨_, fun _ => rfl⟩
  let Q : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i j =>
    {x | WithLp.toLp 2 (fun k : Fin n => x k.castSucc) ∈ U i ∧
      -(N : ℝ) + j * ρ i ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ -(N : ℝ) + (j + 1) * ρ i}
  let T : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun m =>
    if m.unpair.2 < M m.unpair.1 then Q m.unpair.1 m.unpair.2 else ∅
  let F : ℕ → ℕ → ℝ≥0∞ := fun i j =>
    if j < M i then ENNReal.ofReal (2 * ρ i) ^ (d + 1) else 0
  have hcov : {x : EuclideanSpace ℝ (Fin (n + 1)) |
      WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K ∧ |x (Fin.last n)| < N} ⊆ ⋃ m, T m := by
    rintro x ⟨hxK, hxN⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcov hxK)
    have hx := abs_lt.mp hxN
    have hnn : 0 ≤ (x (Fin.last n) + N) / ρ i := div_nonneg (by linarith) (hρpos i).le
    have hjM : ⌊(x (Fin.last n) + N) / ρ i⌋₊ < M i := by
      rw [Nat.floor_lt hnn, hMdef]
      calc (x (Fin.last n) + N) / ρ i < 2 * N / ρ i := by
            apply div_lt_div_of_pos_right _ (hρpos i); linarith
        _ ≤ ⌈2 * (N : ℝ) / ρ i⌉₊ := Nat.le_ceil _
    refine mem_iUnion.mpr ⟨Nat.pair i ⌊(x (Fin.last n) + N) / ρ i⌋₊, ?_⟩
    simp only [T, Nat.unpair_pair, if_pos hjM, Q, mem_ofPred_eq]
    have h1 := Nat.floor_le hnn
    have h2 := Nat.lt_floor_add_one ((x (Fin.last n) + N) / ρ i)
    rw [le_div_iff₀ (hρpos i)] at h1
    rw [div_lt_iff₀ (hρpos i)] at h2
    exact ⟨hi, by linarith, by linarith⟩
  have hQdiam : ∀ i j, ediam (Q i j) ≤ ENNReal.ofReal (2 * ρ i) := by
    intro i j
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    obtain ⟨hxU, hx1, hx2⟩ := hx
    obtain ⟨hyU, hy1, hy2⟩ := hy
    have hd1 : dist (WithLp.toLp 2 (fun k : Fin n => x k.castSucc) : EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (fun k : Fin n => y k.castSucc)) ≤ δ i := by
      rw [dist_edist, hδdef]
      exact ENNReal.toReal_mono (hUfin i) (edist_le_ediam_of_mem hxU hyU)
    have hd2 : |x (Fin.last n) - y (Fin.last n)| ≤ ρ i := by
      rw [abs_le]; constructor <;> linarith
    calc dist x y ≤ _ + _ := dist_le_drop_add x y
      _ ≤ δ i + ρ i := add_le_add hd1 hd2
      _ ≤ 2 * ρ i := by linarith [hδρ i]
  have hTdiam : ∀ m, ediam (T m) ≤ r := by
    intro m
    by_cases h : m.unpair.2 < M m.unpair.1
    · simp only [T, if_pos h]
      exact (hQdiam _ _).trans
        ((ENNReal.ofReal_le_ofReal (by linarith [hρr m.unpair.1])).trans h2r')
    · simp only [T, if_neg h, ediam_empty, zero_le]
  refine le_trans (iInf₂_le T hcov) (le_trans (iInf_le _ hTdiam) ?_)
  have hterm : ∀ m, (⨆ _ : (T m).Nonempty, ediam (T m) ^ (d + 1)) ≤ F m.unpair.1 m.unpair.2 := by
    intro m
    refine iSup_le fun hne => ?_
    by_cases h : m.unpair.2 < M m.unpair.1
    · have hT : T m = Q m.unpair.1 m.unpair.2 := by simp only [T, if_pos h]
      simp only [F, if_pos h]
      rw [hT]
      exact ENNReal.rpow_le_rpow (hQdiam _ _) (by linarith)
    · exfalso
      simp only [T, if_neg h] at hne
      exact Set.not_nonempty_empty hne
  have hinner : ∀ i, ∑' j, F i j
      ≤ ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * (ediam (U i) ^ d + e i) := by
    intro i
    have hsum : ∑' j, F i j = (M i : ℝ≥0∞) * ENNReal.ofReal (2 * ρ i) ^ (d + 1) := by
      rw [tsum_eq_sum (s := Finset.range (M i))
        (fun j hj => by simp only [F, if_neg (Finset.mem_range.not.mp hj)])]
      rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))]
      simp
    rw [hsum]
    have hreal : (M i : ℝ) * (2 * ρ i) ^ (d + 1)
        ≤ (2 * N + 1) * 2 ^ (d + 1) * (δ i ^ d + e i) := by
      have hM1 : (M i : ℝ) < 2 * N / ρ i + 1 := by
        rw [hMdef]; exact Nat.ceil_lt_add_one (div_nonneg (by positivity) (hρpos i).le)
      have hM2 : (M i : ℝ) * ρ i ≤ 2 * N + 1 := by
        have h3 := mul_lt_mul_of_pos_right hM1 (hρpos i)
        rw [add_mul, div_mul_cancel₀ _ (hρpos i).ne', one_mul] at h3
        linarith [hρr i]
      have hpow : (2 * ρ i) ^ (d + 1) = 2 ^ (d + 1) * (ρ i ^ d * ρ i) := by
        rw [Real.mul_rpow (by norm_num) (hρpos i).le, Real.rpow_add_one (hρpos i).ne']
      rw [hpow]
      have h2pos : (0 : ℝ) < 2 ^ (d + 1) := by positivity
      have hρd : 0 ≤ ρ i ^ d := Real.rpow_nonneg (hρpos i).le d
      calc (M i : ℝ) * (2 ^ (d + 1) * (ρ i ^ d * ρ i))
          = (M i * ρ i) * (2 ^ (d + 1) * ρ i ^ d) := by ring
        _ ≤ (2 * N + 1) * (2 ^ (d + 1) * ρ i ^ d) :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = (2 * N + 1) * 2 ^ (d + 1) * ρ i ^ d := by ring
        _ ≤ (2 * N + 1) * 2 ^ (d + 1) * (δ i ^ d + e i) :=
            mul_le_mul_of_nonneg_left (hρpow i) (by positivity)
    calc (M i : ℝ≥0∞) * ENNReal.ofReal (2 * ρ i) ^ (d + 1)
        = ENNReal.ofReal ((M i : ℝ) * (2 * ρ i) ^ (d + 1)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (by linarith [hρpos i]) (by linarith)]
      _ ≤ ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1) * (δ i ^ d + e i)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * (ediam (U i) ^ d + e i) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (Real.rpow_nonneg (hδ0 i) d) (e i).coe_nonneg,
            ← ENNReal.ofReal_rpow_of_nonneg (hδ0 i) hd.le, hδdef, ENNReal.ofReal_toReal (hUfin i),
            ENNReal.ofReal_coe_nnreal]
  have hU1 : ∑' i, ediam (U i) ^ d ≤ 1 := by
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hUsum.le
    rcases (U i).eq_empty_or_nonempty with h | h
    · simp [h, ENNReal.zero_rpow_of_pos hd]
    · exact le_iSup (fun _ : (U i).Nonempty => ediam (U i) ^ d) h
  calc ∑' m, ⨆ _ : (T m).Nonempty, ediam (T m) ^ (d + 1)
      ≤ ∑' m, F m.unpair.1 m.unpair.2 := ENNReal.tsum_le_tsum hterm
    _ = ∑' p : ℕ × ℕ, F p.1 p.2 := Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)
    _ = ∑' i, ∑' j, F i j := ENNReal.tsum_prod
    _ ≤ ∑' i, ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * (ediam (U i) ^ d + e i) :=
        ENNReal.tsum_le_tsum hinner
    _ = ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * (∑' i, ediam (U i) ^ d + ∑' i, (e i : ℝ≥0∞)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * (1 + 1) := by
        gcongr
    _ = ENNReal.ofReal ((2 * N + 1) * 2 ^ (d + 1)) * 2 := by rw [one_add_one_eq_two]

theorem cylinder_dimH_le (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    dimH {x : EuclideanSpace ℝ (Fin (n + 1)) | WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K}
      ≤ dimH K + 1 := by
  have hU : {x : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K}
      = ⋃ N : ℕ, {x : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K ∧ |x (Fin.last n)| < N} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_gt |x (Fin.last n)|
      exact ⟨N, hx, hN⟩
    · rintro ⟨N, hx, _⟩
      exact hx
  rw [hU, dimH_iUnion]
  refine iSup_le fun N => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hKfin : dimH K ≠ ∞ := by
    intro h
    rw [h] at hfin
    simp at hfin
  have hcoe : (((dimH K).toNNReal + ε : ℝ≥0) : ℝ≥0∞) = dimH K + ε := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hKfin]
  have hlt : dimH K < (((dimH K).toNNReal + ε : ℝ≥0) : ℝ≥0∞) := by
    rw [hcoe]
    exact ENNReal.lt_add_right hKfin (by exact_mod_cast hε.ne')
  have h0 := hausdorffMeasure_of_dimH_lt hlt
  have hdpos : (0 : ℝ) < (((dimH K).toNNReal + ε : ℝ≥0) : ℝ) := by
    have h1 : 0 < (dimH K).toNNReal + ε := lt_of_lt_of_le hε le_add_self
    exact_mod_cast h1
  have hb := slab_bound K hdpos h0 N
  have hne : μH[(((dimH K).toNNReal + ε + 1 : ℝ≥0) : ℝ)] {x : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K ∧ |x (Fin.last n)| < N} ≠ ∞ := by
    have h1 : (((dimH K).toNNReal + ε + 1 : ℝ≥0) : ℝ) = (((dimH K).toNNReal + ε : ℝ≥0) : ℝ) + 1 := by
      push_cast; ring
    rw [h1]
    exact (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))).ne
  calc dimH {x : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (fun i : Fin n => x i.castSucc) ∈ K ∧ |x (Fin.last n)| < N}
      ≤ (((dimH K).toNNReal + ε + 1 : ℝ≥0) : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hne
    _ = dimH K + 1 + ε := by
        rw [ENNReal.coe_add, hcoe, ENNReal.coe_one]
        ring

end CylinderBound

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R2.H1 := by
  intro n K
  exact CylinderBound.cylinder_dimH_le n K
