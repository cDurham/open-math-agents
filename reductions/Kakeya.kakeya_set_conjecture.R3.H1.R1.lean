import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3
import Mathlib
-- H1 and H2 restate spherical_restriction and restriction_implies_kakeyaMaximal of OpenAI/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0) with their definitions unfolded.
open MeasureTheory
open scoped ENNReal

namespace OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * (if a = ∞ then 1 else a.toReal / (a.toReal - 1)) < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, MemLp g a ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) (ENNReal.ofReal b) ∧
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal C * eLpNorm g a ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)

def H2 : Prop := (∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * (if a = ∞ then 1 else a.toReal / (a.toReal - 1)) < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, MemLp g a ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) (ENNReal.ofReal b) ∧
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal C * eLpNorm g a ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) →
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f n →
    MemLp (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n), (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) / volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ∧
    eLpNorm (fun ω : EuclideanSpace ℝ (Fin n) => ⨆ x : EuclideanSpace ℝ (Fin n), (∫⁻ y in ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ, ‖f y‖ₑ) / volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)) n
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R3.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1
