import TOD6_HORIZON_GENERATOR_UNIFORM_POSITIVE_CLOCK_INVERSE_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Function MeasureTheory
open scoped Topology
namespace EMClassification

/-- Positive normalization of a complete compact generator preserves
    both time ends and the entire rooted orbit image. -/
theorem horizon_original_complete_normalized_generator_clock
    (p : ℝ → ℝ) (hp : Continuous p) (P : ℝ) (hP : 0 < P)
    (hpos : ∀ t, 0 < p t) (hupper : ∀ t, p t ≤ P) :
    let F := fun t => ∫ s in (0:ℝ)..t, (p s)⁻¹
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ψ 0 = 0 ∧ Function.Surjective ψ ∧
      (∀ t, F (ψ t) = t) ∧ ∀ t, HasDerivAt ψ (p (ψ t)) t := by
  let F := fun t => ∫ s in (0:ℝ)..t, (p s)⁻¹
  let D := fun t => (p t)⁻¹
  have hDc : Continuous D := hp.inv₀ fun t => (hpos t).ne'
  have hD (t : ℝ) : HasDerivAt F (D t) t :=
    intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable 0 t)
      (hDc.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp)) hDc.continuousAt
  have hL (t : ℝ) : P⁻¹ ≤ D t := (inv_le_inv₀ hP (hpos t)).mpr (hupper t)
  obtain ⟨ψ,hψ,hr,hl,hj⟩ := horizon_uniform_positive_clock_inverse F D _ (inv_pos.mpr hP) hD hL
  have hf₀ : F 0 = 0 := by simp [F]
  have hz : ψ 0 = 0 := by have h := hl 0; rwa [hf₀] at h
  exact ⟨ψ,hψ,hz,fun s => ⟨F s,hl s⟩,hr,fun t => by simpa [D] using hj t⟩

end EMClassification
#print axioms EMClassification.horizon_original_complete_normalized_generator_clock