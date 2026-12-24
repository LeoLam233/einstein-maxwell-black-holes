import TOD6_HORIZON_GENERATOR_UNIFORM_POSITIVE_CLOCK_INVERSE_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The actual auxiliary arclength density on a small compact
affine cell has a globally invertible integral clock extension.
Inside that cell the derivative is the unmodified original
density, and inverse speed changes are positive. -/
theorem horizon_actual_affine_aux_density_clip_clock
    (D : ℝ → ℝ) (a b m : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn D (Icc a b)) (hD : ∀ s ∈ Icc a b, m ≤ D s) :
    ∃ F E : ℝ → ℝ, Continuous E ∧ (∀ s, HasDerivAt F (E s) s) ∧
      (∀ s, m ≤ E s) ∧ EqOn E D (Icc a b) := by
  let q := fun s => max a (min b s)
  let E := D ∘ q
  have hQ : Continuous q := continuous_const.max (continuous_const.min continuous_id)
  have hMap : ∀ s, q s ∈ Icc a b :=
    fun s => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hE : Continuous E :=
    continuousOn_univ.mp (hc.comp hQ.continuousOn (fun s _ => hMap s))
  let F := fun s => ∫ t in (0:ℝ)..s, E t
  refine ⟨F,E,hE,?_,fun s => hD (q s) (hMap s),?_⟩
  · intro s
    exact intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable 0 s)
      (hE.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) hE.continuousAt
  · intro s hs
    simp only [E,q,Function.comp_apply,min_eq_right hs.2,max_eq_right hs.1]

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_aux_density_clip_clock
