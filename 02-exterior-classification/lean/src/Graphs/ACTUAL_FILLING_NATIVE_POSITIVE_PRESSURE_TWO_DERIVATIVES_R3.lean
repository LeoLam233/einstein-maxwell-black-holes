import TOD4_GRAPH_ACTUAL_PRESSURE_ROOT_SMOOTH_EXTENSION_R4
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! On the actual positive pressure range the inverse square
root and its true derivative are both ordinary differentiable.
Only a small open neighborhood of the positive value is required. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff
noncomputable section

def actualFillingPressureRoot (t : ℝ) : ℝ := (Real.sqrt t)⁻¹
def actualFillingPressureRootD (t : ℝ) : ℝ := -(1/2:ℝ)*(actualFillingPressureRoot t)^3

theorem actualFilling_positive_pressure_has_exact_root_derivative (t : ℝ) (ht : 0<t) :
    HasDerivAt actualFillingPressureRoot (actualFillingPressureRootD t) t := by
  have h := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  change HasDerivAt actualFillingPressureRoot _ t at h
  refine h.congr_deriv ?_
  unfold actualFillingPressureRootD actualFillingPressureRoot
  field_simp [(Real.sqrt_pos.mpr ht).ne']

theorem actualFilling_positive_pressure_has_same_two_root_derivatives (t : ℝ) (ht : 0<t) :
    (∀ᶠ a in 𝓝 t,HasDerivAt actualFillingPressureRoot (actualFillingPressureRootD a) a) ∧
      ∃ d,HasDerivAt actualFillingPressureRootD d t := by
  have H := actualFilling_positive_pressure_has_exact_root_derivative t ht
  have hI : ∀ᶠ x : ℝ in 𝓝 t,x∈Ioi (0:ℝ) := Ioi_mem_nhds ht
  exact ⟨hI.mono (fun x X=>actualFilling_positive_pressure_has_exact_root_derivative x X),
    ⟨_,(H.pow 3).const_mul (-(1/2:ℝ))⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_positive_pressure_has_same_two_root_derivatives