import TOD6_HORIZON_SMOOTH_POINCARE_PHYSICAL_CUBE
import integration_tod3.SpinActualCubeMeasure

open Set MeasureTheory
open scoped ENNReal
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

theorem horizon_physical_cube_volume_and_mean_bound
    (a c e h : ℝ) (hh : 0 < h) :
    let Q := actualSpaceCubeEquiv ⁻¹' cubeCell a c e h
    let μ := (volume : Measure SpaceModel).restrict Q
    μ univ = (ENNReal.ofReal h)^3 ∧
    ∀ (u : SpaceModel → ℝ) {B : ℝ}, 0 ≤ B → (∀ᵐ x ∂μ, |u x| ≤ B) →
      |h⁻¹^3*(∫ x, u x ∂μ)| ≤ B := by
  let B₀ := cubeCell a c e h
  let Q := actualSpaceCubeEquiv ⁻¹' B₀
  let μ := (volume : Measure SpaceModel).restrict Q
  have hQ : MeasurableSet B₀ := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  have hV := actual_spaceCubeEquiv_preserves_cube_restrict B₀ hQ
  have hμ : μ univ = (ENNReal.ofReal h)^3 := by
    calc
      μ univ = (cubeLebesgue.restrict B₀) univ := by
        rw [← hV.map_eq,Measure.map_apply actualSpaceCubeEquiv.measurable MeasurableSet.univ,
          preimage_univ]
      _ = _ := by rw [Measure.restrict_apply_univ,actual_cubeCell_volume]
  refine ⟨hμ,?_⟩
  intro u B _hB hU
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; finiteness⟩
  have hNorm : ‖∫ x, u x ∂μ‖ ≤ ∫ x, B ∂μ := by
    apply norm_integral_le_of_norm_le (integrable_const _)
    simpa only [Real.norm_eq_abs] using hU
  have hBR : (∫ x, B ∂μ) = h^3 * B := by
    rw [integral_const,Measure.real, hμ, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le,smul_eq_mul]
  rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) _)]
  calc
    _ ≤ h⁻¹^3*(h^3*B) := mul_le_mul_of_nonneg_left
      (by rw [← hBR,← Real.norm_eq_abs]; exact hNorm) (pow_nonneg (inv_nonneg.mpr hh.le) _)
    _ = B := by field_simp

end
end EMClassification
#print axioms EMClassification.horizon_physical_cube_volume_and_mean_bound