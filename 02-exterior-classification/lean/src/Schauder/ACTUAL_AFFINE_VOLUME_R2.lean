import TOD4_SCHAUDER_ACTUAL_CHOLESKY_COORDINATES
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Volume change for the real affine normalization of the
principal scalar matrix. Two sides of all actual weak tests
receive one and the same finite positive determinant factor. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

def actualGraphSchauderAffine (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) :
    SpaceModel≃ₜ SpaceModel := E.toHomeomorph.trans (Homeomorph.addLeft z)

def actualGraphSchauderAffineWeight (E : SpaceModel≃L[ℝ]SpaceModel) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det E.toLinearEquiv.toLinearMap)⁻¹|

theorem actualGraph_affine_weight_ne_zero (E : SpaceModel≃L[ℝ]SpaceModel) :
    actualGraphSchauderAffineWeight E≠0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero E.toLinearEquiv.isUnit_det'.ne_zero))

theorem actualGraph_affine_exact_native_volume
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) :
    (volume : Measure SpaceModel).map (actualGraphSchauderAffine z E)=actualGraphSchauderAffineWeight E • volume := by
  let μ := (volume : Measure SpaceModel)
  have d := E.toLinearEquiv.isUnit_det'.ne_zero
  have e : μ.map E=actualGraphSchauderAffineWeight E • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ d
  have m : μ.map (fun x=>z+x)=μ := (measurePreserving_add_left μ z).map_eq
  calc
    _ = (μ.map E).map (fun x=>z+x) := (Measure.map_map (measurable_const.add measurable_id) E.continuous.measurable).symm
    _ = _ := by
      rw [e]
      have h : AEMeasurable (fun x : SpaceModel=>z+x) μ := (continuous_const.add continuous_id).aemeasurable
      rw [Measure.map_smul _ h,m]

theorem actualGraph_affine_quasiMeasurePreserving
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) :
    Measure.QuasiMeasurePreserving (actualGraphSchauderAffine z E) (volume : Measure SpaceModel) volume := by
  refine ⟨(actualGraphSchauderAffine z E).continuous.measurable,?_⟩
  rw [actualGraph_affine_exact_native_volume]
  intro s h
  simp only [Measure.smul_apply,h,mul_zero,smul_eq_mul]

theorem actualGraph_affine_integral_exact
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel) (f : SpaceModel→ℝ) :
    (∫ x,f (actualGraphSchauderAffine z E x))=
      (actualGraphSchauderAffineWeight E).toReal*(∫ x,f x) := by
  have em : MeasurableEmbedding (actualGraphSchauderAffine z E) :=
    (actualGraphSchauderAffine z E).measurableEmbedding
  calc
    _ = ∫ x,f x ∂((volume : Measure SpaceModel).map (actualGraphSchauderAffine z E)) :=
      (em.integral_map f).symm
    _ = _ := by rw [actualGraph_affine_exact_native_volume,integral_smul_measure,smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_weight_ne_zero
#print axioms EMClassification.Tod4.actualGraph_affine_exact_native_volume
#print axioms EMClassification.Tod4.actualGraph_affine_quasiMeasurePreserving
#print axioms EMClassification.Tod4.actualGraph_affine_integral_exact
