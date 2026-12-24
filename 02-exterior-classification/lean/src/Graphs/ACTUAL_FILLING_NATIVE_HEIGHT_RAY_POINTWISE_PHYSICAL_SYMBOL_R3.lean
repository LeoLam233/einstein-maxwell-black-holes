import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_HEIGHT_RAY_COEFFICIENTS_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SYMBOL_WEIGHT_SAME_PHYSICAL_SCALAR_R4

/-! The unnormalized genuine flux derivative along the original
height ray is exactly the actual density times the same induced
inverse used by the fixed-volume linear problem. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

set_option maxHeartbeats 1800000 in
theorem actualFilling_true_height_ray_point_symbol_is_same_native_divergence_coefficient
    (A H : ActualSpatialMetricAtlas B) (w : B→ℝ) (b : B) (y : SpaceModel)
    (G : Cov2) (p v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (Y : y∈(A.chart b).target)
    (zN : (G (r y)).det<0) (zS : ((G (r y))⁻¹).transpose=(G (r y))⁻¹)
    (p₀ : 0<stationaryGraphPressure G p (r y)) (i : Ix3)
    (sameH : H.metric b y=
      actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G (r y)) (WithLp.toLp 2 (p (r y)))))
    (sameV : 0<(H.metric b y).det)
    (sameW : w ((A.chart b).symm y)=
      Real.sqrt (H.metric b y).det/Real.sqrt (A.metric b y).det*(stationaryGraphPressure G p (r y))⁻¹) :
    HasDerivAt
      (fun t=>stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) (r y) i)
      (∑ j : Ix3,actualFillingNativeWrittenPrincipal A H w b y i j*v (r y) j) 0 := by
  let z := r y
  let P : SpaceModel := WithLp.toLp 2 (p z)
  let V : SpaceModel := WithLp.toLp 2 (v z)
  let h := A.metric b y
  have h₀ : 0<h.det := A.metricPositive b y Y
  have d := actualFilling_true_normalized_current_directional_derivative G z P V i h h₀ zN zS p₀
    (sameH ▸ sameV)
  let ρ := Real.sqrt h.det
  have ρ₀ : ρ≠0 := (Real.sqrt_pos.mpr h₀).ne'
  have T := d.const_mul ρ
  have phase (t : ℝ) :
      ρ*actualFillingFixedDensityGraphCurrent G (actualFillingGraphDirectionalSlope P V t) z h i=
        stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) z i := by
    unfold actualFillingFixedDensityGraphCurrent
    rw [show stationaryGraphSpatialFlux G (actualFillingGraphDirectionalSlope P V t) z i=
      stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) z i from rfl]
    rw [mul_comm]
    exact div_mul_cancel₀ _ ρ₀
  have Coeff (j : Ix3) :
      actualFillingNativeWrittenPrincipal A H w b y i j=
        ρ*((Real.sqrt (H.metric b y).det/ρ*(stationaryGraphPressure G p z)⁻¹)*((H.metric b y)⁻¹) i j) := by
    unfold actualFillingNativeWrittenPrincipal
    simp only [Matrix.smul_apply,smul_eq_mul]
    rw [sameW]
    change ρ*(Real.sqrt (H.metric b y).det/ρ*(stationaryGraphPressure G p z)⁻¹)*((H.metric b y)⁻¹) i j=_
    ring
  have e : ρ*(∑ j : Ix3,(Real.sqrt (H.metric b y).det/ρ*(stationaryGraphPressure G p z)⁻¹)*
        ((H.metric b y)⁻¹) i j*v z j)=
      ∑ j : Ix3,actualFillingNativeWrittenPrincipal A H w b y i j*v z j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>by rw [Coeff j];ring)
  have F : (fun t=>ρ*actualFillingFixedDensityGraphCurrent G (actualFillingGraphDirectionalSlope P V t) z h i)=
      fun t=>stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) z i := funext phase
  rw [F] at T
  change HasDerivAt _ (ρ*(∑ j : Ix3,
    (Real.sqrt (actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) P)).det/ρ*
      (stationaryGraphPressure G p z)⁻¹)*
    ((actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) P))⁻¹) i j*v z j)) 0 at T
  rw [←sameH,e] at T
  exact T

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_height_ray_point_symbol_is_same_native_divergence_coefficient