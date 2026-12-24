import TOD2_FORWARD_KN_ACTUAL_THE_ONE_ORIGINAL_HORIZONTAL_SPACELIKE_SECTION_AND_ITS_ORIGINAL_MARKED_VOLUME_GIVE_TWO_GLOBAL_DIRAC_DIVERGENCE_FIELDS_FR_HEC336A4D1B_M106
import integration_tod3.SpinActualNativeEnergyGerms
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

theorem kn_actual_on_a_genuine_Hodge_marked_native_section_chart_both_global_Dirac_currents_their_true_divergences_and_the_full_scalar_are_the_ones_computed_from_the_same_original_Ernst_section_fields_by_equality_of_germs
    (he h:SpatialCov2) (B Q Qe I:SpaceModel→SpinRealMatrix) (θ:SpaceModel→ℝ) (covX X:SpaceModel→Tangent)
    (s:SpaceModel→ℝ) (x:SpaceModel)
    (metric:he=ᶠ[𝓝 x]h) (mag:Qe=ᶠ[𝓝 x]Q) (sign:s=ᶠ[𝓝 x](fun _=>(1:ℝ)))
    (current:∀ᶠ z in 𝓝 x,∀i j,B z i j=I z i j-(θ z/2)*Q z i j)
    (lower:∀ᶠ z in 𝓝 x,covX z=(h z) *ᵥ X z) (det:IsUnit (h x).det)
    (reg:∀ᶠ z in 𝓝 x,IsUnit (h z).det):
    let E₀:=fun z i=>s z*restActualSpatialCyclicDensity (B z) i/actualHorizontalChartDensity he z
    let Z₀:=fun z=>(he z)⁻¹ *ᵥ (Qe z *ᵥ ((he z)⁻¹ *ᵥ covX z))
    let E₂:=fun z=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h z) (I z)
    let c:=fun z=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h z) (Q z)
    let E₁:=fun z=>E₂ z-(θ z/2) • c z
    let Z:=fun z=>(h z)⁻¹ *ᵥ (Q z *ᵥ X z)
    E₀=ᶠ[𝓝 x]E₁ ∧ Z₀=ᶠ[𝓝 x]Z ∧
      actualHorizontalIntrinsicDivergence he E₀ x=actualHorizontalIntrinsicDivergence h E₁ x ∧
      actualHorizontalIntrinsicDivergence he Z₀ x=actualHorizontalIntrinsicDivergence h Z x ∧
      actualNativeFullScalarCurvature he x=actualNativeFullScalarCurvature h x ∧
      (he x)⁻¹ *ᵥ covX x=X x:=by
  intro E₀ Z₀ E₂ c E₁ Z
  have ee:E₀=ᶠ[𝓝 x]E₁:=by
    filter_upwards [metric,sign,current] with z mh ms val
    funext i
    change s z*B z (horizontalCyclicFirst i) (horizontalCyclicSecond i)/Real.sqrt (he z).det=
      I z (horizontalCyclicFirst i) (horizontalCyclicSecond i)/Real.sqrt (h z).det-
      (θ z/2)*(Q z (horizontalCyclicFirst i) (horizontalCyclicSecond i)/Real.sqrt (h z).det)
    rw [ms,mh,one_mul,val]
    ring
  have zz:Z₀=ᶠ[𝓝 x]Z:=by
    filter_upwards [metric,mag,lower,reg] with z mh mq mw dj
    change (he z)⁻¹ *ᵥ (Qe z *ᵥ ((he z)⁻¹ *ᵥ covX z))=_
    have lift:(h z)⁻¹ *ᵥ ((h z) *ᵥ X z)=X z:=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ dj,Matrix.one_mulVec]
    rw [mh,mq,mw,lift]
  refine ⟨ee,zz,actual_native_intrinsic_divergence_on_same_germ metric ee,
    actual_native_intrinsic_divergence_on_same_germ metric zz,actual_native_scalar_curvature_on_same_germ metric,?_⟩
  rw [metric.self_of_nhds,lower.self_of_nhds,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ det,Matrix.one_mulVec]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_a_genuine_Hodge_marked_native_section_chart_both_global_Dirac_currents_their_true_divergences_and_the_full_scalar_are_the_ones_computed_from_the_same_original_Ernst_section_fields_by_equality_of_germs
