import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98
import integration_tod3.SpinActualSpatialChartScalar
import integration_tod3.PairedFluxActualSpatialSwitchOverlap
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford SwitchedFlux RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

theorem kn_actual_the_new_raised_physical_two_form_applied_to_the_normalized_shift_is_precisely_the_contravariant_pull_of_the_original_raised_vector
    (h q J:SpinRealMatrix) (v:Tangent) (hu:IsUnit h.det) (ju:IsUnit J.det):
    (J.transpose*h*J)⁻¹ *ᵥ ((J.transpose*q*J) *ᵥ (J⁻¹ *ᵥ v))=
      J⁻¹ *ᵥ (h⁻¹ *ᵥ (q *ᵥ v)):=by
  have c:(J.transpose*q*J) *ᵥ (J⁻¹ *ᵥ v)=J.transpose *ᵥ (q *ᵥ v):=by
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv J ju,Matrix.mul_one]
  rw [c]
  have R:=rest_mass_spatial_raising_same_Gram_recharts h (J.transpose*h*J) J hu ju rfl (q *ᵥ v)
  have S:=congrArg (fun z:Tangent=>J⁻¹ *ᵥ z) R
  change J⁻¹ *ᵥ (J *ᵥ ((J.transpose*h*J)⁻¹ *ᵥ (J.transpose *ᵥ (q *ᵥ v))))=_ at S
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul J ju,Matrix.one_mulVec] at S
  exact S

theorem kn_actual_intrinsic_physical_vector_divergence_is_unchanged_under_the_true_spatial_rechart_without_an_orientation_or_normal_coordinate_sign
    (h:SpatialCov2) (f:SpaceModel→SpaceModel) (V:SpaceModel→Tangent) (x:SpaceModel)
    (hf:ContDiffAt ℝ 2 f x) (ju:IsUnit (actualSpatialJacobian f x).det)
    (old:0<(h (f x)).det) (hd:∀i j,DifferentiableAt ℝ (fun y=>h y i j) (f x))
    (sy:∀ᶠ y in 𝓝 (f x),(h y).transpose=h y)
    (vd:∀i,DifferentiableAt ℝ (fun y=>V y i) (f x))
    (gn:0<(actualNativeSpatialMetricPull h f x).det)
    (nd:∀i j,DifferentiableAt ℝ (fun z=>actualNativeSpatialMetricPull h f z i j) x)
    (ns:∀ᶠ z in 𝓝 x,(actualNativeSpatialMetricPull h f z).transpose=actualNativeSpatialMetricPull h f z)
    (nv:∀i,DifferentiableAt ℝ (fun z=>actualNativeSpatialVectorPull f V z i) x):
    actualHorizontalIntrinsicDivergence (actualNativeSpatialMetricPull h f) (actualNativeSpatialVectorPull f V) x=
      actualHorizontalIntrinsicDivergence h V (f x):=by
  let g:=actualNativeSpatialMetricPull h f
  let W:=actualNativeSpatialVectorPull f V
  have ρ:= (actualHorizontal_density_chart_partial h (f x) 0 old hd).1
  have good:∀ᶠ y in 𝓝 x,0≤(h (f y)).det:=by
    have hd':∀i j,ContinuousAt (fun y=>h y i j) (f x):=fun i j=>(hd i j).continuousAt
    have co:ContinuousAt (fun y=>(h y).det) (f x):=by
      simp_rw [Matrix.det_fin_three]
      fun_prop (disch := solve_by_elim)
    have s:ContinuousAt (fun y=>(h (f y)).det) x:=co.comp hf.continuousAt
    exact (s.tendsto.eventually (Ioi_mem_nhds old)).mono (fun _ hy=>le_of_lt hy)
  have base:=actual_native_physical_density_Divergence_rechart h f V x hf ju.ne_zero good (fun i=>ρ.mul (vd i))
  rw [actual_intrinsic_divergence_with_actual_spatial_volume g W x gn nd ns nv,
    actual_intrinsic_divergence_with_actual_spatial_volume h V (f x) old hd sy vd] at base
  have den:=actual_native_spatial_same_volume_density h f x old.le
  rw [←mul_assoc,←den] at base
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr gn).ne' base

theorem kn_actual_the_full_native_curvature_scalar_of_the_original_horizontal_spatial_metric_is_the_coordinate_horizontal_Gauss_scalar_in_one_of_its_true_normal_rooms
    (h:SpatialCov2) (f:SpaceModel→SpaceModel) (T Ω:Set SpaceModel)
    (to_:IsOpen T) (oo:IsOpen Ω) (fs:ContDiffOn ℝ ∞ f T) (fm:MapsTo f T Ω)
    (ju:∀y∈T,IsUnit (actualChartJacobian f y).det)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) Ω) (hy:∀y∈Ω,(h y).transpose=h y)
    (pos:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x:SpaceModel) (hx:x∈T) (one:actualCoordinatePull f h x=1):
    actualNativeFullScalarCurvature h (f x)=actualHorizontalIntrinsicScalar (actualCoordinatePull f h) x:=
  (actual_spatial_ricci_and_scalar_pull h f T Ω to_ oo fs fm ju hs hy pos x hx).2.symm.trans
    (actual_native_full_scalar_reads_normal_coordinate_value _ x one)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_new_raised_physical_two_form_applied_to_the_normalized_shift_is_precisely_the_contravariant_pull_of_the_original_raised_vector
#print axioms EMClassification.Tod3.Recovery.kn_actual_intrinsic_physical_vector_divergence_is_unchanged_under_the_true_spatial_rechart_without_an_orientation_or_normal_coordinate_sign
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_full_native_curvature_scalar_of_the_original_horizontal_spatial_metric_is_the_coordinate_horizontal_Gauss_scalar_in_one_of_its_true_normal_rooms
