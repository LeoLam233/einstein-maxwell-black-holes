import integration_tod3.RestActualSpatialTwoformCofactor
import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive
import integration_tod3.PairedFluxActualHorizontalSameDivergence
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem kn_actual_the_horizontal_spatial_spin_read_has_the_same_cyclic_entries_as_the_original_coordinate_density_including_its_metric_volume_factor
    (B:SpinRealMatrix) (r:ℝ):
    horizontalCurvatureDensityRead r B=fun i=>restActualSpatialCyclicDensity B i/r:=by
  funext i;fin_cases i <;> rfl

theorem kn_actual_every_genuine_positive_spatial_orthonormal_frame_pushes_its_measured_curvature_back_to_the_true_same_spatial_curl_divided_by_the_actual_horizontal_metric_density
    (h B:SpinRealMatrix) (J:FourMatrix) (hd:0<h.det) (alt:∀i j,B i j= -B j i)
    (orth:(actualRecoveryNativeSpatialFrameBlock J).transpose*h*actualRecoveryNativeSpatialFrameBlock J=1)
    (ori:0<(actualRecoveryNativeSpatialFrameBlock J).det):
    (actualRecoveryNativeSpatialFrameBlock J) *ᵥ actualRecoveryNativeCurvatureInTrueFrame B J=
      horizontalCurvatureDensityRead (Real.sqrt h.det) B:=by
  let L:=actualRecoveryNativeSpatialFrameBlock J
  have pos:0<L.det:=ori
  have u:IsUnit L.det:=isUnit_iff_ne_zero.mpr pos.ne'
  have sign:(1:ℝ)*L.det=1*|L.det|:=by rw [abs_of_pos pos]
  have raw:=rest_actual_oriented_spatial_cyclic_true_vector_coordinates h B L 1 1 hd u sign alt
  change L *ᵥ (fun i=>1*restActualSpatialCyclicDensity (L.transpose*B*L) i/Real.sqrt (L.transpose*h*L).det)=
    (fun i=>1*restActualSpatialCyclicDensity B i/Real.sqrt h.det) at raw
  change L *ᵥ horizontalCurvatureDensityRead 1 (L.transpose*B*L)=_
  rw [kn_actual_the_horizontal_spatial_spin_read_has_the_same_cyclic_entries_as_the_original_coordinate_density_including_its_metric_volume_factor,kn_actual_the_horizontal_spatial_spin_read_has_the_same_cyclic_entries_as_the_original_coordinate_density_including_its_metric_volume_factor]
  change L.transpose*h*L=1 at orth
  simpa only [orth,Matrix.det_one,Real.sqrt_one,one_mul] using raw

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_genuine_positive_spatial_orthonormal_frame_pushes_its_measured_curvature_back_to_the_true_same_spatial_curl_divided_by_the_actual_horizontal_metric_density
