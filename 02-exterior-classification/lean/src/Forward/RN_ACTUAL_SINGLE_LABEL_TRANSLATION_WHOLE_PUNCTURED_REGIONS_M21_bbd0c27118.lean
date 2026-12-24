import TOD2_FORWARD_RN_ACTUAL_SINGLE_POSITIVE_POLE_IS_THE_FULL_EXTREME_OPTICAL_AND_SPACETIME_METRIC_M21
import TOD2_REALIZATION_ACTUAL_ANGULAR_HOMOTOPY_TRUE_WRITTEN_MAP_R8
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_FOUR_CARTESIAN_CHART_R3
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9

/-! The center found by the static proof need not be the origin. Translation
is performed on the actual spatial coordinates of the matching chart. -/
namespace EMClassification.MPCenters
open Set Function Topology ConverseGlue KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

def mpActualSingleWrittenCenter (P:MPCenters 1):E:=
  actualSphereHomotopySpatialInclusion (P.mpActualEuclideanCenter 0)

theorem mp_actual_single_pole_translation_exact_spatial_difference (P:MPCenters 1) (z:E) :
    MPspace (z+P.mpActualSingleWrittenCenter)-P.center 0=WithLp.ofLp (knActualCartesianSpatialCL z) := by
  funext j
  change z j.succ+P.center 0 j-P.center 0 j=z j.succ
  abel

theorem mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior
    (P:MPCenters 1) (z:E) :
    z+P.mpActualSingleWrittenCenter∈MPregion P ↔ z∈knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse := by
  let x:=knActualCartesianSpatialCL z
  have a:=P.mp_actual_single_pole_translation_exact_spatial_difference z
  have b:=P.mpActualExtremeRN.actual_converse_has_published_root
  have c:=P.mp_actual_single_pole_KN_is_extreme_has_its_own_mass_and_horizon
  rw [c.2.1] at b
  change (∀i:Fin 1,MPspace (z+P.mpActualSingleWrittenCenter)≠P.center i) ↔
    outer P.mpActualExtremeRN.toPhysicalConverse-P.mass 0<‖x‖
  rw [b,sub_self,norm_pos_iff]
  constructor
  · intro h x0
    apply h 0
    apply sub_eq_zero.mp
    rw [a]
    change WithLp.ofLp x=0
    rw [x0]
    rfl
  · intro h i eq
    have i0:i=0:=Subsingleton.elim _ _
    subst i
    apply h
    ext j
    have t:=congrFun (a.symm.trans (sub_eq_zero.mpr eq)) j
    exact t

theorem mp_actual_single_pole_centered_original_MP_harmonic_is_one_plus_mass_over_the_true_radius
    (P:MPCenters 1) (z:E) :
    P.actualMPFullNativeH (z+P.mpActualSingleWrittenCenter)=1+P.mass 0/‖knActualCartesianSpatialCL z‖ := by
  let x:=knActualCartesianSpatialCL z
  let w:=z+P.mpActualSingleWrittenCenter
  let y:=WithLp.toLp 2 (MPspace w)
  have d:y-P.mpActualEuclideanCenter 0=x:=by
    ext i
    exact congrFun (P.mp_actual_single_pole_translation_exact_spatial_difference z) i
  change P.actualMPAmbientH (WithLp.ofLp y)=1+P.mass 0/‖x‖
  rw [P.mp_actual_Euclidean_label_exactly_reads_same_original_harmonic]
  simp [mpActualSameEuclideanHarmonicDeviation,d,div_eq_mul_inv]

theorem mp_actual_single_pole_both_native_metrics_agree_at_the_two_actual_translated_points
    (P:MPCenters 1) (z:E) :
    P.actualMPFullNativeMetric (z+P.mpActualSingleWrittenCenter)=knActualCompactWrittenMetric P.mpActualExtremeRN.toPhysicalConverse z := by
  rw [actualMPFullNativeMetric,P.mp_actual_single_pole_centered_original_MP_harmonic_is_one_plus_mass_over_the_true_radius]
  change mpStaticNativeMetric (1+P.mass 0/‖knActualCartesianSpatialCL z‖)=
    knActualCompactMetricSlots _ ‖knActualCartesianSpatialCL z‖⁻¹ _
  rw [P.mp_actual_single_pole_full_KN_metric_is_identically_the_conformastatic_native_metric _ (inv_nonneg.mpr (norm_nonneg _)) _,div_eq_mul_inv]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior
#print axioms EMClassification.MPCenters.mp_actual_single_pole_centered_original_MP_harmonic_is_one_plus_mass_over_the_true_radius
#print axioms EMClassification.MPCenters.mp_actual_single_pole_both_native_metrics_agree_at_the_two_actual_translated_points
