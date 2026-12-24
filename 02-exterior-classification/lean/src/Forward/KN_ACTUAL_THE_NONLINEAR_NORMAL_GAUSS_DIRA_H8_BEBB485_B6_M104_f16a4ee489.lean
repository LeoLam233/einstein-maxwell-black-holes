import TOD2_FORWARD_KN_ACTUAL_THE_NONINTEGRABLE_HORIZONTAL_FRAME_HAS_ITS_OWN_EVERYWHERE_SMOOTH_TIMELIKE_UNIT_NORMAL_COMPUTED_FROM_THE_PHYSICAL_GRAPH_GRAM_AND_THE_SAME_ELECTROVAC_MOVING_BASIS_M97
import TOD2_FORWARD_KN_ACTUAL_THE_UNIQUE_NATIVE_POSITIVE_TRIANGULAR_SPIN_FRAME_OF_THE_REAL_SECTION_AND_THE_TRUE_GRAPH_NORMAL_FORM_A_SINGLE_FUTURE_HOD_HD641CF5D48_M94
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_NATIVE_STATIONARY_ROOM_RETAINS_THE_ORIGINAL_FOUR_DIMENSIONAL_ELECTROVAC_TENSORS_WHILE_ITS_OWN_NORMAL_QUOTIE_HB8D367A95A_M102
import TOD2_FORWARD_KN_ACTUAL_THE_LOCAL_TRUE_ELECTROVAC_PRIMITIVE_AND_THE_PRESCRIBED_NATIVE_SECTION_HAVE_IDENTICAL_FOUR_BY_FOUR_METRIC_GERMS_IN_THE_A_HFEE4BCF651_M93
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic PairedGeometry SpinClifford SpatialChartCovariance StationaryRicci StationaryTransform ChartCovariance
open scoped Matrix BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
local notation "E" => SpaceTimeModel

theorem kn_actual_at_the_true_point_matching_event_the_full_normal_Gauss_frame_after_the_nonlinear_spatial_rechart_is_the_very_same_four_tetrad_of_the_original_Dirac_bulk_orientation_and_Maxwell_slots
    (G:Cov2) (x:E) (b:E→V4) (h:SpatialCov2) (q:SpaceModel) (σ:E→SpaceModel) (f:SpaceModel→SpaceModel)
    (b0:b x=0) (σ0:σ x=0) (read:h q=restMassPhysicalSpatialBlock G x)
    (frame:actualSpatialJacobian f 0=actualSpinFrame (h q))
    (conn:MetricConnectionAt G x) (lor:(G x).det<0) (sy:(G x).transpose=G x)
    (sp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) v):
    let e:=knActualShiftedHorizontalBasis b
    let n:=fun z=>knActualMovingHorizontalVector e z (restMassTrueGraphNormal G z)
    let W:=knActualHorizontalBasisChange (fun i:Ix3=>e i.succ) (fun a i z=>actualSpatialJacobian f (σ z) a i)
    let F:=actualHorizontalGaussFullFrame W n x
    let J:=(normFrameRows F).transpose
    F=knActualNativeHorizontalSpinTetradVectors G x ∧ J=knActualNativeHorizontalSpinTetrad G x ∧
      0<J.det ∧ ηLorentzFour=J.transpose*G x*J:=by
  intro e n W F J
  have atx(i:Ix4):e i x=eAxis i:=by
    change eAxis i+b x i • eAxis 0=eAxis i
    rw [b0];simp
  have normal:n x=restMassTrueGraphNormal G x:=by
    change (∑i:Ix4,restMassTrueGraphNormal G x i • e i x)=_
    simp only [atx,sum_smul_eAxis]
  have space(i:Ix3):W i x=restSpatialToSpaceTime (WithLp.toLp 2 (fun a=>actualSpinFrame (restMassPhysicalSpatialBlock G x) a i)):=by
    let v:SpaceModel:=WithLp.toLp 2 (fun a=>actualSpinFrame (restMassPhysicalSpatialBlock G x) a i)
    have cut:=congrArg (fun y:SpaceModel=>restSpatialToSpaceTime y) (sum_smul_endUnitAxis v)
    simp only [map_sum,map_smul,rest_spatial_to_true_axes] at cut
    change (∑a:Ix3,actualSpatialJacobian f (σ x) a i • e a.succ x)=restSpatialToSpaceTime v
    simp only [σ0,frame,read,atx]
    exact cut
  have vec:F=knActualNativeHorizontalSpinTetradVectors G x:=by
    funext i
    exact Fin.cases normal space i
  have mat:J=knActualNativeHorizontalSpinTetrad G x:=congrArg (fun v:Ix4→E=>(normFrameRows v).transpose) vec
  obtain ⟨_,orientation,gram,_⟩:=kn_actual_the_preferred_triangular_spin_frame_of_the_true_horizontal_metric_is_the_whole_spatial_part_of_an_explicit_original_oriented_normal_tetrad_without_any_further_normalization_or_pointwise_choice G x conn lor sy sp
  exact ⟨vec,mat,mat.symm ▸ orientation,by rw [mat];exact gram⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_at_the_true_point_matching_event_the_full_normal_Gauss_frame_after_the_nonlinear_spatial_rechart_is_the_very_same_four_tetrad_of_the_original_Dirac_bulk_orientation_and_Maxwell_slots
