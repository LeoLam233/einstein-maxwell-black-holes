import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_WIDTHS_AND_CAUSAL_PRICES_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_COLLAR_FORWARD_OVERLAP_SMOOTH_R5
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_STATIONARY_GENERATOR_R3
import TOD2_REALIZATION_ORIGINAL_GLUE_COMPLETE_STATIONARY_ACTION_R2
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3

/-! Time translation is the same true native Killing action on
the whole Cartesian exterior and on each fixed ingoing collar.
Its original overlapping point maps commute with every real time. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def mpActualNativeCartesianTimeTranslation (P:MPCenters k) (t:ℝ) (x:P.actualMPExteriorOpen) :
    P.actualMPExteriorOpen :=
  ⟨t • eAxis 0+x.val,by
    have H:=x.property
    change normMPNativeSpatialProjection (t • eAxis 0+x.val)∉range P.center
    rw [map_add,map_smul,(norm_MP_native_spatial_projection_axes 0).1,smul_zero,zero_add]
    exact H⟩

theorem mp_actual_original_Cartesian_time_shift_native_read (P:MPCenters k) (t:ℝ) (x:P.actualMPExteriorOpen) :
    axisRead 0 (P.mpActualNativeCartesianTimeTranslation t x).val=t+axisRead 0 x.val∧
    normMPNativeSpatialProjection (P.mpActualNativeCartesianTimeTranslation t x).val=normMPNativeSpatialProjection x.val := by
  constructor
  · change axisRead 0 (t • eAxis 0+x.val)=_
    simp [axisRead,eAxis]
  · change normMPNativeSpatialProjection (t • eAxis 0+x.val)=_
    rw [map_add,map_smul,(norm_MP_native_spatial_projection_axes 0).1,smul_zero,zero_add]

theorem mp_actual_original_Cartesian_time_shift_is_jointly_smooth (P:MPCenters k) :
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun a:ℝ×P.actualMPExteriorOpen=>P.mpActualNativeCartesianTimeTranslation a.1 a.2) := by
  let X:=P.actualMPExteriorOpen
  let f:=fun a:ℝ×X=>P.mpActualNativeCartesianTimeTranslation a.1 a.2
  intro a
  have valC : Continuous (fun b:ℝ×X=>(f b).val) :=
    (continuous_fst.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)
  have C : Continuous f:=valC.subtype_mk _
  apply contMDiffAt_iff_target.mpr
  refine ⟨C.continuousAt,?_⟩
  have S : ContMDiff (RModel.prod STModel) STModel ∞ (fun b:ℝ×X=>(f b).val) :=
    (contMDiff_fst.smul contMDiff_const).add
      ((contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=X)).comp contMDiff_snd)
  have eq : (extChartAt STModel (f a):X→E)=Subtype.val := funext
    (actual_euclidean_open_subtype_forward_reads_the_original_value X (f a))
  rw [eq]
  exact S.contMDiffAt

theorem mp_actual_original_MP_attachment_time_shifts_commute_on_true_overlap (P:MPCenters k)
    (B:OriginalMPFiniteIngoingData P) :
    let e:=B.transitions P
    let g:=fun (i:Fin k)=>knActualNativeOpenTimeTranslation
      (knSignedOpenRadial (-(B.width i)) (B.width i))
    (∀i t c,c∈(e i).source→g i t c∈(e i).source) ∧
    (∀i t c,c∈(e i).source→(e i) (g i t c)=P.mpActualNativeCartesianTimeTranslation t ((e i) c)) := by
  intro e g
  have keep (i:Fin k) (t:ℝ) (c:MPActualSignedCollar (B.width i)) (C:c∈(e i).source) :
      g i t c∈(e i).source := C
  refine ⟨keep,fun i t c C=>?_⟩
  apply Subtype.ext
  have L := P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) (g i t c) (keep i t c C)
  change ((e i) (g i t c)).val=_ at L
  rw [L]
  change actualMPAssembleCartesian
      ((g i t c).1-1*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) c.2.1.val,
        P.actualMPBlowupPosition i c.2.1.val c.2.2.val)=t • eAxis 0+((e i) c).val
  have R := P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) c C
  change ((e i) c).val=_ at R
  rw [R]
  unfold actualMPAssembleCartesian
  change (c.1+t-1*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) c.2.1.val) • eAxis 0+_ =
    t • eAxis 0 + ((c.1-1*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) c.2.1.val) • eAxis 0+_)
  rw [show c.1+t-1*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) c.2.1.val=
    t+(c.1-1*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) c.2.1.val) by ring,add_smul,add_assoc]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_Cartesian_time_shift_native_read
#print axioms EMClassification.MPCenters.mp_actual_original_Cartesian_time_shift_is_jointly_smooth
#print axioms EMClassification.MPCenters.mp_actual_original_MP_attachment_time_shifts_commute_on_true_overlap
