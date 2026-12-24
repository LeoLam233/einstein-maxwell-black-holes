import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SPACELIKE_R5
import TOD6_OTHER_END_ACTUAL_THE_TWO_GENUINE_NULL_GENERATORS_NORMALIZED_BY_ONE_TRUE_TIMELIKE_VERTICAL_CROSS_THE_SELECTED_DOUBLE_EDGE_WITH_OPPOSITE_STRICT_GAP_DERIVATIVES
import TOD6_OTHER_END_ACTUAL_THE_SAME_NATIVE_TWO_NULL_CORNER_HAS_AN_EXPLICIT_PHYSICAL_SCREEN_READER_WHICH_INVERTS_THE_DIFFERENTIAL_OF_ITS_ACTUAL_LIP_ON_THE_COMMON_KERNEL_THROUGHOUT_A_TRUE_OPEN_GERM_R2
import DOC_ACTUAL_NULL_ENERGY_CORE_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.OriginalOneSideCornerJetBox.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))):
    let G:=coordTensor H.g p
    let z:=extChartAt STModel p p
    let dn:=fderiv ℝ D.lowerSpatialContinuation 0
    let dp:=fderiv ℝ D.upperSpatialContinuation 0
    let n:=originalCornerAmbientConormal D.frame dn
    let u:=originalCornerAmbientConormal D.frame dp
    let km:= -chartGradient G n z
    let kp:= -chartGradient G u z
    chartB G z km kp<0 ∧ 0<(dp-dn) (D.frame.symm kp).2 ∧ 0<(dp-dn) (D.frame.symm (-km)).2:=by
  intro G z dn dp n u km kp
  let W:=D.frame (1,0)
  let B:=chartB G z
  let V:=OriginalCornerTransversePlane D.axis
  let J:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  obtain ⟨kne,_,kn,pn,_,_,nr,ur⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have nW:n W=1:=(original_corner_ambient_conormal_reads_physical_columns D.frame dn 0).1
  have uW:u W=1:=(original_corner_ambient_conormal_reads_physical_columns D.frame dp 0).1
  have low(v:SpaceTimeModel):n v= -B km v:=nr v
  have top(v:SpaceTimeModel):u v= -B kp v:=by
    have eq: -u v=B kp v:=ur v
    linarith only [eq]
  have hp:=mem_extChartAt_source (I:=STModel) p
  have rd(a b:SpaceTimeModel):B a b=H.g p (chartBackward p p a) (chartBackward p p b):=chartB_read_at_source H.g p p hp a b
  have perpendicular(v:SpaceTimeModel)(wv:B W v=0):0≤B v v:=by
    have neg:H.g p (chartBackward p p W) (chartBackward p p W)<0:=future.1
    have ne:chartBackward p p W≠0:=by
      intro h
      rw [h,map_zero] at neg
      exact (lt_irrefl 0) neg
    exact (actualLorentz_causalPerp_nonnegative H.g H.lorentz p _ _ ne neg.le ((rd W v).symm.trans wv)).trans_eq (rd v v).symm
  have positive(v:SpaceTimeModel)(hne:v≠0)(hv:n v=0)(hw:u v=0):0<B v v:=by
    have at0:=D.the_actual_jacobian_of_the_selected_corner_lip_reconstructs_every_original_double_tangent_from_its_own_physical_angular_row_throughout_the_same_local_room.self_of_nhds
    have hn':originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip 0)) v=0:=by rw [D.spatialActualLip_zero];exact hv
    have hu':originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip 0)) v=0:=by rw [D.spatialActualLip_zero];exact hw
    let a:V:=(T.symm (D.frame.symm v).2).1
    have row:fderiv ℝ J 0 a=v:=at0 v hn' hu'
    have nz:a≠0:=by
      intro zero
      apply hne
      exact row.symm.trans ((congrArg (fun a:V=>fderiv ℝ J 0 a) zero).trans (map_zero _))
    have real:0<B (fderiv ℝ J 0 a) (fderiv ℝ J 0 a):=D.same_box_actual_lip_center_is_spacelike a nz
    rwa [row] at real
  obtain ⟨pair,hi,lo⟩:=the_original_two_null_normals_with_the_same_vertical_normalization_and_a_spacelike_common_lip_have_strictly_opposite_transverse_derivatives_of_the_same_height_gap B n u W km kp (chartB_symm H.g H.lorentz p z) perpendicular nW uW low top kne kn pn positive
  have gap(v:SpaceTimeModel):(n-u) v=(dp-dn) (D.frame.symm v).2:=by
    change ((D.frame.symm v).1-dn (D.frame.symm v).2)-((D.frame.symm v).1-dp (D.frame.symm v).2)=dp (D.frame.symm v).2-dn (D.frame.symm v).2
    ring
  refine ⟨pair,(gap kp) ▸ hi,?_⟩
  rw [map_neg,Prod.snd_neg,map_neg,neg_pos]
  exact (gap km) ▸ lo
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection
