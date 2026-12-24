import TOD6_OTHER_END_ACTUAL_C30R_EVERY_RAW_REGISTERED_SEPARATED_CORNER_HAS_AN_ACTUAL_SMOOTH_ANGULAR_COORDINATE_HOMEOMORPHIC_ONTO_AN_OPEN_SET_OF_THE_FULL_SEPARATED_DOUBLE_LOCUS_WITH_EXACT_POINT_AND_SIDE_READS_AT_EVERY_ANGLE_R5
import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SIGNED_FOOT_CHART_REGISTERS_THE_GENUINE_SEPARATED_BIFURCATION_ORIGIN_OF_EVERY_ATTAINED_OUTGOING_CLOCK_SAMPLE_AT_EVERY_NEARBY_ANGLE_IN_A_COMMON_DISK
import TOD6_OTHER_END_ACTUAL_THE_FULL_REAL_FOOT_READER_OF_EITHER_CHOSEN_HORIZON_RETURNS_THE_NATIVE_ANGLE_AND_EXACT_ZERO_ON_ITS_ACTUAL_COMMON_LIP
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

namespace ClassificationInput.ActualDoubleAxisMark
theorem the_actual_open_separated_corner_surface_supplies_the_origin_of_every_nearby_event_of_each_closed_horizon_face_from_its_own_original_foot_reader_including_the_full_double_stratum
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (A:H.ActualDoubleAxisMark l)(double:l.point∈H.HplusClosed∩H.HminusClosed):
    let X:=OriginalCornerTransversePlane A.room.axis;let I:=𝓘(ℝ,X×ℝ);let D:=A.room
    let Z:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):=OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed∩H.HminusClosed)
    ∃(O:Set X)(C:Set Z),IsOpen O ∧ 0∈O ∧ IsOpen C ∧ (⟨l,double⟩:Z)∈C ∧
      ∃σ:O≃ₜC,(∀y:O,(σ y).val.val.point=D.actualAngularLipImmersion y.val ∧ (σ y).val.val.germ=𝓝[A.side] (D.actualAngularLipImmersion y.val)) ∧
        ∀(b:Bool)(F:D.ActualPhysicalFootChart b A.side),∀ᶠ q in 𝓝 l.point,
          q∈closure A.side→q∈(if b then H.HplusClosed else H.HminusClosed)→
          ∃y:O,y.val=(F.read q).1 ∧ F.flow (F.read q)=q ∧ 0≤(F.read q).2 ∧
            H.OriginalSignedCutRayOrigin b (q,mfderiv I STModel F.flow (F.read q) ((0:X),1)) (σ y).val.val ∧
            (q∈H.HplusClosed∩H.HminusClosed→F.read q=(D.actualDoubleAngle q,0) ∧ (σ y).val.val.point=q):=by
  intro X I D Z
  obtain ⟨O,C,oo,oz,co,cl,σ,owned,_⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image l double
  refine ⟨O,C,oo,oz,co,cl,σ,fun y=>⟨(owned y).1,(owned y).2.1⟩,?_⟩
  intro b F
  obtain ⟨r,rp,hr⟩:=F.each_nearby_true_original_generator_of_the_corner_has_the_actual_separated_lip_label_as_its_origin_in_the_physical_incidence_relation_independently_of_the_receiving_chart
  obtain ⟨_,az,_,geometry⟩:=D.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
  have rt:Tendsto F.read (𝓝 l.point) (𝓝 (0:X×ℝ)):=by simpa only [F.read_zero] using F.read_smooth.self_of_nhds.continuousAt.tendsto
  have ang:Tendsto (fun q:M=>(F.read q).1) (𝓝 l.point) (𝓝 (0:X)):=(continuous_fst.tendsto (0:X×ℝ)).comp rt
  have time:Tendsto (fun q:M=>(F.read q).2) (𝓝 l.point) (𝓝 (0:ℝ)):=(continuous_snd.tendsto (0:X×ℝ)).comp rt
  have jt:Tendsto D.actualDoubleAngle (𝓝 l.point) (𝓝 (0:X)):=by simpa only [az] using geometry.self_of_nhds.1.continuousAt.tendsto
  have lipRead:=F.the_angular_foot_reader_on_its_own_common_lip_returns_the_actual_original_angle_and_exact_zero_clock
  filter_upwards [F.flow_read,ang.eventually (oo.mem_nhds oz),ang.eventually (ball_mem_nhds (0:X) rp),time.eventually (Iio_mem_nhds rp),geometry,jt.eventually lipRead] with q read yo yr tr inv lip
  intro cs face
  let y:O:=⟨(F.read q).1,yo⟩
  let m:=(σ y).val.val
  have actual:=read cs face
  have incidence:=hr y.val (mem_ball_zero_iff.mp yr) m (owned y).1 (owned y).2.1 (σ y).val.property (F.read q).2 ⟨actual.2,tr⟩
  have ev:F.flow (y.val,(F.read q).2)=q:=actual.1
  change H.OriginalSignedCutRayOrigin b (F.flow (y.val,(F.read q).2),mfderiv I STModel F.flow (F.read q) ((0:X),1)) m at incidence
  rw [ev] at incidence
  refine ⟨y,rfl,actual.1,actual.2,incidence,?_⟩
  intro both
  have corner:=inv.2 cs both.1 both.2
  rw [corner] at lip
  refine ⟨lip,(owned y).1.trans ?_⟩
  have yy:y.val=D.actualDoubleAngle q:=by
    change (F.read q).1=(D.actualDoubleAngle q,(0:ℝ)).1
    exact congrArg (fun v:X×ℝ=>v.1) lip
  exact (congrArg D.actualAngularLipImmersion yy).trans corner
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.the_actual_open_separated_corner_surface_supplies_the_origin_of_every_nearby_event_of_each_closed_horizon_face_from_its_own_original_foot_reader_including_the_full_double_stratum
