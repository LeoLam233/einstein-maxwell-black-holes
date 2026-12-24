import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_MIXED_FINITE_EDGE_HAS_A_SINGLE_SELECTION_OF_SIGNED_PHYSICAL_GENERATOR_MARKS_WITHOUT_CHOOSING_COORDINATES_OR_REQUIRING_A_GLOBAL_OBSERVER_R3
import TOD6_OTHER_END_ACTUAL_C30R_ANY_GENUINE_HORIZON_TANGENT_OF_THE_ACTUAL_ORDINARY_FINITE_EDGE_LAUNCHES_A_FUTURE_AFFINE_RAY_AVOIDING_THE_ENTIRE_ORIGINAL_SECTION_CLOSURE_AT_EVERY_POSITIVE_ATTAINED_TIME_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ORDINARY_PAST_FINITE_SECTION_USES_ITS_ORIGINAL_ACAUSAL_COPY_AND_PHYSICAL_METRIC_TO_EXCLUDE_BOTH_SIGNED_PROJECTIVE_AFFINE_RETURNS_WITHOUT_A_NEW_SECTION_OR_A_REVERSED_AFFINE_CLOCK_R6
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTHED_FINITE_FACE_OWNS_ITS_AMBIENT_DEFINING_FUNCTION_AND_POSITIVE_NULL_DIFFERENTIAL_R2
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_IN_THE_OPEN_INTRINSIC_ANGLE_CHART_OF_THE_FINITE_CUT_HAS_THE_PHYSICAL_ANGULAR_READBACK_OF_THE_SAME_TRUE_CLOSED_FOOT_FOLIATIONS_IN_THAT_ORIGINAL_CORNER_R2
import TOD6_OTHER_END_ACTUAL_A_TRUE_SPACETIME_DEFINING_FUNCTION_OF_A_FINITE_S1_FACE_PAYS_THE_ORIENTED_NULL_JET_IN_THE_SELECTED_NATIVE_CORNER_CHART_REGARDLESS_OF_THE_SMOOTHING_CHART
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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]

/-- The terminal producer already gives this ambient rho, its zero germ and its spacelike
kernel at the actual finite label. There is no second smoothing chart, no request
for a new margin at neighbouring points, and no pre-registered affine exclusion. -/
theorem the_true_original_terminal_defining_function_at_a_genuine_ordinary_finite_section_label_excludes_every_positive_attained_flight_of_its_intrinsically_marked_signed_maximal_ray
    (H:ClassificationInput (M:=M) (S:=S))(core:Set H.outside)
    (C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))(l:C)
    (K:Set M)(ρ:M→ℝ)(sm:ContMDiffAt STModel RModel ∞ ρ l.val.point)(zero:ρ l.val.point=0)
    (rep:∀ᶠ q in 𝓝 l.val.point,ρ q=0↔q∈K)
    (kernel:∀w:TVec l.val.point,w≠0→mfderiv STModel RModel ρ l.val.point w=0→0<H.g l.val.point w w)
    (insideK:∀ᶠ w in 𝓝 l.val.point,w∈K→w∈H.outside→w∈Subtype.val '' core)
    (ac:∀x y:H.outside,x∈core→y∈core→CausalIn H.g H.timeDirection H.outside x y→x=y)
    {k:C→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark C k)
    (ordinary:l.val.point∉H.HplusClosed∩H.HminusClosed):
    ∀t∈H.originalCenteredAffineDomain (k l).2,0<t→(H.originalCenteredAffinePhase (k l).2 t).1∉closure (Subtype.val '' core):=by
  classical
  let p:=l.val.point
  let z:=(k l).2
  let v:SpaceTimeModel:=z.2
  have slot:(p,v)=z:=Prod.ext (mk l).1.symm rfl
  have data:=(mk l).2.2.2 ordinary
  intro t att pos
  have actual:t∈H.originalCenteredAffineDomain (p,v):=slot.symm ▸ att
  cases sg:(k l).1
  · rw [sg] at data
    let B:=H.horizonTimeReverse
    obtain ⟨C',equal,ac'⟩:=reversing_the_time_direction_on_the_very_same_exterior_preserves_acausality_of_the_same_section_with_exactly_the_same_ambient_image H.g H.timeDirection H.outside B.outside H.horizonTimeReverse_outside core ac
    have inside:∀ᶠ w in 𝓝 p,w∈K→w∈B.outside→w∈Subtype.val '' C':=by
      rw [equal,H.horizonTimeReverse_outside];exact insideK
    obtain ⟨isNull,future,γ,g0,cv,stay,der⟩:=data.2.1
    obtain ⟨dom,path⟩:=H.reversing_the_time_orientation_of_the_original_metric_preserves_the_whole_signed_maximal_affine_domain_and_the_exact_same_true_physical_event_and_velocity_for_each_launch (p,v)
    have forbid:=B.the_actual_future_null_ray_launched_along_any_ordinary_horizon_tangent_of_the_true_spacelike_finite_section_never_hits_the_ambient_closure_of_that_section_at_any_positive_attained_affine_time C' ac' p v data.1 K ρ sm zero rep kernel inside isNull future γ g0 cv stay der t pos (dom.symm ▸ actual)
    rw [path actual,equal,slot] at forbid
    exact forbid
  · rw [sg] at data
    obtain ⟨isNull,future,γ,g0,cv,stay,der⟩:=data.2.1
    have forbid:=H.the_actual_future_null_ray_launched_along_any_ordinary_horizon_tangent_of_the_true_spacelike_finite_section_never_hits_the_ambient_closure_of_that_section_at_any_positive_attained_affine_time core ac p v data.1 K ρ sm zero rep kernel insideK isNull future γ g0 cv stay der t pos actual
    rw [slot] at forbid
    exact forbid

/-- At the true double label the same terminal datum has two opposite signed
root derivatives. It yields an open angular chart of the closure on the given side
and reads either boundary point using a foot chart belonging to that same side. -/
theorem OriginalOneSideCornerJetBox.the_true_original_terminal_defining_function_at_a_genuine_double_label_produces_the_whole_local_angular_homeomorphism_on_both_physical_faces_and_its_two_actual_foot_readers
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))(side:Set M)
    (sr:∀ᶠ q in 𝓝 p,let a:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side↔D.lowerSpatialContinuation a.2<a.1 ∧ a.1<D.upperSpatialContinuation a.2)
    (K:Set M)(ρ:M→ℝ)(smooth:ContMDiffAt STModel RModel ∞ ρ p)(zero:ρ p=0)
    (real:∀ᶠ q in 𝓝 p,ρ q=0↔q∈K)
    (kernel:∀w:TVec p,w≠0→mfderiv STModel RModel ρ p w=0→0<H.g p w w):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p;let _z:=e p
    let E:=K ∩ closure side ∩ (H.HplusClosed ∪ H.HminusClosed)
    ∃(G:D.ActualPhysicalFootChart true side)(P:D.ActualPhysicalFootChart false side)(B:Set V)(C:Set E),IsOpen B ∧ (0:V)∈B ∧ IsOpen C ∧
      (∃w:C,w.val.val=p) ∧ ∃i:B≃ₜC,
        (∀v:B,(i v).val.val∈H.HplusClosed→(G.read (i v).val.val).1=v.val) ∧
        (∀v:B,(i v).val.val∈H.HminusClosed→(P.read (i v).val.val).1=v.val) ∧
        (∀w:C,w.val.val∈H.HplusClosed→(i.symm w).val=(G.read w.val.val).1) ∧
        (∀w:C,w.val.val∈H.HminusClosed→(i.symm w).val=(P.read w.val.val).1):=by
  obtain ⟨θ,θ0,θs,up,down,_,reads⟩:=D.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes future K ρ smooth zero real kernel
  have positive:0<fderiv ℝ θ (extChartAt STModel p p) (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0):=by rw [up];norm_num
  exact D.the_open_angle_homeomorphism_of_the_actual_spacelike_cut_owns_both_of_its_true_closed_horizon_foot_charts_and_their_reciprocal_angular_readout_at_every_point_of_either_face future side sr K θ θ0 θs positive down reads
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_original_terminal_defining_function_at_a_genuine_ordinary_finite_section_label_excludes_every_positive_attained_flight_of_its_intrinsically_marked_signed_maximal_ray
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_true_original_terminal_defining_function_at_a_genuine_double_label_produces_the_whole_local_angular_homeomorphism_on_both_physical_faces_and_its_two_actual_foot_readers
