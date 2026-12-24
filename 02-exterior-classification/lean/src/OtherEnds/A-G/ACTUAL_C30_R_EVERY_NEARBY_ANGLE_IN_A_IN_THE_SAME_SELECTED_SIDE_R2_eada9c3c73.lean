import TOD6_OTHER_END_ACTUAL_C30R_THE_WRITTEN_IMMERSION_OF_EACH_ACTUAL_PHYSICAL_CORNER_FOOT_CHART_HAS_RANK_THREE_ON_A_FULL_OPEN_ROOM_AND_NULL_CLOCK_PAIRINGS_ON_ITS_REAL_CLOSED_HALF_R2
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_CLOCK_COLUMN_OF_ANY_TRUE_ANGULAR_AND_TIME_PRODUCT_IN_A_SMOOTH_SPACETIME_FAMILY_EQUALS_THE_VELOCITY_OF_THE_VERY_SAME_FIXED_ANGLE_CURVE_WITH_NO_UNIT_RESCALING_R3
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

namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem every_true_off_center_angular_origin_of_a_registered_corner_has_an_immersed_outgoing_arc_in_the_same_selected_original_closed_face_with_null_physical_velocity
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{V:Set M}(A:D.ActualPhysicalFootChart b V):
    let X:=OriginalCornerTransversePlane D.axis;let E:=X×ℝ;let I:=𝓘(ℝ,E);let W:E:=(0,1)
    ∀ᶠ y:X in 𝓝 0,let f:=fun t:ℝ=>A.flow (y,t)
      f 0=D.actualAngularLipImmersion y ∧ velocity f 0=mfderiv I STModel A.flow (y,0) W ∧ velocity f 0≠0 ∧
        ∀ᶠ t:ℝ in 𝓝 0,ContMDiffAt RModel STModel ∞ f t ∧ (0<t→
          f t∈closure V∩(if b then H.HplusClosed else H.HminusClosed) ∧ H.g (f t) (velocity f t) (velocity f t)=0):=by
  intro X E I W
  let e:=extChartAt STModel p
  let j:E→SpaceTimeModel:=e ∘ A.flow
  have radius:∀ᶠ z:E in 𝓝 0,z∈ball 0 A.width:=isOpen_ball.mem_nhds (mem_ball_self A.positive_width)
  have rank:=A.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
  have joint:∀ᶠ z:E in 𝓝 0,ContMDiffAt I STModel ∞ A.flow z ∧
      mfderiv I STModel A.flow z W≠0 ∧ (0<z.2→A.flow z∈closure V∩(if b then H.HplusClosed else H.HminusClosed) ∧
        H.g (A.flow z) (mfderiv I STModel A.flow z W) (mfderiv I STModel A.flow z W)=0):=by
    filter_upwards [rank,A.flow_smooth,A.side_face,radius] with z data fs side inR
    have ed:ContMDiffAt STModel STModel ∞ e (A.flow z):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using data.1)
    have col:fderiv ℝ j z W=chartForward p (A.flow z) (mfderiv I STModel A.flow z W):=by
      rw [show j=e∘A.flow from rfl,←mfderiv_eq_fderiv,mfderiv_comp z (ed.mdifferentiableAt (by simp)) (fs.mdifferentiableAt (by simp))]
      rfl
    have nz:mfderiv I STModel A.flow z W≠0:=by
      intro h
      have eq:fderiv ℝ j z W=0:=by rw [col,h,map_zero]
      have vanish:=data.2.2.1 (eq.trans (map_zero _).symm)
      exact one_ne_zero (congrArg (fun w:E=>w.2) vanish)
    refine ⟨fs,nz,fun pos=>⟨side pos,?_⟩⟩
    have norm:‖z‖<A.width:=mem_ball_zero_iff.mp inR
    have yp:z.1∈ball 0 A.width:=mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt norm)
    have tp:z.2≤A.width:=(le_abs_self _).trans (((norm_snd_le z).trans norm.le))
    exact (A.true_metric z.1 yp z.2 ⟨pos.le,tp⟩).1 W
  let base:=fun y:X=>(y,(0:ℝ))
  have lin:Tendsto base (𝓝 0) (𝓝 0):=(continuous_id.prodMk continuous_const).tendsto (0:X)
  filter_upwards [A.lip,lin.eventually (eventually_eventually_nhds.mpr joint)] with y lip room
  let f:=fun t:ℝ=>A.flow (y,t)
  have at0:=room.self_of_nhds
  have v0:=the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity A.flow y 0 (at0.1.mdifferentiableAt (by simp))
  refine ⟨lip,v0,fun h=>at0.2.1 (v0.symm.trans h),?_⟩
  have along:Tendsto (fun t:ℝ=>(y,t)) (𝓝 0) (𝓝 (base y)):=(continuous_const.prodMk continuous_id).tendsto 0
  filter_upwards [along.eventually room] with t rt
  have ins:ContMDiffAt RModel I ∞ (fun s:ℝ=>(y,s)) t:=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  have vel:=the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity A.flow y t (rt.1.mdifferentiableAt (by simp))
  exact ⟨rt.1.comp t ins,fun pos=>⟨(rt.2.2 pos).1,by rw [vel];exact (rt.2.2 pos).2⟩⟩
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.every_true_off_center_angular_origin_of_a_registered_corner_has_an_immersed_outgoing_arc_in_the_same_selected_original_closed_face_with_null_physical_velocity
