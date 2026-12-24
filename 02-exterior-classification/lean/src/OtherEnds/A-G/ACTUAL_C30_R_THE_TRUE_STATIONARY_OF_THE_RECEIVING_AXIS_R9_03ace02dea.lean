import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_IMAGE_OF_AN_OUTGOING_CORNER_RAY_STAYS_ON_THE_IDENTICAL_RECEIVING_AXIS_AND_IS_READ_BY_ITS_NONNEGATIVE_SMOOTH_CLOCK_R4
import TOD6_OTHER_END_ACTUAL_C30R_TRUE_CURVES_AGREEING_ONLY_ON_THE_CLOSED_OUTGOING_HALF_AXIS_ALREADY_HAVE_IDENTICAL_ORIGINAL_ENDPOINT_VELOCITIES_R5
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
theorem the_original_stationary_differential_carries_the_true_outgoing_null_axis_of_each_selected_corner_to_a_strictly_positive_multiple_of_the_actual_receiving_axis
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}
    {D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U V:Set M}(A:D.ActualPhysicalFootChart b U)
    (s:ℝ){D':H.OriginalOneSideCornerJetBox (H.flow.eval s p)}(B:D'.ActualPhysicalFootChart b V)
    (selected:∀ᶠ t:ℝ in 𝓝 0,0<t→H.flow.eval s (A.trueOutgoingCornerRay t)∈closure V):
    let h:=fun t:ℝ=>(B.read (H.flow.eval s (A.trueOutgoingCornerRay t))).2
    0<deriv h 0 ∧ H.framePush s p A.trueOutgoingClockColumn=(deriv h 0) • B.trueOutgoingClockColumn:=by
  intro h
  let u:=deriv h 0;let α:=A.trueOutgoingCornerRay;let β:=B.trueOutgoingCornerRay
  let F:=H.flow.eval s;let f:=F∘α
  obtain ⟨h0,reg,reach⟩:=A.a_genuine_stationary_translate_of_the_actual_positive_corner_axis_retains_the_original_receiving_foot_label_and_has_nonnegative_true_receiving_clock_on_an_entire_one_sided_interval s B selected
  obtain ⟨az,av,an,_,aS⟩:=A.its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  obtain ⟨_,bv,_,_,bS⟩:=B.its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side
  have ad:MDifferentiableAt RModel STModel α 0:=aS.self_of_nhds.1
  have bd:MDifferentiableAt RModel STModel β (h 0):=by rw [show h 0=0 from h0];exact bS.self_of_nhds.1
  have d:HasDerivAt h u 0:=reg.self_of_nhds.differentiableAt (by simp) |>.hasDerivAt
  have kh:MDifferentiableAt RModel RModel h 0:=mdifferentiableAt_iff_differentiableAt.mpr d.differentiableAt
  have pos:0≤u:=a_differentiable_real_clock_starting_at_zero_and_nonnegative_on_its_original_outgoing_half_interval_has_nonnegative_speed h u d h0 (reach.mono fun _ ht r=>(ht r).1)
  have fd:MDifferentiableAt STModel STModel F (α 0):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have left:velocity f 0=H.framePush s p A.trueOutgoingClockColumn:=by
    change mfderiv RModel STModel (F∘α) 0 (1:ℝ)=_
    rw [mfderiv_comp 0 fd ad]
    change H.framePush s (α 0) (velocity α 0)=_
    rw [show α 0=p from az,show velocity α 0=A.trueOutgoingClockColumn from av]
  have right:velocity (β∘h) 0=u • B.trueOutgoingClockColumn:=by
    change mfderiv RModel STModel (β∘h) 0 (1:ℝ)=_
    rw [mfderiv_comp 0 bd kh,mfderiv_eq_fderiv]
    change mfderiv RModel STModel β (h 0) u=_
    let L:ℝ→L[ℝ]SpaceTimeModel:=mfderiv RModel STModel β 0
    have hz:h 0=0:=h0
    let family:ℝ→(ℝ→L[ℝ]SpaceTimeModel):=fun t=>mfderiv RModel STModel β t
    have hm:family (h 0)=family 0:=congrArg family hz
    have lv:L (1:ℝ)=B.trueOutgoingClockColumn:=bv
    have mu:u=u • (1:ℝ):=by simp
    exact (congrArg (fun g:ℝ→L[ℝ]SpaceTimeModel=>g u) hm).trans
      ((congrArg L mu).trans ((L.map_smul u (1:ℝ)).trans
        (congrArg (fun w:SpaceTimeModel=>u • w) lv)))
  have paired:∀ᶠ t:ℝ in 𝓝 0,0≤t→f t=(β∘h) t:=reach.mono (fun _ hh ht=>(hh ht).2)
  have original: H.framePush s p A.trueOutgoingClockColumn=u • B.trueOutgoingClockColumn:=left.symm.trans ((two_differentiable_spacetime_curves_agreeing_on_the_closed_positive_parameter_germ_have_the_same_actual_velocity_at_the_endpoint f (β∘h) (fd.comp 0 ad) (bd.comp 0 kh) paired).trans right)
  refine ⟨lt_of_le_of_ne pos (fun z=>?_),original⟩
  apply an
  apply (H.framePush_bijective s p).1
  have uz:u=0:=z.symm
  have killed:u • B.trueOutgoingClockColumn=(0:SpaceTimeModel):=by rw [uz,zero_smul]
  exact original.trans (killed.trans (H.framePush s p).map_zero.symm)
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.the_original_stationary_differential_carries_the_true_outgoing_null_axis_of_each_selected_corner_to_a_strictly_positive_multiple_of_the_actual_receiving_axis
