import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ACTUAL_GAP_QUADRANT_CHART_R7
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CONTINUED_GAP_POSITIVE_GERM_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_zero_set_of_its_actual_continued_gap_near_the_selected_corner_is_exactly_its_original_spatial_lip_with_the_very_same_transverse_label
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p):
    let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
    ∀ᶠ x in 𝓝 (0:SpaceModel),D.actualContinuationGap x=0 ↔ x=D.spatialActualLip (T.symm x).1:=by
  let V:=OriginalCornerTransversePlane D.axis
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let r:=fun y:V=>D.lip (y:SpaceModel)
  let q:=D.actualContinuationGap
  let h:=q ∘ T
  have hit(y:V):T (y,r y)=D.spatialActualLip y:=by
    change (y:SpaceModel)+D.lip (y:SpaceModel) • D.axis=D.lip (y:SpaceModel) • D.axis+(y:SpaceModel);abel
  have rz:r 0=0:=D.lip0
  have rt:ContinuousAt r (0:V):=by
    have l:ContinuousAt D.lip (V.subtypeL (0:V)):=by simpa only [map_zero] using D.same_box_lip_and_time_contDiffAt.1.continuousAt
    exact l.comp (V.subtypeL.continuous.continuousAt (x:=0))
  have lhit:∀ᶠ y in 𝓝 (0:V),h (y,r y)=0:=by
    filter_upwards [D.physical_time_lip_eventually_reads_both_original_continuations] with y v
    change (D.upperSpatialContinuation (T (y,r y))-D.lowerSpatialContinuation (T (y,r y)))=0
    rw [hit,←v.1,←v.2,sub_self]
  have q0:h 0=0:=by simpa only [rz,←Prod.zero_eq_mk] using lhit.self_of_nhds
  obtain ⟨⟨us,_⟩,⟨ls,_⟩⟩:=D.same_box_center_continuations_have_original_first_jet
  have qs:ContDiffAt ℝ ∞ q 0:=us.sub ls
  have ts:ContDiffAt ℝ ∞ q (T (0:V×ℝ)):=by rw [map_zero];exact qs
  have hs:ContDiffAt ℝ ∞ h 0:=ts.comp 0 T.contDiff.contDiffAt
  have grad:(fderiv ℝ h 0)= (fderiv ℝ q (T 0)).comp T.toContinuousLinearMap:=((ts.differentiableAt (by simp)).hasFDerivAt.comp 0 T.hasFDerivAt).fderiv
  have tv:T ((0:V),(1:ℝ))=D.axis:=by change (0:V).val+(1:ℝ) • D.axis=D.axis;simp
  have ne:fderiv ℝ h 0 ((0:V),(1:ℝ))≠0:=by
    rw [grad,ContinuousLinearMap.comp_apply,map_zero]
    change fderiv ℝ q 0 (T (0,1))≠0
    rw [tv]
    exact D.same_box_continued_gap_positive_derivative_near_origin.self_of_nhds.2.ne'
  let S:Set (V×ℝ):={a|h a=0}
  have read:∀ᶠ a in 𝓝 ((0:V),(0:ℝ)),a∈S ↔ h a=0:=Filter.Eventually.of_forall (fun _=>Iff.rfl)
  obtain ⟨b,_,_,root⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates S 0 0 h hs q0 ne read
  have insert:Tendsto (fun y:V=>(y,r y)) (𝓝 0) (𝓝 ((0:V),(0:ℝ))):=by simpa only [id_eq,rz] using (continuousAt_id.prodMk rt).tendsto
  have old:r=ᶠ[𝓝 (0:V)] b:=by filter_upwards [lhit,insert.eventually root] with y yy here;exact here.mp yy
  have st:Tendsto T.symm (𝓝 (0:SpaceModel)) (𝓝 (0:V×ℝ)):=by simpa only [map_zero] using T.symm.continuous.tendsto (0:SpaceModel)
  have fst:Tendsto (fun x:SpaceModel=>(T.symm x).1) (𝓝 0) (𝓝 (0:V)):=continuous_fst.continuousAt.tendsto.comp st
  filter_upwards [st.eventually root,fst.eventually old] with x xr lr
  have eq:q x=0 ↔ (T.symm x).2=b (T.symm x).1:=by simpa only [S,h,Set.mem_ofPred_eq,Function.comp_apply,T.apply_symm_apply] using xr
  rw [←lr] at eq
  change q x=0 ↔ x=D.spatialActualLip (T.symm x).1
  rw [eq,←hit]
  constructor
  · intro a
    exact (T.apply_symm_apply x).symm.trans (congrArg T (Prod.ext rfl a))
  · intro a
    have back:=congrArg (fun x:SpaceModel=>(T.symm x).2) a
    simpa only [T.symm_apply_apply] using back
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_zero_set_of_its_actual_continued_gap_near_the_selected_corner_is_exactly_its_original_spatial_lip_with_the_very_same_transverse_label
