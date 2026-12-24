import TOD6_OTHER_END_ACTUAL_THE_TWO_REAL_OUTWARD_NULL_SHEET_FIELDS_AT_A_SELECTED_PHYSICAL_CORNER_GENERATE_TWO_SMOOTH_FAMILIES_FROM_THE_SAME_LIP_WHOSE_POSITIVE_TIMES_ENTER_THE_TRUE_POSITIVE_GAP_R5
import TOD6_OTHER_END_ACTUAL_NEAR_A_SELECTED_ORIGINAL_CORNER_THE_POSITIVE_CONTINUED_GAP_IS_EXACTLY_THE_ORIGINAL_OPEN_SIDE_JET_WINDOW_IN_THE_SAME_PHYSICAL_SPATIAL_COORDINATES_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.each_outgoing_sheet_owns_a_genuine_jointly_smooth_spatial_parametrization_from_its_true_corner_lip_and_all_positive_axes_remain_in_the_selected_original_spatial_gate
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M}
    (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (upper:Bool):
    let V:=OriginalCornerTransversePlane D.axis
    let h:=if upper then D.upperSpatialContinuation else D.lowerSpatialContinuation
    let a:ℝ:=if upper then 1 else -1
    let X:=fun x:SpaceModel=>a • D.nativeSpatialNullAxis h x
    ∃Q:V×ℝ→SpaceModel,Q 0=0 ∧
      (∀ᶠ y in 𝓝 (0:V),Q (y,0)=D.spatialActualLip y) ∧
      ∀ᶠ b in 𝓝 (0:V×ℝ),ContDiffAt ℝ ∞ Q b ∧
        HasDerivAt (fun t:ℝ=>Q (b.1,t)) (X (Q b)) b.2 ∧
        (0<b.2→0<D.actualContinuationGap (Q b) ∧ Q b∈D.physicalSpatialJetWindow):=by
  intro V h a X
  have hx:X∈({D.nativeSpatialNullAxis D.upperSpatialContinuation,fun x:SpaceModel=> -D.nativeSpatialNullAxis D.lowerSpatialContinuation x}:Set (SpaceModel→SpaceModel)):=by
    cases upper <;> simp [X,a,h]
  obtain ⟨d,dp,P,raw⟩:=D.the_same_original_corner_lip_has_both_outward_native_null_flows_with_true_positive_gap_increase_and_no_second_lip_crossing_on_one_uniform_time_box future X hx
  let L:=D.spatialActualLip
  let A:=fun b:V×ℝ=>(L b.1,b.2)
  let Q:=P ∘ A
  have l0:L 0=0:=D.spatialActualLip_zero
  have allL:∀ᶠ y in 𝓝 (0:V),ContDiffAt ℝ ∞ L y:=D.same_box_lip_actual_spatial_time_and_side_near_center.mono (fun _ g=>g.1)
  have lc:ContDiffAt ℝ ∞ L (0:V):=allL.self_of_nhds
  have ft:Tendsto L (𝓝 (0:V)) (𝓝 (0:SpaceModel)):=by simpa only [l0] using lc.continuousAt.tendsto
  have af:ContDiffAt ℝ ∞ A 0:=(lc.comp (0:V×ℝ) contDiffAt_fst).prodMk contDiffAt_snd
  have a0:A 0=((0:SpaceModel),(0:ℝ)):=Prod.ext l0 rfl
  have it:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  have start:P (0,0)=0:=(raw 0 (mem_ball_self dp)).1
  have p0:ContDiffAt ℝ ∞ P (A 0):=by rw [a0];exact ((raw 0 (mem_ball_self dp)).2.1 0 it).1
  have dQ:ContDiffAt ℝ ∞ Q 0:=p0.comp 0 af
  have q0:Q 0=0:=(congrArg P a0).trans start
  have qt:Tendsto Q (𝓝 (0:V×ℝ)) (𝓝 (0:SpaceModel)):=by simpa only [q0] using dQ.continuousAt.tendsto
  have gapLip:∀ᶠ y in 𝓝 (0:V),D.actualContinuationGap (L y)=0:=by
    filter_upwards [D.physical_time_lip_eventually_reads_both_original_continuations] with y v
    change D.upperSpatialContinuation (D.spatialActualLip y)-D.lowerSpatialContinuation (D.spatialActualLip y)=0
    rw [←v.1,←v.2,sub_self]
  have fst:Tendsto (fun b:V×ℝ=>b.1) (𝓝 (0:V×ℝ)) (𝓝 (0:V)):=continuous_fst.tendsto _
  have snd:Tendsto (fun b:V×ℝ=>b.2) (𝓝 (0:V×ℝ)) (𝓝 (0:ℝ)):=continuous_snd.tendsto _
  refine ⟨Q,q0,?_,?_⟩
  · filter_upwards [ft.eventually (ball_mem_nhds (0:SpaceModel) dp)] with y here
    exact (raw (L y) here).1
  · filter_upwards [(ft.comp fst).eventually (ball_mem_nhds 0 dp),snd.eventually (isOpen_Ioo.mem_nhds it),fst.eventually gapLip,fst.eventually allL,qt.eventually D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner] with b near tm gap sm gate
    obtain ⟨_,j,_,dir⟩:=raw (L b.1) near
    have smoothA:ContDiffAt ℝ ∞ A b:=(sm.comp b contDiffAt_fst).prodMk contDiffAt_snd
    have qSmooth:ContDiffAt ℝ ∞ Q b:=((j b.2 tm).1).comp b smoothA
    refine ⟨qSmooth,(j b.2 tm).2,fun pos=>?_⟩
    have g:0<D.actualContinuationGap (Q b):=((dir gap b.2 tm).1).mpr pos
    exact ⟨g,gate.mp g⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.each_outgoing_sheet_owns_a_genuine_jointly_smooth_spatial_parametrization_from_its_true_corner_lip_and_all_positive_axes_remain_in_the_selected_original_spatial_gate
