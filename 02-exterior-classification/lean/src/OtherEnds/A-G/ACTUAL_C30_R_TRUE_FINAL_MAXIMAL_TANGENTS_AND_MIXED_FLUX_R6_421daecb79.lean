import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_ORIGINAL_MARKED_COMPACT_BIFURCATION_FACE_HAS_ALL_FOUR_TRUE_ELECTROMAGNETIC_AND_KOMAR_HODGE_MIXED_SCREEN_ROWS_ZERO_ON_BOTH_ORIGINAL_NULL_AXES_M106
import TOD4_GRAPH_FACE_ACTUAL_RINDLER_REGULAR_ZERO_TRACE_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_SELECTED_CLOSED_DOUBLE_STRATUM_HAS_A_SPECIFIC_SMOOTH_ANGULAR_PROJECTION_AND_ACTUAL_SPACETIME_IMMERSION_READING_EVERY_GENUINE_LABEL
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]
set_option autoImplicit false
theorem the_same_regular_reflected_height_has_its_true_physical_zero_trace_and_enters_its_own_positive_quadrant
    {Y Z:Type*} [NormedAddCommGroup Y][TopologicalSpace Z][T2Space Z]
    (σ:ℝ×Y→Z)(w r:ℝ×Y→ℝ)(χ:(ℝ×ℝ)×Y→Z)(J:Y→Z)(side:Set Z)(C:ℝ)(c1:1≤C)
    (room:∀ᶠ a:(ℝ×ℝ)×Y in 𝓝 0,ContinuousAt χ a ∧ (0<a.1.1→0<a.1.2→χ a∈side))
    (axis:∀ᶠ y:Y in 𝓝 0,χ ((0,0),y)=J y)
    (graph:∀ᶠ a:ℝ×Y in 𝓝 0,ContinuousAt σ a ∧ ContinuousAt w a ∧ (0<a.1→
       0≤r a ∧ r a≤a.1 ∧ a.1≤C*r a ∧ a.1^2-(w a)^2=(r a)^2 ∧ σ a=χ ((a.1+w a,a.1-w a),a.2))):
    (∀ᶠ y:Y in 𝓝 0,w (0,y)=0 ∧ σ (0,y)=J y) ∧
      (∀ᶠ a:ℝ×Y in 𝓝 0,0<a.1→0<a.1+w a ∧ 0<a.1-w a ∧ σ a∈side):=by
  classical
  let lim:=Real.sqrt (1-(C⁻¹)^2)
  have price:∀ᶠ a:ℝ×Y in 𝓝 0,0<a.1→0≤lim ∧ lim<1 ∧ |w a|≤lim*a.1 ∧ σ a=χ ((a.1+w a,a.1-w a),a.2):=by
    filter_upwards [graph] with a ga
    intro ax
    obtain ⟨r0,rx,cx,quad,physical⟩:=ga.2.2 ax
    obtain ⟨no,one,bound⟩:=Tod4.actualGraph_face_same_regular_height_uniform_wedge_margin a.1 (w a) (r a) C r0 rx c1 cx quad
    exact ⟨no,one,bound,physical⟩
  let atZero:=fun y:Y=>((0:ℝ),y)
  let atFace:=fun y:Y=>((0:ℝ×ℝ),y)
  have f0:Tendsto atZero (𝓝 (0:Y)) (𝓝 0):=(continuous_const.prodMk continuous_id).tendsto _
  have b0:Tendsto atFace (𝓝 (0:Y)) (𝓝 0):=(continuous_const.prodMk continuous_id).tendsto _
  have edges:∀ᶠ y:Y in 𝓝 0,w (0,y)=0 ∧ σ (0,y)=J y:=by
    filter_upwards [f0.eventually graph,f0.eventually (eventually_eventually_nhds.mpr price),b0.eventually room,axis] with y ga around reg mark
    let e₀:=fun x:ℝ=>(x,y)
    have lift:Tendsto e₀ (𝓝 0) (𝓝 (atZero y)):=(continuous_id.prodMk continuous_const).tendsto _
    have lw:ContinuousAt (fun u:ℝ=>w (u,y)) 0:=ga.2.1.comp (f:=e₀) (continuous_id.prodMk continuous_const).continuousAt
    have window:=lift.eventually around
    obtain ⟨d,dp,small⟩:=Metric.mem_nhds_iff.mp window
    have line(x:ℝ)(hx:x∈Ioo (0:ℝ) d):|w (x,y)|≤lim*x:=by
      have bd:x∈ball (0:ℝ) d:=by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1];exact hx.2
      exact (small bd hx.1).2.2.1
    have wt:=Tod4.actualGraph_face_same_regraph_continuous_zero_trace (fun x:ℝ=>w (x,y)) d lim dp (Real.sqrt_nonneg _) line
    have wz:w (0,y)=0:=tendsto_nhds_unique (lw.tendsto.mono_left nhdsWithin_le_nhds) wt
    let liftχ:=fun t:ℝ=>((t+w (t,y),t-w (t,y)),y)
    have inputs:Tendsto liftχ (𝓝 0) (𝓝 (atFace y)):=by
      have cont:ContinuousAt liftχ 0:=((continuousAt_id.add lw).prodMk (continuousAt_id.sub lw)).prodMk continuousAt_const
      have base:liftχ 0=atFace y:=by dsimp only [liftχ,atFace];rw [wz,add_zero,sub_zero];rfl
      rw [←base];exact cont.tendsto
    have pairs: (fun t:ℝ=>σ (t,y))=ᶠ[𝓝[>] (0:ℝ)](χ ∘ liftχ):=by
      filter_upwards [window.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin:∀ᶠ t:ℝ in 𝓝[>] 0,0<t)] with t ok ht
      exact (ok ht).2.2.2
    have same:σ (0,y)=χ (atFace y):=tendsto_nhds_unique ((ga.1.tendsto.comp lift).mono_left nhdsWithin_le_nhds) (((reg.1.tendsto.comp inputs).mono_left nhdsWithin_le_nhds).congr' pairs.symm)
    exact ⟨wz,same.trans mark⟩
  have wz0:w (0:ℝ×Y)=0:=edges.self_of_nhds.1
  let coord:=fun a:ℝ×Y=>((a.1+w a,a.1-w a),a.2)
  have tr:Tendsto coord (𝓝 0) (𝓝 0):=by
    have cw:=graph.self_of_nhds.2.1
    have cc:ContinuousAt coord 0:=((continuousAt_fst.add cw).prodMk (continuousAt_fst.sub cw)).prodMk continuousAt_snd
    have at0:coord 0=0:=by change (((0:ℝ)+w 0,0-w 0),(0:Y))=0;rw [wz0,add_zero,sub_zero];rfl
    rw [←at0];exact cc.tendsto
  have sideData:∀ᶠ a:ℝ×Y in 𝓝 0,0<a.1→0<a.1+w a ∧ 0<a.1-w a ∧ σ a∈side:=by
    filter_upwards [price,tr.eventually room] with a pr positiveSide
    intro ha
    obtain ⟨_,small,bound,move⟩:=pr ha
    have strict:=bound.trans_lt (show lim*a.1<a.1 by simpa only [one_mul] using mul_lt_mul_of_pos_right small ha)
    obtain ⟨lo,hi⟩:=abs_lt.mp strict
    have aa:0<a.1+w a:=by linarith only [lo]
    have bb:0<a.1-w a:=sub_pos.mpr hi
    have phys:σ a∈side:=by rw [move];exact positiveSide.2 aa bb
    exact ⟨aa,bb,phys⟩
  exact ⟨edges,sideData⟩

def OriginalOneSideCornerJetBox.samePhysicalRegularMaximalSectionMarkedFaceRead
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)(side:Set M):Prop:=
    let e:=extChartAt STModel p;let z:=e p
    let Y:=OriginalCornerTransversePlane D.axis;let J:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    ∀(σ:ℝ×Y→M)(w r:ℝ×Y→ℝ)(χ:(ℝ×ℝ)×Y→M)(C:ℝ),1≤C→
    (∀ᶠ a:(ℝ×ℝ)×Y in 𝓝 0,χ a∈e.source ∧ ContinuousAt χ a ∧ (0<a.1.1→0<a.1.2→χ a∈side))→
    (∀ᶠ y:Y in 𝓝 0,e (χ ((0,0),y))=J y)→
    (∀ᶠ a:ℝ×Y in 𝓝 0,ContinuousAt σ a ∧ ContinuousAt w a ∧ (0<a.1→
      0≤r a ∧ r a≤a.1 ∧ a.1≤C*r a ∧ a.1^2-(w a)^2=(r a)^2 ∧ σ a=χ ((a.1+w a,a.1-w a),a.2)))→
    let G:=coordTensor H.g p;let K:=actualExteriorOne (fun m=>H.g m (H.T m))
    let sectionRead:=fun y:Y=>e (σ (0,y))
    (∀ᶠ y:Y in 𝓝 0,w (0,y)=0 ∧ σ (0,y)=D.actualAngularLipImmersion y ∧ sectionRead y=J y) ∧
    (∀ᶠ a:ℝ×Y in 𝓝 0,0<a.1→0<a.1+w a ∧ 0<a.1-w a ∧ σ a∈side ∧ σ a∈H.outside) ∧
    (∀ᶠ y:Y in 𝓝 0,fderiv ℝ sectionRead y=fderiv ℝ J y ∧
      mfderiv 𝓘(ℝ,Y) STModel (fun v:Y=>σ (0,v)) y=mfderiv 𝓘(ℝ,Y) STModel D.actualAngularLipImmersion y) ∧
    writtenGenerator H.flow p z∈(fderiv ℝ sectionRead 0).range ∧
    (∀u:Y,u≠0→0<chartB G z (fderiv ℝ sectionRead 0 u) (fderiv ℝ sectionRead 0 u)) ∧
    ∀s:ℝ,s=1 ∨ s= -1→∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:Y,
      let n:=D.nativeCornerSheetNullAxis h 0;let v:=fderiv ℝ sectionRead 0 u
      chartB (coordTensor H.F p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor H.F p) s) z n v=0 ∧
        chartB (coordTensor K p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor K p) s) z n v=0

theorem OriginalOneSideCornerJetBox.the_fixed_genuine_chamber_transfers_its_original_spacelike_Killing_tangent_and_the_four_physical_mixed_rows_to_every_actual_regular_reflected_maximal_section_in_that_same_register
    [T2Space M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)(side:Set M)(inc:side⊆H.outside)
    (physical:
    let Y:=OriginalCornerTransversePlane D.axis
    let z:=extChartAt STModel p p
    let J:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let K:=actualExteriorOne (fun y=>H.g y (H.T y))
    let G:=coordTensor H.g p
    writtenGenerator H.flow p z∈(fderiv ℝ J 0).range ∧
    FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      (∀u:Y,u≠0→0<chartB G z (fderiv ℝ J 0 u) (fderiv ℝ J 0 u)) ∧
      ∀s:ℝ,s=1 ∨ s= -1 →
      ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:Y,
        let n:=D.nativeCornerSheetNullAxis h 0
        let v:=fderiv ℝ J 0 u
        chartB (coordTensor H.F p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor H.F p) s) z n v=0 ∧
        chartB (coordTensor K p) z n v=0 ∧ chartB (writtenFixedHodge G (coordTensor K p) s) z n v=0):
    D.samePhysicalRegularMaximalSectionMarkedFaceRead side:=by
  classical
  obtain ⟨kt,_,sp,mix⟩:=physical
  unfold OriginalOneSideCornerJetBox.samePhysicalRegularMaximalSectionMarkedFaceRead
  intro e z Y J σ w r χ C c1 room axis graph G K sectionRead
  let atFace:=fun y:Y=>((0:ℝ×ℝ),y)
  have b0:Tendsto atFace (𝓝 (0:Y)) (𝓝 0):=(continuous_const.prodMk continuous_id).tendsto _
  have read:∀ᶠ y:Y in 𝓝 0,χ ((0,0),y)=D.actualAngularLipImmersion y:=by
    filter_upwards [b0.eventually room,axis] with y ok mark
    change χ (atFace y)=e.symm (J y)
    rw [←mark]
    exact (e.left_inv ok.1).symm
  obtain ⟨tr,sideData⟩:=the_same_regular_reflected_height_has_its_true_physical_zero_trace_and_enters_its_own_positive_quadrant σ w r χ D.actualAngularLipImmersion side C c1 (room.mono fun _ h=>h.2) read graph
  have phys:(fun y:Y=>σ (0,y))=ᶠ[𝓝 0] D.actualAngularLipImmersion:=tr.mono (fun _ a=>a.2)
  have written:sectionRead=ᶠ[𝓝 0] J:=by
    filter_upwards [tr,read,axis] with y actual rr mark
    exact (congrArg e (actual.2.trans rr.symm)).trans mark
  have df:fderiv ℝ sectionRead 0=fderiv ℝ J 0:=written.fderiv_eq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [tr,written] with y h w
    exact ⟨h.1,h.2,w⟩
  · filter_upwards [sideData] with a h pos
    obtain ⟨la,lb,hq⟩:=h pos
    exact ⟨la,lb,hq,inc hq⟩
  · filter_upwards [eventually_eventually_nhds.mpr written,eventually_eventually_nhds.mpr phys] with y wq pq
    have W:sectionRead=ᶠ[𝓝 y]J:=wq
    have P:(fun v:Y=>σ (0,v))=ᶠ[𝓝 y] D.actualAngularLipImmersion:=pq
    exact ⟨W.fderiv_eq,P.mfderiv_eq⟩
  · rw [df];exact kt
  · rw [df];exact sp
  · rw [df];exact mix

theorem the_regular_reflected_end_of_the_final_maximal_section_has_the_same_original_bifurcation_lip_the_same_angular_tangent_plane_the_correct_inward_side_and_all_four_physical_mixed_zero_rows
    [T2Space M](H:ClassificationInput (M:=M) (S:=S))(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (positive:l.point∈H.HplusClosed)(negative:l.point∈H.HminusClosed):
    let p:=l.point
    ∃(D:H.OriginalOneSideCornerJetBox p)(side:Set M),IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
    D.samePhysicalRegularMaximalSectionMarkedFaceRead side:=by
  classical
  intro p
  obtain ⟨D,side,op,mem,inc,germ,allRows⟩:=H.kn_actual_the_same_original_labeled_bifurcating_face_has_a_single_genuine_spacelike_tangent_plane_on_which_both_normal_axes_have_zero_mixed_component_in_each_of_F_starF_dK_and_stardK_of_the_original_stationary_solution l positive negative
  refine ⟨D,side,op,mem,inc,germ,?_⟩
  exact D.the_fixed_genuine_chamber_transfers_its_original_spacelike_Killing_tangent_and_the_four_physical_mixed_rows_to_every_actual_regular_reflected_maximal_section_in_that_same_register side inc allRows
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_regular_reflected_end_of_the_final_maximal_section_has_the_same_original_bifurcation_lip_the_same_angular_tangent_plane_the_correct_inward_side_and_all_four_physical_mixed_zero_rows
