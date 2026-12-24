import TOD6_OTHER_END_ACTUAL_STRICTLY_INSIDE_THE_SELECTED_CORNER_GAP_THE_REAL_UPPER_FACE_IS_IN_THE_CHRONOLOGICALLY_VISIBLE_FUTURE_HORIZON_AND_THE_REAL_LOWER_FACE_IS_IN_THE_VISIBLE_PAST_HORIZON_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_original_positive_spatial_gap_defines_a_true_open_directional_test_near_the_corner_all_of_whose_actual_DOC_points_are_on_the_selected_exterior_side
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)(U:Set M)
    (sr:∀ᶠ q in 𝓝 p,let a:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈U↔D.lowerSpatialContinuation a.2<a.1 ∧ a.1<D.upperSpatialContinuation a.2):
    let e:=extChartAt STModel p;let w:=fun q:M=>D.frame.symm (e q-e p)
    let g:=fun q:M=>D.actualContinuationGap (w q).2
    ∃W:Set M,IsOpen W ∧ (∀ᶠ q in 𝓝 p,q∈W↔0<g q) ∧ (∀ᶠ q in 𝓝 p,q∈W→q∈H.outside→q∈U):=by
  intro e w g
  let W:=interior {q:M|0<g q}
  have ep:p∈e.source:=mem_extChartAt_source p
  have w0:w p=0:=by change D.frame.symm (e p-e p)=0;rw [sub_self,map_zero]
  have wk:∀ᶠ q in 𝓝 p,ContinuousAt w q:=by
    filter_upwards [(isOpen_extChartAt_source (I:=STModel) p).mem_nhds ep] with q qm
    exact D.frame.symm.continuous.continuousAt.comp (((continuousOn_extChartAt (I:=STModel) p).continuousAt ((isOpen_extChartAt_source (I:=STModel) p).mem_nhds qm)).sub continuousAt_const)
  have wt:Tendsto w (𝓝 p) (𝓝 (0:ℝ×SpaceModel)):=w0 ▸ wk.self_of_nhds.tendsto
  have xt:Tendsto (fun q:M=>(w q).2) (𝓝 p) (𝓝 (0:SpaceModel)):=(continuous_snd.tendsto (0:ℝ×SpaceModel)).comp wt
  have tt:Tendsto (fun q:M=>(w q).1) (𝓝 p) (𝓝 (0:ℝ)):=(continuous_fst.tendsto (0:ℝ×SpaceModel)).comp wt
  have smooth:=D.both_selected_original_corner_heights_and_their_genuine_native_spatial_null_fields_are_smooth_on_a_single_shared_open_spatial_germ
  have gc:∀ᶠ q in 𝓝 p,ContinuousAt g q:=by
    filter_upwards [wk,xt.eventually smooth] with q a b
    have ca:ContinuousAt (fun x:M=>(w x).2) q:=a.snd
    have up:ContinuousAt D.upperSpatialContinuation (w q).2:=(b _ (mem_insert _ _)).1.continuousAt
    have lo:ContinuousAt D.lowerSpatialContinuation (w q).2:=(b _ (by simp)).1.continuousAt
    have uc:ContinuousAt (fun z:M=>D.upperSpatialContinuation (w z).2) q:=ContinuousAt.comp (f:=fun z:M=>(w z).2) up ca
    have lc:ContinuousAt (fun z:M=>D.lowerSpatialContinuation (w z).2) q:=ContinuousAt.comp (f:=fun z:M=>(w z).2) lo ca
    exact uc.sub lc
  have test:∀ᶠ q in 𝓝 p,q∈W↔0<g q:=by
    filter_upwards [gc] with q cont
    exact ⟨fun h=>_root_.interior_subset (s:={z:M|0<g z}) h,fun h=>mem_interior_iff_mem_nhds.mpr (cont.tendsto.eventually (Ioi_mem_nhds h))⟩
  refine ⟨W,isOpen_interior,test,?_⟩
  have bounds:=tt.eventually (isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-D.d) D.d from ⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩))
  have win:=xt.eventually D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
  filter_upwards [sr,test,bounds,win,(isOpen_extChartAt_source (I:=STModel) p).mem_nhds ep] with q real tst qt ws qm
  intro wi out
  have gp:0<D.actualContinuationGap (w q).2:=tst.mp wi
  obtain ⟨u,l,bx,_,_,_,_⟩:=D.the_genuine_positive_spatial_window_reads_both_original_sheet_heights_their_true_differentials_the_real_chart_domain_and_the_two_actual_horizon_points _ (ws.mp gp)
  have written:e p+D.frame (w q)=e q:=by
    change e p+D.frame (D.frame.symm (e q-e p))=e q
    rw [D.frame.apply_symm_apply];abel
  have back:e.symm (e p+D.frame (w q))=q:=by rw [written,e.left_inv qm]
  have inq: e.symm (e p+D.frame (w q))∈H.outside:=back.symm ▸ out
  have pair:=(D.actual (w q) ⟨qt,bx⟩).1.mp inq
  apply real.mpr
  rw [u.self_of_nhds,l.self_of_nhds]
  exact pair
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_original_positive_spatial_gap_defines_a_true_open_directional_test_near_the_corner_all_of_whose_actual_DOC_points_are_on_the_selected_exterior_side
