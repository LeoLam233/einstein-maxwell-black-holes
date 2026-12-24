import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SIGN_CYLINDER_R7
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
    [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p):
    ∀ᶠ x in 𝓝 (0:SpaceModel),0<D.actualContinuationGap x ↔ x∈D.physicalSpatialJetWindow:=by
  let V:=OriginalCornerTransversePlane D.axis
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let R:=originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  obtain ⟨v,hv,c,hc,cyl⟩:=D.same_box_continued_gap_has_original_side_sign_on_common_cylinder
  have st:Tendsto T.symm (𝓝 (0:SpaceModel)) (𝓝 (0:V×ℝ)):=by simpa only [map_zero] using T.symm.continuous.tendsto (0:SpaceModel)
  have ft:Tendsto (fun x:SpaceModel=>(T.symm x).1) (𝓝 0) (𝓝 (0:V)):= (continuous_fst.tendsto (0:V×ℝ)).comp st
  have tt:Tendsto (fun x:SpaceModel=>(T.symm x).2) (𝓝 0) (𝓝 (0:ℝ)):= (continuous_snd.tendsto (0:V×ℝ)).comp st
  have atR:Tendsto R (𝓝 (0:SpaceModel)) (𝓝 0):=by simpa only [map_zero] using R.continuous.tendsto (0:SpaceModel)
  have cap:Tendsto (fun x:SpaceModel=>((T.symm x).1:SpaceModel)) (𝓝 0) (𝓝 0):=by
    have u:Tendsto V.subtypeL (𝓝 (0:V)) (𝓝 (0:SpaceModel)):=by simpa only [map_zero] using V.subtypeL.continuous.tendsto (0:V)
    exact u.comp ft
  have near:∀ᶠ x in 𝓝 (0:SpaceModel),(T.symm x).2∈Ioo (-c) c:=tt.eventually (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hc,hc⟩)
  filter_upwards [ft.eventually (ball_mem_nhds (0:V) hv),near,cap.eventually (ball_mem_nhds 0 D.v_pos),tt.eventually (Iio_mem_nhds D.top_pos),atR.eventually (D.room_open.mem_nhds D.room0)] with x ysmall tsmall rawsmall top room
  let y:V:=(T.symm x).1
  let t:ℝ:=(T.symm x).2
  have write:((y:SpaceModel)+t • D.axis)=x:=T.apply_symm_apply x
  have sign:0<D.actualContinuationGap x ↔ D.lip (y:SpaceModel)<t:=by
    have eq:0<D.actualContinuationGap ((y:SpaceModel)+t • D.axis) ↔ D.lip (y:SpaceModel)<t:=(cyl y ysmall t tsmall).1
    rwa [write] at eq
  have read:R x=((y:SpaceModel),t):=rfl
  change 0<D.actualContinuationGap x ↔ R x∈D.room∩originalWedgeEpigraph D.lip (ball (0:SpaceModel) D.v) D.top
  constructor
  · intro good
    refine ⟨room,?_⟩
    rw [read]
    exact ⟨rawsmall,sign.mp good,top⟩
  · intro good
    have b:=good.2
    rw [read] at b
    exact sign.mpr b.2.1
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
