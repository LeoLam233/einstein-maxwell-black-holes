import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
omit [MeasurableSpace M] [BorelSpace M] in
theorem actual_lip_spatial_point_in_closure_same_physical_window
    (D : H.OriginalOneSideCornerJetBox p) (y : OriginalCornerTransversePlane D.axis)
    (hy : (y:SpaceModel) ∈ ball (0:SpaceModel) D.v)
    (hY : ((y:SpaceModel),D.lip (y:SpaceModel)) ∈ D.room) :
    D.spatialActualLip y ∈ closure D.physicalSpatialJetWindow := by
  let t₀ := D.lip (y:SpaceModel)
  let v : ℝ → SpaceModel := fun t => (y:SpaceModel)+t • D.axis
  let q : ℝ → OriginalCornerVerticalDomain := fun t => ((y:SpaceModel),t)
  have hq : ContinuousAt q t₀ := continuousAt_const.prodMk continuousAt_id
  have hv : ContinuousAt v t₀ := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hV : v t₀ = D.spatialActualLip y := add_comm _ _
  have hT : Tendsto v (𝓝[>] t₀) (𝓝 (D.spatialActualLip y)) := by
    rw [←hV]
    exact hv.tendsto.mono_left nhdsWithin_le_nhds
  have hRoom : ∀ᶠ t in 𝓝[>] t₀, q t ∈ D.room :=
    (hq.tendsto.eventually (D.room_open.mem_nhds hY)).filter_mono nhdsWithin_le_nhds
  have hTop : ∀ᶠ t in 𝓝[>] t₀, t < D.top :=
    nhdsWithin_le_nhds (Iio_mem_nhds ((D.sameSide (y:SpaceModel) (ball_subset_closedBall hy)).1.2))
  apply mem_closure_of_tendsto hT
  filter_upwards [hRoom,hTop,self_mem_nhdsWithin] with t ht hTop' ht0
  change originalCornerVerticalTrueRightInverse D.axis D.unit_axis (v t) ∈
    D.room ∩ originalWedgeEpigraph D.lip (ball (0:SpaceModel) D.v) D.top
  rw [show originalCornerVerticalTrueRightInverse D.axis D.unit_axis (v t) = q t from
    original_corner_vertical_true_right_inverse_at_original_axis_split D.axis D.unit_axis y t]
  exact ⟨ht,hy,ht0,hTop'⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_lip_spatial_point_in_closure_same_physical_window
