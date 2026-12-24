import TOD6_HORIZON_ACTUAL_CORNER_OPPOSITE_WRITTEN_SAME_AMBIENT_FRAME_R9
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem original_corner_opposite_written_frame_maps_same_physical_source
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame) (he : D.axis = -U.axis)
    (w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ)
    (hw : w ∈ U.sameBoxOriginalWrittenToPhysical.source) :
    U.originalCornerOppositeWrittenFrame D he w ∈ D.sameBoxOriginalWrittenToPhysical.source := by
  change w ∈ univ ∧ extChartAt STModel p p+U.sameBoxOriginalSpatialTimeFrame w ∈
    (chartAt SpaceTimeModel p).target at hw
  change U.originalCornerOppositeWrittenFrame D he w ∈ univ ∧
    extChartAt STModel p p+D.sameBoxOriginalSpatialTimeFrame (U.originalCornerOppositeWrittenFrame D he w) ∈
      (chartAt SpaceTimeModel p).target
  rw [U.original_corner_opposite_written_frame_reads_same_ambient D hF he]
  exact ⟨mem_univ _,hw.2⟩

omit [MeasurableSpace M] [BorelSpace M] in
theorem original_corner_same_physical_point_has_reflected_written_coordinates
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame) (he : D.axis = -U.axis)
    (q : M) (hq : q ∈ U.sameBoxOriginalWrittenToPhysical.target) :
    D.sameBoxOriginalWrittenToPhysical.symm q =
      U.originalCornerOppositeWrittenFrame D he (U.sameBoxOriginalWrittenToPhysical.symm q) := by
  let w := U.sameBoxOriginalWrittenToPhysical.symm q
  have hw : w ∈ U.sameBoxOriginalWrittenToPhysical.source := U.sameBoxOriginalWrittenToPhysical.symm.map_source hq
  have hw' := U.original_corner_opposite_written_frame_maps_same_physical_source D hF he w hw
  have h := D.sameBoxOriginalWrittenToPhysical.left_inv hw'
  rw [U.original_corner_opposite_written_frame_reads_same_physical_point D hF he,
    show U.sameBoxOriginalWrittenToPhysical w = q from U.sameBoxOriginalWrittenToPhysical.right_inv hq] at h
  exact h

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_opposite_written_frame_maps_same_physical_source
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_same_physical_point_has_reflected_written_coordinates
