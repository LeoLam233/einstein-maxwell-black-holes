import TOD6_HORIZON_ACTUAL_CORNER_OPPOSITE_WRITTEN_SAME_POINT_INVERSE_R9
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
theorem original_corner_same_physical_point_has_exact_opposite_axis_coordinates
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame) (he : D.axis = -U.axis)
    (q : M) (hq : q ∈ U.sameBoxOriginalWrittenToPhysical.target) :
    let w := U.sameBoxOriginalWrittenToPhysical.symm q
    let z := D.sameBoxOriginalWrittenToPhysical.symm q
    (z.1.1:SpaceModel) = (w.1.1:SpaceModel) ∧ z.1.2 = -w.1.2 ∧ z.2 = w.2 := by
  dsimp only
  rw [U.original_corner_same_physical_point_has_reflected_written_coordinates D hF he q hq]
  refine ⟨?_,rfl,rfl⟩
  exact original_corner_opposite_transverse_same_vector U.axis D.axis he
    (U.sameBoxOriginalWrittenToPhysical.symm q).1.1

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_same_physical_point_has_exact_opposite_axis_coordinates