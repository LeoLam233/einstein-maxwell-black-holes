import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ORIGINAL_PHYSICAL_HOMEOMORPH_R6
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
theorem original_corner_same_box_written_inverse_tendsto_zero
    (D : H.OriginalOneSideCornerJetBox p) :
    Tendsto D.sameBoxOriginalWrittenToPhysical.symm (𝓝 p) (𝓝 0) := by
  let P := D.sameBoxOriginalWrittenToPhysical
  have h : 0 ∈ P.source ∧ P 0 = p := D.same_box_original_written_to_physical_zero
  have hp : p ∈ P.target := Eq.mp (congrArg (fun q : M => q ∈ P.target) h.2) (P.map_source h.1)
  have h0 : P.symm p = 0 :=
    (congrArg (fun q : M => P.symm q) h.2.symm).trans (P.left_inv h.1)
  have hC := P.symm.continuousOn.continuousAt (P.open_target.mem_nhds hp)
  change Tendsto P.symm (𝓝 p) (𝓝 0)
  change Tendsto P.symm (𝓝 p) (𝓝 (P.symm p)) at hC
  rwa [h0] at hC

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_same_box_written_inverse_tendsto_zero