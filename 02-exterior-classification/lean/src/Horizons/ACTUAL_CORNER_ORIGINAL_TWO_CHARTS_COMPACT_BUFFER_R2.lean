import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TWO_CHARTS_PERSIST_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_QUADRANT_PHYSICAL_BUFFER_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

theorem original_corner_actual_two_sided_projection_has_physical_compact_buffer
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame)
    (he : D.axis = -U.axis) (hp : D.bPlus = U.bPlus) (hm : D.bMinus = U.bMinus)
    (hn : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
      fderiv ℝ (U.bPlus-U.bMinus) x U.axis ≠ 0) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' W ⊆ K := by
  obtain ⟨e,f,W,hWo,hWp,heW,hfW,_,_,hDis,hUnion,hE,hF'⟩ :=
    U.original_corner_two_actual_opposite_quadrants_persist_on_common_window D hF he hp hm hn
  exact original_actual_persistent_quadrants_produce_physical_buffer
    H.outside W hWo p hWp e f heW hfW hDis hUnion hE hF'

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_actual_two_sided_projection_has_physical_compact_buffer