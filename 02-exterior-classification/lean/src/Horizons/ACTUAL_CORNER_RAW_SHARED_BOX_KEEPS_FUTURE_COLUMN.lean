import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_RAW_SHARED_BOX
import TOD6_HORIZON_ACTUAL_CORNER_SAME_GAP_JET_KEEPS_FUTURE_COLUMN
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Separate the actual geometric chart data from the choice of side
so opposite lips can use exactly one physical frame and height pair. -/
theorem ClassificationInput.original_corner_raw_shared_physical_box_keeps_future_column
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ H.HplusClosed) (hq : p ∈ H.HminusClosed) :
    ∃ B : H.OriginalCornerRawSharedBox p, FutureTimelike H.g H.timeDirection p (chartBackward p p (B.frame (1,0))) := by
  obtain ⟨F,hFuture,R,hR,d,hd,K,L,C,P,Q,J,hJ,hP,hQ,hP₀,hQ₀,hChart,hRead,hHeights,hVert,hJet⟩ :=
    H.actual_original_closed_horizons_jet_law_keeps_original_future_column hp hq
  exact ⟨⟨F,R,hR,d,hd,P,Q,hP₀,hQ₀,K,L,hP,hQ,hChart,hRead,hHeights,hVert,J,hJ,C,
    (fun x hx h => ⟨(hJet x hx h).1,(hJet x hx h).2.1,(hJet x hx h).2.2.1,
      (hJet x hx h).2.2.2.1,(hJet x hx h).2.2.2.2.2⟩),
    (fun x hx h => (hJet x hx h).2.2.2.2.1)⟩,hFuture⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_corner_raw_shared_physical_box_keeps_future_column