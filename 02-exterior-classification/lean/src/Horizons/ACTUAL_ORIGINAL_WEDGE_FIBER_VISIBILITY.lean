import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- On a positive-gap vertical of the same original corner box, the
two endpoints are ordinary visible horizons. A single middle point in
the actual exterior and its two vertical timelike subarcs give the
correct *opposite* chronological memberships at the tips. -/
theorem ClassificationInput.original_wedge_positive_fiber_has_visible_horizons
    (H : ClassificationInput (M:=M) (S:=S)) (Φ : ℝ × SpaceModel → M)
    (lo hi : ℝ) (x : SpaceModel)
    (hMid : Φ ((lo+hi)/2,x) ∈ H.outside)
    (hPast : TimelikePiece H.g H.timeDirection (Φ (lo,x)) (Φ ((lo+hi)/2,x)))
    (hFuture : TimelikePiece H.g H.timeDirection (Φ ((lo+hi)/2,x)) (Φ (hi,x))) :
    Φ (lo,x) ∈ chronoPast H.g H.timeDirection H.saturatedEnd ∧
      Φ (hi,x) ∈ chronoFuture H.g H.timeDirection H.saturatedEnd := by
  change Φ ((lo+hi)/2,x) ∈ chronoPast H.g H.timeDirection H.saturatedEnd ∩
      chronoFuture H.g H.timeDirection H.saturatedEnd at hMid
  obtain ⟨⟨q,hq,hqChrono⟩,⟨z,hz,hzChrono⟩⟩ := hMid
  exact ⟨⟨q,hq,(Relation.TransGen.single hPast).trans hqChrono⟩,
    ⟨z,hz,hzChrono.trans (Relation.TransGen.single hFuture)⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_wedge_positive_fiber_has_visible_horizons
