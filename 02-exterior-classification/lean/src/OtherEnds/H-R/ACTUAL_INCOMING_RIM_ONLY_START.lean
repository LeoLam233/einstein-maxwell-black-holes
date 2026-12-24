import RAY_ACTUAL_ATTAIN_AND_CROSS_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) (o : H.outside)

/-- Initial same-sphere section at arbitrary real time cannot be
recrossed by an attaining incoming branch, even when the far return
point is stationary spacelike. The proof uses timelikeness only on
the actual selected sphere orbit. -/
theorem other_end_actual_incoming_attainer_rim_only_at_start
    (J : ActualEndUnitSphere → actualPathClassCover o)
    (hJ : ∀ u, actualPathClassProjection o (J u) ∈ H.cutInExterior)
    (hTail : ∀ u, (H.coverPoint o (J u)) ∈ endTail H.selectedEnd.ι H.R)
    (u₀ : ActualEndUnitSphere) (s : ℝ) (q : actualPathClassCover o)
    (hAch : ∀ u, ¬ H.coverStrict o (H.actualCoverOrbitEval o s (J u)) q)
    (u : ActualEndUnitSphere) (t : ℝ)
    (h1 : H.coverReach o (H.actualCoverOrbitEval o s (J u₀)) (H.actualCoverOrbitEval o t (J u)))
    (h2 : H.coverReach o (H.actualCoverOrbitEval o t (J u)) q) :
    t = s ∧ H.actualCoverOrbitEval o t (J u) = H.actualCoverOrbitEval o s (J u₀) := by
  rcases H.actualCover_cut_time o (hJ u₀) (hJ u) (hTail u) s t h1 with h | ⟨h,he⟩
  · have hc := H.actualCover_line_strict o (J u) (hTail u) h
    exact False.elim (hAch u ((H.actualCover_pushup o h2).1 _ hc))
  · subst t
    exact ⟨rfl,congrArg (H.actualCoverOrbitEval o s) he.symm⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_incoming_attainer_rim_only_at_start