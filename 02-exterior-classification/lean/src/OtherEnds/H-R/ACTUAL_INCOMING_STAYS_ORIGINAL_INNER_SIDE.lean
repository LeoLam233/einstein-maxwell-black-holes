import TOD6_OTHER_END_ACTUAL_INCOMING_RIM_ONLY_START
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
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside} {R : ℝ} {hR : H.R < R}

/-- The same incoming branch stays on the inner side of the actual
sphere after its start. The fixed physical cut point is outside the
tube. All components use the same original tail marking. -/
theorem other_end_actual_incoming_attainer_stays_inside_marked_rim
    {J : ActualEndUnitSphere → actualPathClassCover o}
    (D : H.TailSheet o hR J) (hc : IsClosed (H.closedTube R))
    (hJ : ∀ u, actualPathClassProjection o (J u) ∈ H.cutInExterior)
    (hTail : ∀ u, (H.coverPoint o (J u)) ∈ endTail H.selectedEnd.ι H.R)
    (u₀ : ActualEndUnitSphere) (s : ℝ) (q : actualPathClassCover o)
    (hq : actualPathClassProjection o q ∉ H.closedTube R)
    (hAch : ∀ u, ¬ H.coverStrict o (H.actualCoverOrbitEval o s (J u)) q)
    (y : actualPathClassCover o) (hne : y ≠ H.actualCoverOrbitEval o s (J u₀))
    (h1 : H.coverReach o (H.actualCoverOrbitEval o s (J u₀)) y)
    (h2 : H.coverReach o y q) : y ∉ D.openSide := by
  intro hy
  have hNo : q ∉ D.closedSide := by
    rintro ⟨w,hw,rfl⟩
    apply hq
    exact ⟨w,hw,(congrFun D.proj w).symm⟩
  obtain ⟨K,hK,hyK,hqK,hKj⟩ := H.coverReach_bridge o h2
  obtain ⟨z,hz,ht,hu⟩ := actual_closed_barrier hK (D.closed hc) D.opened D.side_sub
    ⟨y,hyK,hy⟩ ⟨q,hqK,hNo⟩
  obtain ⟨t,u,rfl⟩ := D.rim z ht hu
  obtain ⟨ha,hb⟩ := hKj _ hz
  have he := (H.other_end_actual_incoming_attainer_rim_only_at_start o J hJ hTail u₀ s q hAch u t
    (Relation.ReflTransGen.trans h1 ha) hb).2
  rw [he] at ha
  exact hne (H.coverReach_antisymm o ha h1)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_incoming_attainer_stays_inside_marked_rim