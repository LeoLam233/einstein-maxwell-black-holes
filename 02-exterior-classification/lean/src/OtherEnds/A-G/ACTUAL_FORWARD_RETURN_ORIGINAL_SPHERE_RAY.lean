import TOD6_OTHER_END_ACTUAL_FORWARD_RETURN_SPHERE_FRONTIER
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

/-- The attained actual threshold uses the existing genuine ray sheet,
so its terminal normal, inward-side exclusion and outgoing radial sign
are available from the same original sphere rather than separately
postulated endpoint estimates. -/
theorem other_end_actual_forward_return_has_original_sphere_ray
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (B : Set H.outside) (hB : B = range (H.actualSphereChart hR)) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (p o : H.outside) (hFuture : p.val ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hExt : p ∉ H.closedTube R) :
    ∃ E : H.ActualSphereRay o hR, H.coverPoint o E.start = p.val ∧
      E.time = H.otherEndActualForwardArrival B p := by
  have hFront := H.other_end_actual_forward_return_is_original_sphere_frontier
    x hx hR B hB hne hTail p
  exact H.actualSphereRay_exists o ⟨⟨hFuture,fun h => hExt (by
    obtain ⟨q,hq,he⟩ := h
    have hqp : q = p := Subtype.ext he
    exact hqp ▸ hq)⟩,hFront⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_forward_return_has_original_sphere_ray