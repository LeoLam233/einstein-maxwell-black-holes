import TOD6_OTHER_END_ACTUAL_FORWARD_RETURN_ORIGINAL_SPHERE_RAY
import TOD6_OTHER_END_ACTUAL_INCOMING_SAME_LIFTED_SPHERE_R2
import TOD6_OTHER_END_ACTUAL_NULL_CHAIN_REFINES_SEPARATE_FIRST_LAST_R2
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

/-- Anchor the attaining incoming chain exactly at the start of the
true forward comparison-sphere ray. Both native half-chains now
meet at a single chosen cover point, not at independent lifts. -/
theorem other_end_actual_incoming_null_chain_at_forward_original_ray_start
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (B : Set H.outside) (hBc : IsCompact B)
    (hB : B = range (H.actualSphereChart hR)) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (p o : H.outside) (hFuture : p.val ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hExt : p ∉ H.closedTube R) :
    ∃ E : H.ActualSphereRay o hR, ∃ a : actualPathClassCover o, ∃ u : ActualEndUnitSphere,
      H.coverPoint o E.start = p.val ∧ E.time = H.otherEndActualForwardArrival B p ∧
      actualPathClassProjection o a = H.sphereAt hR (-(H.otherEndActualBackwardArrival B p)) u ∧
      H.nullChain o a E.start ∧ a ≠ E.start ∧ ¬ H.coverStrict o a E.start := by
  obtain ⟨E,hEp,hEt⟩ := H.other_end_actual_forward_return_has_original_sphere_ray
    x hx hR B hB hne hTail p o hFuture hExt
  let s := H.otherEndActualBackwardArrival B p
  have hBack := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hBc hne hTail).2 s p
  obtain ⟨A,hA,hj⟩ := hBack.2.mp (show H.otherEndActualBackwardArrival B p ≤ s from le_rfl)
  have hPr : actualPathClassProjection o E.start = p := Subtype.ext hEp
  obtain ⟨a,ha,hReach⟩ := H.actualCover_lift_reach_back o hj E.start hPr
  rw [hB] at hA
  obtain ⟨u,rfl⟩ := hA
  have hNo (h : H.coverStrict o a E.start) : False := by
    have hh := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
      (actualPathClassProjection o) h
    rw [ha,hPr] at hh
    exact (lt_irrefl s) (hBack.1.mpr ⟨_,hB.symm ▸ mem_range_self u,hh⟩)
  have haNe : a ≠ E.start := by
    intro he
    apply hExt
    rw [←hPr,←he,ha]
    exact ⟨(-s,H.sphereLabel hR u),(H.actualSphereRadius_eq hR u).symm.le,rfl⟩
  exact ⟨E,a,u,hEp,hEt,ha,nullChain_of_achronal (H.normalChain_reach o hReach) hNo,haNe,hNo⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_incoming_null_chain_at_forward_original_ray_start