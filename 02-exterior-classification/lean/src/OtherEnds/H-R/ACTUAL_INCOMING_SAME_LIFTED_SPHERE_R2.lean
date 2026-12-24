import RAY_ACTUAL_ATTAIN_AND_CROSS_R2
import TOD6_OTHER_END_ACTUAL_BACKWARD_ARRIVAL_CORE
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

/-- Produce the whole physical lifted comparison sphere through the
same attained incoming endpoint. The lift at each label uses the
actual original stationary translation, not an arbitrary point later
identified with the original leg. -/
theorem other_end_actual_incoming_attainer_has_same_lifted_original_sphere
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (B : Set H.outside) (hB : IsCompact B) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (hSphere : B = range (H.actualSphereChart hR))
    (p : H.outside) {o : H.outside} {a q : actualPathClassCover o}
    (u₀ : ActualEndUnitSphere)
    (ha : actualPathClassProjection o a =
      H.sphereAt hR (-(H.otherEndActualBackwardArrival B p)) u₀)
    (hq : H.coverPoint o q = p.val) :
    ∃ J : ActualEndUnitSphere → actualPathClassCover o,
      Continuous J ∧ actualPathClassProjection o ∘ J = H.actualSphereChart hR ∧
      H.actualCoverOrbitEval o (-(H.otherEndActualBackwardArrival B p)) (J u₀) = a ∧
      ∀ u, ¬ H.coverStrict o
        (H.actualCoverOrbitEval o (-(H.otherEndActualBackwardArrival B p)) (J u)) q := by
  let s := -(H.otherEndActualBackwardArrival B p)
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let a₀ := H.actualCoverOrbitEval o (-s) a
  have ha₀ : actualPathClassProjection o a₀ = H.actualSphereChart hR u₀ := by
    dsimp only [a₀]
    rw [H.actualCoverOrbitEval_projection,ha]
    apply Subtype.ext
    change H.flow.eval (-s) (H.flow.eval s (H.actualSphereChart hR u₀).val) =
      (H.actualSphereChart hR u₀).val
    rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  obtain ⟨J,hJ,_,_⟩ := H.actualSphere_lifts o hR u₀
  let i := (⟨a₀,ha₀⟩ : {z : actualPathClassCover o // actualPathClassProjection o z = H.actualSphereChart hR u₀})
  have hMem : ∀ u, H.actualSphereChart hR u ∈ B :=
    fun u => hSphere.symm ▸ mem_range_self u
  have hBwd := (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).2
    (H.otherEndActualBackwardArrival B p) p
  refine ⟨J i,(hJ i).1,(hJ i).2.1,?_,?_⟩
  · rw [(hJ i).2.2.1]
    change H.actualCoverOrbitEval o s (H.actualCoverOrbitEval o (-s) a) = a
    rw [←H.actualCoverOrbitEval_add,add_neg_cancel,H.actualCoverOrbitEval_zero]
  · intro u h
    have h' := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
      (actualPathClassProjection o) h
    have ht : actualPathClassProjection o (H.actualCoverOrbitEval o s (J i u)) =
        H.sphereAt hR s u := by
      rw [H.actualCoverOrbitEval_projection]
      exact congrArg (fun z => H.actualCoverOrbitClock z s) (congrFun (hJ i).2.1 u)
    change Chronological H.g H.timeDirection
      (actualPathClassProjection o (H.actualCoverOrbitEval o s (J i u))).val (H.coverPoint o q) at h'
    rw [ht,hq] at h'
    exact (lt_irrefl (H.otherEndActualBackwardArrival B p))
      (hBwd.1.mpr ⟨_,hMem u,h'⟩)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_incoming_attainer_has_same_lifted_original_sphere