import TOD6_OTHER_END_ACTUAL_NATIVE_PLANE_MIN_PAYS_SWEEP_PATCH_R5
import TOD6_OTHER_END_ACTUAL_RETURN_MIN_FROM_ONE_LOCAL_SWEEP_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}

/-- An attained minimum on the original plane is impossible when its
native stationary sweep is spacelike and the point is off the comparison tube. -/
theorem other_end_actual_spacelike_native_plane_no_return_minimum
    (o : H.outside) (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ p : H.outside) (hp : p ∈ H.cutComponent x₀)
    (u : SpaceModel) (hu : E.R₀ < ‖u‖) (he : E.ι u = p.val)
    (P : SpaceModel →L[ℝ] ℝ) (hP : P ≠ 0)
    (x : SpaceModel) (hx : H.R < ‖x‖) {r : ℝ} (hr : H.R < r)
    (B : Set H.outside) (hB : IsCompact B) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (hSphere : B = range (H.actualSphereChart hr)) (hGood : H.GoodSphere r)
    (hTube : IsClosed (H.closedTube r))
    (hFuture : p.val ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) (hExt : p ∉ H.closedTube r)
    (hMin : ∀ q ∈ {d : H.outside | d ∈ H.cutComponent x₀ ∧
      ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = d.val ∧ P y = P u},
        H.otherEndActualForwardArrival B p + H.otherEndActualBackwardArrival B p ≤
        H.otherEndActualForwardArrival B q + H.otherEndActualBackwardArrival B q)
    (hPos :
      let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p
        (z.1, extChartAt STModel p.val (E.ι (u+z.2.val)))
      ∀ w ≠ 0, 0 < H.g p.val (fderiv ℝ Q (0,0) w) (fderiv ℝ Q (0,0) w)) : False := by
  apply H.other_end_actual_return_minimum_from_local_sweep_with_attaining_buffers o
    x hx hr B hB hne hTail hSphere hGood hTube _ p hFuture hExt hMin
  intro a q b hq L R hL hR A₀ A₁ hA₀ hA₁ h0 h1
  exact other_end_actual_native_plane_min_produces_marked_patch E x₀ p hp u hu he P hP
    x hx B hB hne hTail hMin hPos hq L R hL hR A₀ A₁ hA₀ hA₁ h0 h1

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_spacelike_native_plane_no_return_minimum
