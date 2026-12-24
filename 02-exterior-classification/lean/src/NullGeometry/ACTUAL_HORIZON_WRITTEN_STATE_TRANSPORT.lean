import TOD6_ACTUAL_HORIZON_RETURN_ISOMETRIES

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The exact velocity identity from the two Lorentz screens is
the true relation between the original two geodesic phases. -/
theorem actual_horizon_written_state_transport (p : M) (t : ℝ)
    (ht : H.flow.eval t p ∈ (extChartAt STModel p).source)
    (u : SpaceTimeModel) :
    let e := extChartAt STModel p
    let v := fderiv ℝ (H.stationWrite t p p) (e p) u
    phaseOut p (e (H.flow.eval t p),v) = H.stationaryPhase t (phaseOut p (e p,u)) := by
  let e := extChartAt STModel p
  let z := e p
  let w := e (H.flow.eval t p)
  let D := fderiv ℝ (H.stationWrite t p p) z
  let U : GeodesicState := (z,u)
  let V : GeodesicState := (w,D u)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hzT : z ∈ e.target := e.map_source hp
  have h0 : (phaseOut p U).1 = p := e.left_inv hp
  have h1 : (phaseOut p U).1 ∈ e.source := by rw [h0]; exact hp
  have h2 : H.flow.eval t (phaseOut p U).1 ∈ e.source := by rwa [h0]
  have he : stateMap (H.stationWrite t p p) U = V := by
    apply Prod.ext
    · change e (H.flow.eval t (e.symm (e p))) = _
      rw [e.left_inv hp]
    · rfl
  have h := H.stationaryPhase_chart t p p h1 h2
  rw [phaseIn_out p (z:=U) hzT,he] at h
  exact (congrArg (phaseOut p) h).trans (phaseOut_in p h2)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_written_state_transport

