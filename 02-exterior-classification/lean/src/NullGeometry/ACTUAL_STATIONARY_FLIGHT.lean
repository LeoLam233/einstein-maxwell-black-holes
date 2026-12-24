import RAY_ACTUAL_FLIGHT_R2
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2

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
variable (H : ClassificationInput (M:=M) (S:=S))

def stationaryPhase (t : ℝ) (z : M × SpaceTimeModel) : M × SpaceTimeModel :=
  (H.flow.eval t z.1,H.framePush t z.1 z.2)

theorem stationaryPhase_chart (t : ℝ) (p q : M) {z : M × SpaceTimeModel}
    (hp : z.1 ∈ (extChartAt STModel p).source)
    (hq : (H.flow.eval t z.1) ∈ (extChartAt STModel q).source) :
    stateMap (H.stationWrite t p q) (phaseIn p z) = phaseIn q (H.stationaryPhase t z) := by
  let e := extChartAt STModel p
  have hqx : H.flow.eval t (e.symm (e z.1)) ∈ (extChartAt STModel q).source := by
    rw [e.left_inv hp]
    exact hq
  apply Prod.ext
  · change extChartAt STModel q (H.flow.eval t (e.symm (e z.1))) =
      extChartAt STModel q (H.flow.eval t z.1)
    rw [e.left_inv hp]
  · change fderiv ℝ (H.stationWrite t p q) (e z.1) (chartForward p z.1 z.2) =
      chartForward q (H.flow.eval t z.1) (H.framePush t z.1 z.2)
    rw [H.stationWrite_derivative t p q (e.map_source hp) hqx,e.left_inv hp]
    exact congrArg (fun k => chartForward q (H.flow.eval t z.1) (H.framePush t z.1 k))
      (chartBackward_forward p z.1 hp z.2)

/-- The original stationary isometry pushes any true original
geodesic germ to a true germ; no common chart for the entire
trajectory, or convex-overlap assumption, is imposed. -/
theorem stationaryPhase_geoAt (t : ℝ) {c : ℝ → M × SpaceTimeModel} {s : ℝ}
    (hc : H.GeoAt c s) : H.GeoAt (H.stationaryPhase t ∘ c) s := by
  refine ⟨?_,?_⟩
  · change ContinuousAt (H.flow.eval t ∘ (Prod.fst ∘ c)) s
    exact (H.metric_stationary t).1.continuous.continuousAt.comp hc.cont
  · intro q hq
    let p := (c s).1
    let e := extChartAt STModel p
    let u := phaseIn p (c s)
    let F := H.stationWrite t p q
    have hp : (c s).1 ∈ e.source := mem_extChartAt_source p
    have hx : u.1 ∈ e.target := e.map_source hp
    have hqy : H.flow.eval t (e.symm u.1) ∈ (extChartAt STModel q).source := by
      change H.flow.eval t (e.symm (e (c s).1)) ∈ _
      rw [e.left_inv hp]
      exact hq
    have he := H.stationaryPhase_chart t p q hp hq
    have hy : ContDiffAt ℝ (1+1) F u.1 := (H.stationWrite_isometry t p q hx hqy).smooth
    have hSpray := (H.stationWrite_connection_at t p q hx hqy).spray (z:=u)
    change HasDerivAt (phaseIn q ∘ (H.stationaryPhase t ∘ c))
      (geodesicField (coordTensor H.g q) (phaseIn q (H.stationaryPhase t (c s)))) s
    rw [← he,← hSpray]
    apply (stateMap_jet hy (hc.read p hp) rfl).congr_of_eventuallyEq
    have hC : ContinuousAt (fun r => H.flow.eval t (c r).1) s :=
      (H.metric_stationary t).1.continuous.continuousAt.comp hc.cont
    filter_upwards [hc.cont.eventually ((isOpen_extChartAt_source p).eventually_mem hp),
      hC.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with r hr ht
    exact (H.stationaryPhase_chart t p q hr ht).symm

theorem stationaryPhase_flight (t : ℝ) {s : ℝ} {u v : M × SpaceTimeModel}
    (h : H.Flight s u v) :
    H.Flight s (H.stationaryPhase t u) (H.stationaryPhase t v) := by
  obtain ⟨hs,c,h₀,h₁,hc⟩ := h
  refine ⟨hs,H.stationaryPhase t ∘ c,?_,?_,fun r hr => H.stationaryPhase_geoAt t (hc r hr)⟩
  · exact congrArg (H.stationaryPhase t) h₀
  · exact congrArg (H.stationaryPhase t) h₁

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.stationaryPhase_chart
#print axioms EMClassification.ClassificationInput.stationaryPhase_geoAt
#print axioms EMClassification.ClassificationInput.stationaryPhase_flight
