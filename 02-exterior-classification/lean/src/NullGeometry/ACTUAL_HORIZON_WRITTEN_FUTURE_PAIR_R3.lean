import TOD6_ACTUAL_HORIZON_RETURN_ISOMETRIES
import TOD6_HORIZON_FUTURE_GAMMA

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

/-- The true written Lorentz return preserves future alignment,
not only the unsigned Lorentz form. The two normalized axes
may differ by different positive multiples of the actual
time-direction field. -/
theorem actual_horizon_written_future_pair (p : M) (t : ℝ)
    (hChart : H.flow.eval t p ∈ (extChartAt STModel p).source)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let e := extChartAt STModel p
    let y := H.flow.eval t p
    let u := a • chartForward p p (H.timeDirection p)
    let v := b • chartForward p y (H.timeDirection y)
    let D := fderiv ℝ (H.stationWrite t p p) (e p)
    chartB (coordTensor H.g p) (e y) v (D u) < 0 := by
  dsimp only
  let e := extChartAt STModel p
  let y := H.flow.eval t p
  let u := a • chartForward p p (H.timeDirection p)
  let v := b • chartForward p y (H.timeDirection y)
  let W := H.stationWrite t p p
  let D := fderiv ℝ W (e p)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hu0 : phaseIn p (p,a • H.timeDirection p) = (e p,u) := by
    apply Prod.ext
    · rfl
    · change chartForward p p (a • H.timeDirection p) = _
      rw [map_smul]
  have hPhase : phaseOut p (e y,D u) = H.stationaryPhase t (p,a • H.timeDirection p) := by
    have h := H.stationaryPhase_chart t p p
      (z:=(p,a • H.timeDirection p)) hp hChart
    rw [hu0] at h
    have hState : stateMap W (e p,u) = (e y,D u) := by
      apply Prod.ext
      · change e (H.flow.eval t (e.symm (e p))) = _
        rw [e.left_inv hp]
      · rfl
    rw [hState] at h
    exact (congrArg (phaseOut p) h).trans (phaseOut_in p hChart)
  have hTime : FutureTimelike H.g H.timeDirection p (a • H.timeDirection p) := by
    have hT := H.timelike_direction p
    constructor
    · simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg ha hT)
    · simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_neg_of_pos_of_neg ha hT
  have hF := H.stationary_futureTimelike t p (a • H.timeDirection p) hTime
  have hP : FutureTimelike H.g H.timeDirection (phaseOut p (e y,D u)).1
      (phaseOut p (e y,D u)).2 := hPhase.symm ▸ hF
  have hV : mfderiv STModel STModel e.symm (e y) v = b • H.timeDirection y := by
    change chartBackward p y (b • chartForward p y (H.timeDirection y)) = _
    rw [map_smul,chartBackward_forward p y hChart]
  rw [chartB_symm H.g H.lorentz p (e y),chartB_physical,hV,e.left_inv hChart]
  rw [map_smul,smul_eq_mul]
  have hS := hP.2
  change H.g (e.symm (e y)) (mfderiv STModel STModel e.symm (e y) (D u))
    (H.timeDirection (e.symm (e y))) < 0 at hS
  rw [e.left_inv hChart] at hS
  exact mul_neg_of_pos_of_neg hb hS

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_written_future_pair

