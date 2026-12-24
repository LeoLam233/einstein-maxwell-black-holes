import GEODESIC_ACTUAL_NORMAL_STATION
import TOD6_HORIZON_GENERATOR_ACTUAL_NULL_SPACELIKE_DERIVATIVE_R3
import GEODESIC_ACTUAL_CHART_CONE_R2
import DOC_ACTUAL_CUT_PROJECTION_TRANSVERSE_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The transverse first variation is paid by the same original cut
derivative and the same written metric appearing in the normal box. -/
theorem ClassificationInput.actual_cut_null_covector_has_transverse_tangent
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : S)
    (hx : H.cut.inclusion x ∈ (extChartAt STModel p).source)
    (k : SpaceTimeModel) (hk : k ≠ 0)
    (hk₀ : chartB (coordTensor H.g p) (extChartAt STModel p (H.cut.inclusion x)) k k = 0) :
    ∃ v : TangentSpace CutModel x,
      chartB (coordTensor H.g p) (extChartAt STModel p (H.cut.inclusion x)) k
        (chartForward p (H.cut.inclusion x) (mfderiv CutModel STModel H.cut.inclusion x v)) ≠ 0 := by
  let e := extChartAt STModel p
  let y := H.cut.inclusion x
  let z := e y
  let P := mfderiv CutModel STModel H.cut.inclusion x
  let J : SpaceModel →L[ℝ] SpaceTimeModel := (mfderiv STModel STModel e y).comp P
  let B := chartB (coordTensor H.g p) z
  let V := writtenTime H.timeDirection p
  have hz : z ∈ e.target := e.map_source hx
  have hC := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p (Subset.refl e.target)
  have hN : B k (V z) ≠ 0 := hC.pair_ne_zero hz hk hk₀.le (hC.time z hz)
  have hJ (v : SpaceModel) (hv : v ≠ 0) : 0 < B (J v) (J v) := by
    have hEq : J v = chartForward p y (P v) := rfl
    rw [hEq]
    change 0 < chartB (coordTensor H.g p) (extChartAt STModel p y) (chartForward p y (P v)) (chartForward p y (P v))
    rw [chartB_read_at_source H.g p y hx,chartBackward_forward p y hx]
    exact H.cut.spacelike x v hv
  exact horizon_null_covector_nonzero_on_actual_spacelike_derivative B J k (V z) hk hk₀ hN hJ

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_null_covector_has_transverse_tangent
