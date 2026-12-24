import GEODESIC_ACTUAL_METRIC_COORDINATE_ROWS_R2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Manifold
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The actual metric matrix is nonsingular throughout the actual
extended chart target. This is the determinant used by the original
Christoffel formula on this one real chart. -/
theorem actualWrittenMetric_det_ne_zero
    (g : MetricField M) (hg : LorentzSignature g) (p : M) (z : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target) :
    (coordTensor g p z).det ≠ 0 := by
  let G : Matrix Ix4 Ix4 ℝ := coordTensor g p z
  have hker (x : Ix4 → ℝ) (hx : G.mulVec x = 0) : x = 0 := by
    let v : SpaceTimeModel := WithLp.toLp 2 x
    have hv : v = 0 := actualWrittenMetric_kernel_zero g hg p z hz v hx
    exact congrArg (fun w : SpaceTimeModel => w.ofLp) hv
  have hinj : Function.Injective G.mulVec := by
    intro x y he
    have he' : G.mulVecLin x = G.mulVecLin y := he
    have hz' : G.mulVec (x-y) = 0 := by
      change G.mulVecLin (x-y) = 0
      rw [map_sub,he',sub_self]
    exact sub_eq_zero.mp (hker _ hz')
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

end EMClassification

#print axioms EMClassification.actualWrittenMetric_det_ne_zero
