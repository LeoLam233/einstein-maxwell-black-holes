import integration_tod3.StationaryRankMetric
import Mathlib.Tactic.NoncommRing

/-! Inverse of exactly the rank-one deformed metric, not an
independent rational coefficient assumption. All U(1) and gauge
information is left in A and its actual polynomial inverse B. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

theorem actual_rank_metric_inverse_explicit (g : R4) (T w : V4) (D : ℝ)
    (D0 : D≠0) (g0 : IsUnit g.det) (hW : (∑ i,T i*w i)=1-D) :
    (actualRankMetric g T w D)⁻¹ =
      D⁻¹ • (actualRankB T w*g⁻¹*(actualRankB T w).transpose) := by
  let A := actualRankA T w D
  let B := actualRankB T w
  have AB : A*B=1 := actual_rank_right_inverse T w D D0 hW
  have BA : B*A=1 := actual_rank_left_inverse T w D D0 hW
  have AtBt : A.transpose*B.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose BA
  have Hg : g*g⁻¹=1 := Matrix.mul_nonsing_inv _ g0
  apply Matrix.inv_eq_right_inv
  change (D • (A.transpose*g*A))*(D⁻¹ • (B*g⁻¹*B.transpose))=1
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ D0,one_smul]
  calc
    _ = A.transpose*g*(A*B)*g⁻¹*B.transpose := by noncomm_ring
    _ = _ := by rw [AB,mul_one,mul_assoc A.transpose g g⁻¹,Hg,mul_one,AtBt]

#print axioms actual_rank_metric_inverse_explicit
end
end EMClassification.Tod3.StationaryTransform

