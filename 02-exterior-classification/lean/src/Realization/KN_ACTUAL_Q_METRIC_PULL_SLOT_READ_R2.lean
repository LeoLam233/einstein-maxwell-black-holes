import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_DET_R3

/-! Exact physical tensor on arbitrary actual incoming tangent slots
in q=-cosθ. This identity later evaluates the polar chart Jacobian;
in particular it includes both signed root crossings. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_signed_q_metric_reads_pulled_columns
    (P:Parameters) (ε:ℝ) (x:SpaceTimeModel) (J:Matrix Ix4 Ix4 ℝ)
    (i j:Ix4) :
    let r := axisRead 1 x
    let S := 1-(axisRead 2 x)^2
    let A := radialA P r
    let σ := sigma P r S
    let V := fun k=>J 0 k-P.spin*S*J 3 k
    let W := fun k=>A*J 3 k-P.spin*J 0 k
    (J.transpose*knOriginalSignedQMetric P ε x*J) i j=
      (-radialDelta P r/σ)*V i*V j+ε*(V i*J 1 j+V j*J 1 i)+
        σ/S*J 2 i*J 2 j+S/σ*W i*W j := by
  let r := axisRead 1 x
  let S := 1-(axisRead 2 x)^2
  let C := knOriginalSignedQFrame P r S
  let K := knOriginalSignedQFrameMetric P ε r S
  let V := fun k=>J 0 k-P.spin*S*J 3 k
  let W := fun k=>radialA P r*J 3 k-P.spin*J 0 k
  let F := fun (a k:Ix4)=>![V k,J 1 k,J 2 k,W k] a
  have G : C*J=Matrix.of F := by
    ext a k
    fin_cases a <;> simp [F,C,knOriginalSignedQFrame,Matrix.mul_apply,Fin.sum_univ_four,V,W] <;> ring
  have E : J.transpose*(C.transpose*K*C)*J=(C*J).transpose*K*(C*J) := by
    rw [Matrix.transpose_mul]
    simp only [mul_assoc]
  change (J.transpose*(C.transpose*K*C)*J) i j=_
  rw [E,G]
  simp [K,knOriginalSignedQFrameMetric,F,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_q_metric_reads_pulled_columns