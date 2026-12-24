import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_DET_R3
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_ORIENTATION_R5
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_REGULAR_R10
import integration_tod3.StationaryActualCoordinateConnection

/-! The source and receiving q charts use exactly the same
Kerr–Newman metric. The α=dτ−aS dφ coframe slot acquires
−εΣ/Δ dr under the true signed shear; the fourth slot is unchanged. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_signed_Q_metric_is_true_BL_pull
    (P:Parameters) (ε:ℝ) (he:ε^2=1) (x:SpaceTimeModel)
    (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    actualCoordinatePull (originalKNSignedToBL P ε) (actualKNWrittenMetric P) x=
      knOriginalSignedQMetric P ε x := by
  let r := axisRead 1 x
  let S := actualKNWrittenS x
  let a := P.spin
  let A := radialA P r
  let Δ := radialDelta P r
  let σ := sigma P r S
  let C := knOriginalSignedQFrame P r S
  let K := knOriginalSignedQFrameMetric P ε r S
  let D : Matrix Ix4 Ix4 ℝ := Matrix.diagonal ![-(Δ/σ),σ/Δ,σ/S,S/σ]
  let L : Matrix Ix4 Ix4 ℝ := !![1,-ε*(σ/Δ),0,0;0,1,0,0;0,0,1,0;0,0,0,1]
  let y := originalKNSignedToBL P ε x
  let J := actualChartJacobian (originalKNSignedToBL P ε) x
  have H := kn_offshell_actual_written_exterior_positivity P x hx
  have Δ0 : Δ≠0 := H.2.2.2.1.ne'
  have σ0 : σ≠0 := H.2.2.2.2.ne'
  have Eq : A-a^2*S=σ := rfl
  have Ry : axisRead 1 y=r := (kn_actual_signed_to_BL_preserves_r_and_q P ε x).1
  have Sy : actualKNWrittenS y=S := by
    unfold actualKNWrittenS S
    rw [(kn_actual_signed_to_BL_preserves_r_and_q P ε x).2]
    rfl
  have G : actualKNWrittenMetric P y=C.transpose*D*C := by
    unfold actualKNWrittenMetric
    rw [Ry,Sy]
    rfl
  have Es : J=!![1,-ε*(A/Δ),0,0;0,1,0,0;0,0,1,0;0,-ε*(a/Δ),0,1] := by
    ext i j
    unfold J
    rw [kn_actual_signed_to_BL_chart_jacobian P ε x hx.1]
    fin_cases i <;> fin_cases j <;> simp [A,a,Δ,r]
  have Q : C*J=L*C := by
    rw [Es]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C,L,knOriginalSignedQFrame,Matrix.mul_apply,Fin.sum_univ_four,A,a]
    · field_simp [Δ0]
      unfold σ sigma
      ring
    · ring
  have P0 : L.transpose*D*L=K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L,D,K,knOriginalSignedQFrameMetric,Matrix.mul_apply,Matrix.transpose_apply,
        Matrix.diagonal_apply,Fin.sum_univ_four,Δ,σ]
    · simp [neg_div]
    · change Δ/σ*(ε*(σ/Δ))=ε
      have c : Δ/σ*(σ/Δ)=1 := by field_simp [Δ0,σ0]
      calc
        _=ε*(Δ/σ*(σ/Δ)) := by ring
        _=_ := by rw [c,mul_one]
    · change ε*(σ/Δ)*(Δ/σ)=ε
      have c : σ/Δ*(Δ/σ)=1 := by field_simp [Δ0,σ0]
      calc
        _=ε*(σ/Δ*(Δ/σ)) := by ring
        _=_ := by rw [c,mul_one]
    · change -(ε*(σ/Δ)*(Δ/σ)*(ε*(σ/Δ)))+σ/Δ=0
      have c : σ/Δ*(Δ/σ)=1 := by field_simp [Δ0,σ0]
      calc
        _= -(ε^2*(σ/Δ*(Δ/σ))*(σ/Δ))+σ/Δ := by ring
        _=_ := by rw [c,he,one_mul,one_mul,neg_add_cancel]
  change J.transpose*actualKNWrittenMetric P y*J=C.transpose*K*C
  rw [G]
  calc
    _=(C*J).transpose*D*(C*J) := by rw [Matrix.transpose_mul];simp only [mul_assoc]
    _=C.transpose*(L.transpose*D*L)*C := by rw [Q,Matrix.transpose_mul];simp only [mul_assoc]
    _=_ := by rw [P0]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_metric_is_true_BL_pull
