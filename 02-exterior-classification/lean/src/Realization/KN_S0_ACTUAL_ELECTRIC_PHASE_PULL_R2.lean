import TOD2_REALIZATION_KN_S0_ACTUAL_RANK_METRIC_POINT_PULL_R4

/-! The s=0 actual electric rank pull uses the same time-azimuth
map as the metric. The electric radial area receives one, not two,
copies of Σ, exactly compensated by D. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

theorem kn_sZero_actual_electric_phase_point_pull
    (A a s sig:ℝ) (h:sig≠0) (S:sig=A-a^2*s) :
    let N := knOrientedPhaseCoframe A a s
    let T := actualRankA stationTime (knSeedRankOnePrimitive a s sig) sig⁻¹
    let J := knSeedCorotatingJacobian a
    sig⁻¹ • (T.transpose*(N.transpose*actualKNSeedElectricTwo*N)*T)=
      J.transpose*actualKNSeedElectricTwo*J := by
  let N := knOrientedPhaseCoframe A a s
  let T := actualRankA stationTime (knSeedRankOnePrimitive a s sig) sig⁻¹
  let J := knSeedCorotatingJacobian a
  let C : Mat := Matrix.diagonal ![sig,1,1,sig]
  let E := actualKNSeedElectricTwo
  have read : N*T=C*J := kn_sZero_true_rank_one_phase_coframe A a s sig S h
  have C₀ : sig⁻¹ • (C.transpose*E*C)=E := by
    unfold C
    rw [Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [E,actualKNSeedElectricTwo,h]
  change sig⁻¹ • (T.transpose*(N.transpose*E*N)*T)=J.transpose*E*J
  calc
    _=sig⁻¹ • ((N*T).transpose*E*(N*T)) := by rw [Matrix.transpose_mul]; congr 1; noncomm_ring
    _=sig⁻¹ • ((C*J).transpose*E*(C*J)) := by rw [read]
    _=J.transpose*(sig⁻¹ • (C.transpose*E*C))*J := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      noncomm_ring
    _=_ := by rw [C₀]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_electric_phase_point_pull
