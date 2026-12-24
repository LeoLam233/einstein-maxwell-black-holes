import integration_tod3.StationaryActualReverseElectrovac

/-! At the C30R auxiliary endpoint s=cos t=0, the rotated
first physical field genuinely vanishes. The second physical
field receives exactly |U|² after pulling the seed wedge pair
whose original coefficient is U². No Einstein hypothesis. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform
noncomputable section
set_option autoImplicit false

theorem kn_sZero_actual_angle_uses_U (U:ℂ) :
    chiAngle U (Real.pi/2)=U := by
  simp [chiAngle,cosAngle,Real.cos_pi_div_two,denominator]

theorem kn_sZero_actual_operands_reduce_to_second
    (U B:ℂ) (P:Two) (hu:U≠0) :
    writtenAngleZFirst U (B*U) (scaleForm B P) (scaleForm (-2) P) (Real.pi/2)=0 ∧
    ∀ i j,writtenAngleZSecond U (scaleForm (-2) P) (Real.pi/2) i j=P i j/U := by
  have q : cosAngle (Real.pi/2)=0 := by simp [cosAngle,Real.cos_pi_div_two]
  have v : sinAngle (Real.pi/2)=1 := by simp [sinAngle,Real.sin_pi_div_two]
  have C : denominator U 0=U := by simp [denominator]
  constructor
  · funext i j
    change B*P i j-B*U*rotatedG U (cosAngle (Real.pi/2)) ((-2)*P i j)=0
    rw [q]
    unfold rotatedG
    rw [C]
    field_simp [hu]
    ring
  · intro i j
    unfold writtenAngleZSecond
    rw [q,v,exact_auxiliary_secondZ U 0 1 _ (C.symm ▸ hu),C]
    change -(1:ℂ)*((-2)*P i j)/(2*U)=P i j/U
    field_simp [hu]

theorem kn_sZero_actual_second_coefficient_is_native_D
    (U P:ℂ) (hu:U≠0) :
    star (chiAngle U (Real.pi/2))*(U^2*P/U)= (Complex.normSq U:ℂ)*P := by
  rw [kn_sZero_actual_angle_uses_U]
  have q : U^2*P/U=U*P := by field_simp [hu]
  rw [q,←mul_assoc,mul_comm (star U) U]
  exact congrArg (fun z:ℂ=>z*P) (Complex.mul_conj U)

theorem kn_sZero_actual_theta_is_twice_real_conjugate
    (U:SpaceTimeModel→ℂ) (P:SpaceTimeModel→Two) (x:SpaceTimeModel) (i j:Fin 4) :
    registeredPrimitiveTheta U (fun y=>scaleForm (-2) (P y)) 0 x i j=
      ((2*(star (U x)*P x i j).re:ℝ):ℂ) := by
  unfold registeredPrimitiveTheta registeredPrimitiveChi denominator thetaForm scaleForm
  simp only [Complex.ofReal_zero,zero_mul,add_zero,zero_sub]
  have A : ((-(1:ℂ))/2)*(-2*P x i j)=P x i j := by ring
  rw [A]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im]
    ring
  · simp [Complex.mul_re,Complex.mul_im]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_angle_uses_U
#print axioms EMClassification.KNConverse.kn_sZero_actual_operands_reduce_to_second
#print axioms EMClassification.KNConverse.kn_sZero_actual_second_coefficient_is_native_D
#print axioms EMClassification.KNConverse.kn_sZero_actual_theta_is_twice_real_conjugate
