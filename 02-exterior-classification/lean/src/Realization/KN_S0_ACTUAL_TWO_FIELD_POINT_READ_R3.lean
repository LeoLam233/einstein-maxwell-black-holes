import TOD2_REALIZATION_KN_OFFSHELL_S0_TRANSFORMED_COMPLEX_COEFFICIENT_R4
import integration_tod3.StationaryRankPhysicalMaxwell

/-! The genuine s=0 reported electromagnetic fields: rank pullback
is linear in the actual complex tensor slots. The first real field
vanishes and the second is D times the real pullback of the wedge pair. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_sZero_actual_real_two_field_point_read
    (U Φ:SpaceTimeModel→ℂ) (F H Z:SpaceTimeModel→Two)
    (w:ℝ→SpaceTimeModel→V4) (β:ℂ) (x:SpaceTimeModel)
    (hu:U x≠0)
    (ph:Φ x=β*U x) (hF:F x=scaleForm β (scaleForm ((U x)^2) (Z x)))
    (hH:H x=scaleForm (-2) (scaleForm ((U x)^2) (Z x))) :
    let t := Real.pi/2
    let u := U x
    let J := actualRankA stationTime (w t x) (registeredAngleD U t x)
    readRealTwo (registeredAngleFirst U Φ F H w t) x=0 ∧
      readRealTwo (registeredAngleSecond U H w t) x=
        Complex.normSq u • (J.transpose*readRealTwo Z x*J) := by
  let t := Real.pi/2
  let u := U x
  let D := Complex.normSq u
  let J := actualRankA stationTime (w t x) (registeredAngleD U t x)
  let P := scaleForm (u^2) (Z x)
  have coef := kn_sZero_actual_operands_reduce_to_second u β P hu
  have A : writtenAngleZFirst u (Φ x) (F x) (H x) t=0 := by
    rw [ph,hF,hH]
    exact coef.1
  have B (i j:Ix) : writtenAngleZSecond u (H x) t i j=(u^2*Z x i j)/u := by
    rw [hH]
    exact coef.2 i j
  constructor
  · ext i j
    unfold readRealTwo registeredAngleFirst rankScaledField rankUnscaledField
    change (scaleForm (star (chiAngle u t))
      (pullActualTwo (fun a b=>(J a b:ℂ)) (writtenAngleZFirst u (Φ x) (F x) (H x) t)) i j).re=0
    rw [A]
    simp [scaleForm,pullActualTwo]
  · have C (i j:Ix) :
        registeredAngleSecond U H w t x i j=(D:ℂ)*
          pullActualTwo (fun a b=>(J a b:ℂ)) (Z x) i j := by
      unfold registeredAngleSecond rankScaledField rankUnscaledField scaleForm pullActualTwo
      change star (chiAngle u t)*(∑ a,∑ b,(J a i:ℂ)*(J b j:ℂ)*
        writtenAngleZSecond u (H x) t a b)=
        (D:ℂ)*(∑ a,∑ b,(J a i:ℂ)*(J b j:ℂ)*Z x a b)
      simp only [Finset.mul_sum,B]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      calc
        _=(J a i:ℂ)*(star (chiAngle u t)*(u^2*Z x a b/u))*(J b j:ℂ) := by ring
        _=_ := by rw [kn_sZero_actual_second_coefficient_is_native_D u (Z x a b) hu]; ring
    ext i j
    change (registeredAngleSecond U H w t x i j).re=D*(J.transpose*readRealTwo Z x*J) i j
    rw [C,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [actual_rank_complex_as_real_Pull]
    rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_real_two_field_point_read
