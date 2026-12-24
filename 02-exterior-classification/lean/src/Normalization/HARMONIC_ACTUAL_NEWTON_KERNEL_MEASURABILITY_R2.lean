import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_HESSIAN_FAR_POINT_R5

/-! All three actual Euclidean Newton kernels used for the source
solve are measurably defined, including the unimportant pole value. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_newton_Q_negative_half_power_measurable (k:ℕ) :
    Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(k:ℝ)/2:ℝ)) := by
  have E : (fun z:SpaceModel=>(graphNewtonQ z)^(-(k:ℝ)/2:ℝ))=
      (fun z:SpaceModel=>(‖z‖^k)⁻¹) := by
    funext z
    rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(k:ℝ)/2)= -(k:ℝ) by ring,
      Real.rpow_neg (norm_nonneg z)]
    exact congrArg (fun q:ℝ=>q⁻¹) (Real.rpow_natCast ‖z‖ k)
  rw [E]
  exact (measurable_norm.pow_const _).inv

theorem norm_actual_newton_gradient_measurable (i:Ix3) :
    Measurable (fun z:SpaceModel=>graphNewtonGradient z i) := by
  let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have lm : Measurable (fun z:SpaceModel=>z i) := L.continuous.measurable
  have P : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(3/2):ℝ)) := by
    convert norm_actual_newton_Q_negative_half_power_measurable 3 using 1
    norm_num
  exact (measurable_const.mul P).mul lm

theorem norm_actual_newton_hessian_measurable (i j:Ix3) :
    Measurable (fun z:SpaceModel=>graphNewtonHessian z i j) := by
  let L (k:Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
  have lm (k:Ix3) : Measurable (fun z:SpaceModel=>z k) := (L k).continuous.measurable
  have P : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(3/2):ℝ)) := by
    convert norm_actual_newton_Q_negative_half_power_measurable 3 using 1
    norm_num
  have Q : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(5/2):ℝ)) := by
    convert norm_actual_newton_Q_negative_half_power_measurable 5 using 1
    norm_num
  unfold graphNewtonHessian
  exact measurable_const.mul ((P.mul measurable_const).sub
      (((measurable_const.mul Q).mul (lm i)).mul (lm j)))

end
end EMClassification
#print axioms EMClassification.norm_actual_newton_Q_negative_half_power_measurable
#print axioms EMClassification.norm_actual_newton_hessian_measurable
