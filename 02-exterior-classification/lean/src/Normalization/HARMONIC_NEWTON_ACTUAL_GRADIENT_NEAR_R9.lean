import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_GRADIENT_FAR_R8
import integration_tod3.RestNewtonActualNearCriticalMoment

/-! Real Newton gradient near range, both the source's central
end contribution and the translated physical pole. -/
namespace EMClassification
open Set Filter MeasureTheory
open Tod4 Tod3.RestNewton
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_gradient_source_near_field
    (f:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3) (δ C:ℝ)
    (r0:0<‖x‖) (δ0:0<δ) (δ1:δ<1) (C0:0≤C) (fm:Measurable f)
    (H:∀ y,y≠0→|f y|≤C*‖y‖^(-1-δ)) :
    let r := ‖x‖
    let s := r/2
    let U : Set SpaceModel := {y|‖y‖≤2*r}
    Integrable (U.indicator (fun y=>graphNewtonGradient (x-y) i*f y)) volume ∧
      (∫ y,|(U.indicator (fun y=>graphNewtonGradient (x-y) i*f y)) y|)≤
      ((4*graphNewtonScale*C)/r^2)*((4*Real.pi)*s^(2-δ)/(2-δ))+
        (graphNewtonScale*C*s^(-1-δ))*((4*Real.pi)*(4*r)) := by
  let r := ‖x‖
  let s := r/2
  let U : Set SpaceModel := {y|‖y‖≤2*r}
  let E := U.indicator (fun y=>graphNewtonGradient (x-y) i*f y)
  let F := actualRestNewtonNear 0 s (-1-δ)
  let G := actualRestNewtonNear x (4*r) (-2)
  let a := graphNewtonScale
  let c := 4*a*C/r^2
  let d := a*C*s^(-1-δ)
  let W := fun y=>c*F y+d*G y
  have s0 : 0<s := half_pos r0
  have a0 : 0≤a := by unfold a graphNewtonScale;positivity
  have c0 : 0≤c := by unfold c;positivity
  have d0 : 0≤d := by unfold d;positivity
  have F0 := actual_rest_Newton_shifted_near_power 0 s (-1-δ) s0 (by linarith)
  have G0 := actual_rest_Newton_shifted_near_power x (4*r) (-2) (by positivity) (by norm_num)
  have PF (y:SpaceModel) : 0≤F y := by
    unfold F actualRestNewtonNear graphNewtonNearHolder
    exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have PG (y:SpaceModel) : 0≤G y := by
    unfold G actualRestNewtonNear graphNewtonNearHolder
    exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have W0 (y:SpaceModel) : 0≤W y := add_nonneg (mul_nonneg c0 (PF y)) (mul_nonneg d0 (PG y))
  have WI : Integrable W volume := (F0.1.const_mul c).add (G0.1.const_mul d)
  have GM : Measurable (fun z:SpaceModel=>graphNewtonGradient z i) := by
    simp_rw [actual_rest_Newton_gradient_exact_norm_slots]
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have m : Measurable (fun z:SpaceModel=>z i) := L.continuous.measurable
    have E : (fun z:SpaceModel=>‖z‖^(-3:ℝ))=(fun z:SpaceModel=>(‖z‖^3)⁻¹) := by
      funext z
      rw [show (-3:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg (norm_nonneg _)]
      exact congrArg (fun z:ℝ=>z⁻¹) (Real.rpow_natCast ‖z‖ 3)
    have R : Measurable (fun z:SpaceModel=>‖z‖^(-3:ℝ)) := by
      rw [E]
      exact (measurable_norm.pow_const _).inv
    exact (measurable_const.mul R).mul m
  have EM : Measurable E :=
    ((GM.comp (measurable_const.sub measurable_id)).mul fm).indicator
      (measurableSet_le measurable_norm measurable_const)
  have Dom (y:SpaceModel) (yN:y≠0) : |E y|≤W y := by
    by_cases Uy:y∈U
    · have Y0 : 0<‖y‖ := norm_pos_iff.mpr yN
      rw [show E y=graphNewtonGradient (x-y) i*f y from indicator_of_mem Uy _,abs_mul]
      have Ey := actual_rest_Newton_gradient_size (x-y) i
      by_cases S:‖y‖<s
      · have dist : s≤‖x-y‖ := by
          have T:=norm_add_le (x-y) y
          rw [sub_add_cancel] at T
          change r≤‖x-y‖+‖y‖ at T
          dsimp [s] at S ⊢
          linarith only [T,S]
        have E2 : s^(-2:ℝ)=4/r^2 := by
          rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg s0.le,Real.rpow_two]
          dsimp [s]
          field_simp [ne_of_gt r0]
          ring
        have B : |graphNewtonGradient (x-y) i|≤a*(4/r^2) := by
          have S₂ := Real.rpow_le_rpow_of_nonpos s0 dist (show (-2:ℝ)≤0 by norm_num)
          have J := mul_le_mul_of_nonneg_left S₂ a0
          rw [E2] at J
          exact Ey.trans J
        have Fy : F y=‖y‖^(-1-δ) := by
          simpa only [F,sub_zero] using
            actual_rest_Newton_near_power_at_nonzero_point (0:SpaceModel) y s (-1-δ)
              yN (by simpa only [sub_zero] using S)
        have J := mul_le_mul B (H y yN) (abs_nonneg (f y)) (show 0≤a*(4/r^2) by positivity)
        refine J.trans ?_
        rw [←Fy]
        calc
          _=c*F y := by unfold c;ring
          _≤W y := le_add_of_nonneg_right (mul_nonneg d0 (PG y))
      · have S' : s≤‖y‖ := le_of_not_gt S
        have B : |f y|≤C*s^(-1-δ) := (H y yN).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos s0 S' (by linarith)) C0)
        have Y : ‖y‖≤2*r := Uy
        have Di : ‖y-x‖<4*r := by
          have V:=norm_sub_le y x
          change _≤‖y‖+r at V
          linarith only [V,Y,r0]
        have Gy : G y=‖x-y‖^(-2:ℝ) := by
          by_cases h:y=x
          · subst y
            simp [G,actualRestNewtonNear,graphNewtonNearHolder,Real.zero_rpow (by norm_num : (-2:ℝ)≠0)]
          · rw [show G y=‖y-x‖^(-2:ℝ) from
              actual_rest_Newton_near_power_at_nonzero_point x y (4*r) (-2) h Di,norm_sub_rev]
        have J := mul_le_mul Ey B (abs_nonneg (f y))
          (show 0≤a*‖x-y‖^(-2:ℝ) by positivity)
        refine J.trans ?_
        rw [←Gy]
        calc
          _=d*G y := by unfold d;ring
          _≤W y := le_add_of_nonneg_left (mul_nonneg c0 (PF y))
    · rw [show E y=0 from indicator_of_notMem Uy _,abs_zero]
      exact W0 y
  have AE : ∀ᵐ y ∂(volume : Measure SpaceModel),y≠(0:SpaceModel) := by rw [ae_iff];simp
  have D := AE.mono Dom
  have EI : Integrable E volume := WI.mono' EM.aestronglyMeasurable
    (D.mono fun _ H=>by rw [Real.norm_eq_abs];exact H)
  refine ⟨EI,?_⟩
  have Z := integral_mono_ae EI.abs WI D
  have B : (∫ y,W y)=c*(∫ y,F y)+d*(∫ y,G y) := by
    unfold W
    rw [integral_add (F0.1.const_mul c) (G0.1.const_mul d),integral_const_mul,integral_const_mul]
  rw [B] at Z
  change _≤c*(∫ y,actualRestNewtonNear 0 s (-1-δ) y)+
    d*(∫ y,actualRestNewtonNear x (4*r) (-2) y) at Z
  rw [F0.2,G0.2] at Z
  simpa only [show (-1-δ:ℝ)+3=2-δ by ring,show (-2:ℝ)+3=1 by norm_num,
    Real.rpow_one,div_one,r,s,c,d,a,mul_div_assoc] using Z

end
end EMClassification
#print axioms EMClassification.norm_actual_gradient_source_near_field