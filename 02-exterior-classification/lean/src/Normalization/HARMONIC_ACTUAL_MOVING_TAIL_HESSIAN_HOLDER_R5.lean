import TOD2_NORM_HARMONIC_ACTUAL_MOVING_SEPARATED_KERNEL_PRICE_R4
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DIFFERENCE_R6

/-! The nonlocal part uses the same original source and moving
receiving ball for both Hessian reads. The third derivative supplies
one genuine spatial inverse power before the α interpolation. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

def normActualMovingTailHessian (w:SpaceModel→ℝ) (x z:SpaceModel) (i j:Ix3) : ℝ :=
  ∫ y,({p:SpaceModel|normHarmonicRadius x/8<‖x-p‖}:Set SpaceModel).indicator
    (fun p=>graphNewtonHessian (x+z-p) i j*w p) y

theorem norm_actual_harmonic_same_moving_tail_Hessian_holder
    (δ α:ℝ) (δ0:0<δ) (δ1:δ<1) (_α0:0≤α) (α1:α≤1) :
    ∃ D≥0,∀ (w:SpaceModel→ℝ) (A:ℝ),0≤A→Measurable w→
      (∀y,y≠0→|w y|≤A*‖y‖^(-(1+δ)))→∀ (x:SpaceModel) (i j:Ix3),
      |normActualMovingTailHessian w x 0 i j|≤D*A*normHarmonicRadius x^(-(1+δ)) ∧
      ∀ z:SpaceModel,‖z‖≤normHarmonicRadius x/16→
        |normActualMovingTailHessian w x z i j-normActualMovingTailHessian w x 0 i j|
          ≤D*A*(normHarmonicRadius x^(-(1+δ))*(‖z‖/normHarmonicRadius x)^α) := by
  let p := 1+δ
  obtain ⟨D3,h3,N3⟩ := norm_actual_harmonic_same_moving_separated_kernel_price p 3
    (by unfold p;linarith) (by unfold p;linarith) (by norm_num)
  obtain ⟨D4,h4,N4⟩ := norm_actual_harmonic_same_moving_separated_kernel_price p 4
    (by unfold p;linarith) (by unfold p;linarith) (by norm_num)
  let a := graphNewtonScale
  have a0 : 0≤a := by unfold a graphNewtonScale;positivity
  let D := max (D3*(4*a)) (D4*(384*a))
  have D0 : 0≤D := (mul_nonneg h3 (by positivity)).trans (le_max_left _ _)
  refine ⟨D,D0,?_⟩
  intro w A A0 W small x i j
  let ρ := normHarmonicRadius x
  let S : Set SpaceModel := {y|ρ/8<‖x-y‖}
  have ρp : 0<ρ := norm_harmonic_radius_positive x
  let K := fun y=>graphNewtonHessian (x-y) i j
  let base := S.indicator (fun y=>K y*w y)
  have KM : Measurable K := (norm_actual_newton_hessian_measurable i j).comp (measurable_const.sub measurable_id)
  have Q (y:SpaceModel) (Y:y∈S) : x-y≠0 := norm_pos_iff.mp ((show 0<ρ/8 by positivity).trans Y)
  have E3 := N3 w K x A (4*a) A0 (by positivity) W KM small
    (fun y Y=>norm_actual_harmonic_hessian_kernel_pointwise (x-y) i j (Q y Y))
  have b0 : Integrable base volume := E3.1
  have RB : (∫ y,base y)=normActualMovingTailHessian w x 0 i j := by
    unfold base K normActualMovingTailHessian
    simp only [add_zero,ρ,S]
  refine ⟨?_,?_⟩
  · rw [←RB]
    have H := norm_integral_le_integral_norm (μ:=(volume:Measure SpaceModel)) base
    rw [Real.norm_eq_abs] at H
    have H0 : |(∫ y,base y)|≤D3*A*(4*a)*ρ^(-p) := H.trans (by
      simpa only [Real.norm_eq_abs,base,K,S,ρ,show 3-p-3= -p by ring] using E3.2)
    refine H0.trans ?_
    rw [show D3*A*(4*a)*ρ^(-p)=D3*(4*a)*(A*ρ^(-p)) by ring,
      show D*A*ρ^(-p)=D*(A*ρ^(-p)) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro z Z
    let Kz := fun y=>graphNewtonHessian (x+z-y) i j
    let Kd := fun y=>Kz y-K y
    let far := S.indicator (fun y=>Kz y*w y)
    let fresh := S.indicator (fun y=>Kd y*w y)
    have Kzm : Measurable Kz :=
      (norm_actual_newton_hessian_measurable i j).comp (measurable_const.sub measurable_id)
    have Kdm : Measurable Kd := Kzm.sub KM
    have L (y:SpaceModel) (Y:y∈S) : |Kd y|≤(384*a*‖z‖)*‖x-y‖^(-4:ℝ) := by
      have h : ‖(x+z-y)-(x-y)‖≤‖x-y‖/2 := by
        rw [show (x+z-y)-(x-y)=z by abel]
        have Y' : ρ/8<‖x-y‖ := Y
        linarith only [Z,Y']
      have B := actualNewton_hessian_far_segment_difference (x-y) (x+z-y) i j (Q y Y) h
      rw [show (x+z-y)-(x-y)=z by abel] at B
      exact B.trans_eq (by unfold a;ring)
    have E4 := N4 w Kd x A (384*a*‖z‖) A0 (by positivity) W Kdm small L
    have c0 : Integrable fresh volume := E4.1
    have F : far=fresh+base := by
      funext y
      by_cases Y:y∈S
      · simp only [far,fresh,base,indicator_of_mem Y,Pi.add_apply,Kd]
        ring
      · simp only [far,fresh,base,indicator_of_notMem Y,Pi.add_apply,add_zero]
    have Df : (∫ y,far y)-(∫ y,base y)=(∫ y,fresh y) := by
      rw [F]
      change (∫y,fresh y+base y)-(∫ y,base y)=∫ y,fresh y
      rw [integral_add c0 b0,add_sub_cancel_right]
    have Hf : |(∫ y,fresh y)|≤D4*A*(384*a*‖z‖)*ρ^(-p-1) := by
      have H := norm_integral_le_integral_norm (μ:=(volume:Measure SpaceModel)) fresh
      rw [Real.norm_eq_abs] at H
      exact H.trans (by simpa only [Real.norm_eq_abs,fresh,S,ρ,show 3-p-4= -p-1 by ring] using E4.2)
    change |(∫ y,far y)-normActualMovingTailHessian w x 0 i j|≤_
    rw [←RB,Df]
    refine Hf.trans ?_
    have q0 : 0≤‖z‖/ρ := div_nonneg (norm_nonneg _) ρp.le
    have q1 : ‖z‖/ρ≤1 := (div_le_one ρp).2 (by linarith only [Z,ρp])
    have qα : ‖z‖/ρ≤(‖z‖/ρ)^α := by
      by_cases z0 : ‖z‖/ρ=0
      · rw [z0]
        exact Real.rpow_nonneg (le_refl (0:ℝ)) α
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne q0 (Ne.symm z0)) q1 α1
    have P : D4*A*(384*a*‖z‖)*ρ^(-p-1)=D4*(384*a)*A*(ρ^(-p)*(‖z‖/ρ)) := by
      rw [show -p-1= -p+(-1) by ring,Real.rpow_add ρp,Real.rpow_neg_one,div_eq_mul_inv]
      ring
    rw [P]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) A0)
      (mul_le_mul_of_nonneg_left qα (Real.rpow_nonneg ρp.le _)) (by positivity) (by positivity)

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_same_moving_tail_Hessian_holder
