import TOD2_NORM_HARMONIC_NEWTON_ANCHORED_FAR_TAIL_R3
import integration_tod3.RestNewtonActualNearCriticalMoment

/-! Near and middle ranges of the true origin-subtracted potential
for long-range coordinate sources O(r^{-1-δ}). The translated pole
and the fixed pole are estimated in their own actual Euclidean volume. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open Tod4 Tod3.RestNewton
open scoped ENNReal
noncomputable section
set_option autoImplicit false

private theorem norm_actual_anchored_near_weight_nonnegative
    (a y:SpaceModel) (R q:ℝ) : 0≤actualRestNewtonNear a R q y := by
  unfold actualRestNewtonNear graphNewtonNearHolder
  exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _

private theorem norm_actual_anchored_near_weight_at_inside
    (a y:SpaceModel) (R:ℝ) (_hR:0<R) (Y:‖y-a‖<R) :
    actualRestNewtonNear a R (-1) y=‖y-a‖⁻¹ := by
  by_cases h:y=a
  · subst y
    simp [actualRestNewtonNear,graphNewtonNearHolder]
  · rw [actual_rest_Newton_near_power_at_nonzero_point a y R (-1) h Y,Real.rpow_neg_one]

theorem norm_actual_harmonic_anchored_source_near_field
    (f:SpaceModel→ℝ) (x:SpaceModel) (δ C:ℝ) (x0:0<‖x‖)
    (δ0:0<δ) (δ1:δ<1) (C0:0≤C) (fm:Measurable f)
    (H:∀ y,y≠0→|f y|≤C*‖y‖^(-1-δ)) :
    let r := ‖x‖
    let s := r/2
    let U : Set SpaceModel := {y|‖y‖≤2*r}
    Integrable (U.indicator (fun y=>normActualHarmonicAnchoredKernel x y*f y)) volume ∧
      (∫ y,|(U.indicator (fun y=>normActualHarmonicAnchoredKernel x y*f y)) y|)
      ≤(2*graphNewtonScale*C)*((4*Real.pi)*(s^(1-δ)/(1-δ)))+
        graphNewtonScale*(C*s^(-1-δ))*((4*Real.pi)*((4*r)^2/2)+
          (4*Real.pi)*((3*r)^2/2)) := by
  let r := ‖x‖
  let s := r/2
  let U : Set SpaceModel := {y|‖y‖≤2*r}
  let E := U.indicator (fun y=>normActualHarmonicAnchoredKernel x y*f y)
  let F := actualRestNewtonNear 0 s (-2-δ)
  let G := actualRestNewtonNear x (4*r) (-1)
  let K := actualRestNewtonNear 0 (3*r) (-1)
  let a := graphNewtonScale
  let c := 2*a*C
  let d := a*(C*s^(-1-δ))
  let W := fun y=>c*F y+d*(G y+K y)
  have r0 : 0<r := x0
  have s0 : 0<s := half_pos r0
  have a0 : 0≤a := by unfold a graphNewtonScale; positivity
  have c0 : 0≤c := by unfold c;positivity
  have d0 : 0≤d := by unfold d;positivity
  have F0 := actual_rest_Newton_shifted_near_power 0 s (-2-δ) s0 (by linarith)
  have G0 := actual_rest_Newton_shifted_near_power x (4*r) (-1) (by positivity) (by norm_num)
  have K0 := actual_rest_Newton_shifted_near_power 0 (3*r) (-1) (by positivity) (by norm_num)
  have W0 (y:SpaceModel) : 0≤W y := add_nonneg
    (mul_nonneg c0 (norm_actual_anchored_near_weight_nonnegative _ _ _ _))
    (mul_nonneg d0 (add_nonneg (norm_actual_anchored_near_weight_nonnegative _ _ _ _)
      (norm_actual_anchored_near_weight_nonnegative _ _ _ _)))
  have WI : Integrable W volume := (F0.1.const_mul c).add ((G0.1.add K0.1).const_mul d)
  have NS : Measurable graphNewtonPotential := by
    have E0 : graphNewtonPotential=(fun z:SpaceModel=>-a*‖z‖⁻¹) := by
      funext z
      exact actualNewton_potential_length z
    rw [E0]
    exact measurable_const.mul measurable_norm.inv
  have EU : Measurable E := (((NS.comp (measurable_const.sub measurable_id)).sub
    (NS.comp measurable_id.neg)).mul fm).indicator (measurableSet_le measurable_norm measurable_const)
  have P (y:SpaceModel) : |normActualHarmonicAnchoredKernel x y|≤a*(‖x-y‖⁻¹+‖y‖⁻¹) := by
    unfold normActualHarmonicAnchoredKernel
    rw [actualNewton_potential_length,actualNewton_potential_length,norm_neg]
    exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg a0,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_add])
  have Edom (y:SpaceModel) (yN:y≠0) : |E y|≤W y := by
    by_cases h:y∈U
    · have Y0 : 0<‖y‖ := norm_pos_iff.mpr yN
      rw [show E y=_ from indicator_of_mem h _,abs_mul]
      have B := mul_le_mul_of_nonneg_right (P y) (abs_nonneg (f y))
      apply B.trans
      by_cases iy:‖y‖<s
      · have dy : ‖y‖≤‖x-y‖ := by
          have D := norm_add_le (x-y) y
          rw [sub_add_cancel] at D
          change r≤_ at D
          unfold s at iy
          linarith
        have Ii : ‖x-y‖⁻¹≤‖y‖⁻¹ := (inv_le_inv₀ (Y0.trans_le dy) Y0).mpr dy
        have J : F y=‖y‖^(-2-δ) := by
          have Q := actual_rest_Newton_near_power_at_nonzero_point (0:SpaceModel) y s (-2-δ) yN
            (by simpa only [sub_zero] using iy)
          simpa only [F,sub_zero] using Q
        have R : a*(‖x-y‖⁻¹+‖y‖⁻¹)*|f y|≤
            a*(‖y‖⁻¹+‖y‖⁻¹)*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add Ii (le_refl _)) a0) (H y yN)
            (abs_nonneg _) (by positivity)
        apply R.trans
        have Q : a*(‖y‖⁻¹+‖y‖⁻¹)*(C*‖y‖^(-1-δ))=c*F y := by
          rw [J,←Real.rpow_neg_one,←show (-1:ℝ)+(-1-δ)= -2-δ by ring,Real.rpow_add Y0]
          unfold c
          ring
        rw [Q]
        exact le_add_of_nonneg_right (mul_nonneg d0 (add_nonneg
          (norm_actual_anchored_near_weight_nonnegative _ _ _ _)
          (norm_actual_anchored_near_weight_nonnegative _ _ _ _)))
      · have Sy : s≤‖y‖ := le_of_not_gt iy
        have Y : ‖y‖≤2*r := h
        have Yg : ‖y-x‖<4*r := by
          have T := norm_sub_le y x
          change _≤‖y‖+r at T
          linarith
        have Yk : ‖y-(0:SpaceModel)‖<3*r := by rw [sub_zero];linarith
        have Gb : G y=‖x-y‖⁻¹ := by
          unfold G
          rw [norm_actual_anchored_near_weight_at_inside _ _ _ (by positivity) Yg,norm_sub_rev]
        have Kb : K y=‖y‖⁻¹ := by
          unfold K
          rw [norm_actual_anchored_near_weight_at_inside _ _ _ (by positivity) Yk,sub_zero]
        have fl : |f y|≤C*s^(-1-δ) := (H y yN).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos s0 Sy (by linarith)) C0)
        have B := mul_le_mul_of_nonneg_left fl
          (show 0≤a*(‖x-y‖⁻¹+‖y‖⁻¹) by positivity)
        apply B.trans
        rw [←Gb,←Kb]
        have Q : a*(G y+K y)*(C*s^(-1-δ))=d*(G y+K y) := by unfold d;ring
        rw [Q]
        exact le_add_of_nonneg_left (mul_nonneg c0 (norm_actual_anchored_near_weight_nonnegative _ _ _ _))
    · rw [show E y=0 from indicator_of_notMem h _,abs_zero]
      exact W0 y
  have AE : ∀ᵐ y ∂(volume : Measure SpaceModel),y≠(0:SpaceModel) := by
    rw [ae_iff]
    simp
  have M := AE.mono Edom
  have I : Integrable E volume := WI.mono' EU.aestronglyMeasurable
    (M.mono fun _ h=>by rw [Real.norm_eq_abs];exact h)
  refine ⟨I,?_⟩
  have Q := integral_mono_ae I.abs WI M
  have Fi : Integrable F volume := F0.1
  have Gi : Integrable G volume := G0.1
  have Ki : Integrable K volume := K0.1
  have Eint : (∫ y,W y)=c*(∫ y,F y)+d*((∫ y,G y)+(∫ y,K y)) := by
    change (∫ y:SpaceModel,c*F y+d*(G y+K y))=_
    rw [integral_add (f:=fun y:SpaceModel=>c*F y) (g:=fun y=>d*(G y+K y))
      (Fi.const_mul c) ((Gi.add Ki).const_mul d),integral_const_mul,integral_const_mul,
      integral_add (f:=G) (g:=K) Gi Ki]
  rw [Eint] at Q
  change _≤c*(∫ y,actualRestNewtonNear 0 s (-2-δ) y)+d*((∫ y,actualRestNewtonNear x (4*r) (-1) y)+
    (∫ y,actualRestNewtonNear 0 (3*r) (-1) y)) at Q
  rw [F0.2,G0.2,K0.2] at Q
  have D : (-2-δ:ℝ)+3=1-δ := by ring
  simpa only [D,show (-1:ℝ)+3=2 by norm_num,Real.rpow_two,r,s,c,d,a] using Q

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_anchored_source_near_field
