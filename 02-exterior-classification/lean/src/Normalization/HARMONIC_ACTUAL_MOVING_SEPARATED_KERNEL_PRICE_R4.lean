import TOD2_NORM_HARMONIC_ACTUAL_SEPARATED_INVERSE_POWER_KERNEL_R2
import TOD2_NORM_ACTUAL_HARMONIC_WEIGHTED_PERTURBATION

/-! The center-dependent middle and far pieces of the same compensated
inverse, using 1+|x| even within the compact region. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_same_moving_separated_kernel_price
    (p k:ℝ) (p3:p<3) (pk:3<p+k) (k0:0≤k) :
    ∃D≥0,∀ (f K:SpaceModel→ℝ) (x:SpaceModel) (A B:ℝ),0≤A→0≤B→
      Measurable f→Measurable K→
      (∀y,y≠0→|f y|≤A*‖y‖^(-p))→
      (∀y,normHarmonicRadius x/8<‖x-y‖→|K y|≤B*‖x-y‖^(-k))→
      let S : Set SpaceModel := {y|normHarmonicRadius x/8<‖x-y‖}
      Integrable (S.indicator (fun y=>K y*f y)) volume ∧
       (∫ y,|(S.indicator (fun z=>K z*f z)) y|)≤D*A*B*normHarmonicRadius x^(3-p-k) := by
  let d1 := (1/8:ℝ)^(-k)*(4*Real.pi)*(4:ℝ)^(3-p)/(3-p)
  let d2 := (2:ℝ)^k*(4*Real.pi)*(2:ℝ)^(3-p-k)/(p+k-3)
  have ppos : 0<3-p := sub_pos.mpr p3
  have p2pos : 0<p+k-3 := sub_pos.mpr pk
  refine ⟨d1+d2,by unfold d1 d2;positivity,?_⟩
  intro f K x A B A0 B0 FM KM Fsmall Ksmall S
  let ρ := normHarmonicRadius x
  let l := ρ/8
  let U := S ∩ {y:SpaceModel|‖y‖≤2*ρ}
  let V := S ∩ {y:SpaceModel|2*ρ<‖y‖}
  let u := U.indicator (fun y=>K y*f y)
  let v := V.indicator (fun y=>K y*f y)
  let w := S.indicator (fun y=>K y*f y)
  have ρp : 0<ρ := norm_harmonic_radius_positive x
  have l0 : 0<l := by unfold l;positivity
  have SM : MeasurableSet S := measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  have UM : MeasurableSet U := SM.inter (measurableSet_le measurable_norm measurable_const)
  have VM : MeasurableSet V := SM.inter (measurableSet_lt measurable_const measurable_norm)
  have H (y:SpaceModel) (Y:y∈U) : ‖y‖<4*ρ ∧ l≤‖x-y‖ :=
    ⟨by have h : ‖y‖≤2*ρ := Y.2;linarith only [h,ρp],le_of_lt Y.1⟩
  have r2 : 2*‖x‖≤2*ρ := by unfold ρ normHarmonicRadius;linarith
  have Ux := norm_actual_harmonic_separated_inverse_power_middle f K x U (4*ρ) l p k A B
    (by positivity) l0 p3 k0 A0 B0 UM FM KM Fsmall H (fun y Y=>Ksmall y Y.1)
  have Vx := norm_actual_harmonic_separated_inverse_power_far f K x V (2*ρ) p k A B
    (by positivity) r2 pk k0 A0 B0 VM FM KM Fsmall (fun _ Y=>Y.2) (fun y Y=>Ksmall y Y.1)
  have E : w=u+v := by
    funext y
    by_cases S0:y∈S
    · by_cases h:‖y‖≤2*ρ
      · have U0 : y∈U := ⟨S0,h⟩
        have V0 : y∉V := fun Y=>not_lt_of_ge h Y.2
        simp only [w,u,v,Pi.add_apply,indicator_of_mem S0,indicator_of_mem U0,indicator_of_notMem V0,add_zero]
      · have U0 : y∉U := fun Y=>h Y.2
        have V0 : y∈V := ⟨S0,lt_of_not_ge h⟩
        simp only [w,u,v,Pi.add_apply,indicator_of_mem S0,indicator_of_notMem U0,indicator_of_mem V0,zero_add]
    · have U0 : y∉U := fun Y=>S0 Y.1
      have V0 : y∉V := fun Y=>S0 Y.1
      simp only [w,u,v,Pi.add_apply,indicator_of_notMem S0,indicator_of_notMem U0,indicator_of_notMem V0,add_zero]
  have Ju : Integrable u volume := Ux.1
  have Jv : Integrable v volume := Vx.1
  have Jw : Integrable w volume := by rw [E];exact Ju.add Jv
  refine ⟨Jw,?_⟩
  change (∫ y,|w y|)≤(d1+d2)*A*B*ρ^(3-p-k)
  have W := integral_mono Jw.abs (Ju.abs.add Jv.abs)
    (fun y=>by rw [E,Pi.add_apply];exact abs_add_le _ _)
  change (∫ y,|w y|)≤(∫ y,|u y|+|v y|) at W
  rw [integral_add Ju.abs Jv.abs] at W
  refine W.trans ((add_le_add Ux.2 Vx.2).trans_eq ?_)
  have combine : ρ^(-k)*ρ^(3-p)=ρ^(3-p-k) := by
    rw [←Real.rpow_add ρp,show -k+(3-p)=3-p-k by ring]
  rw [show l=(1/8:ℝ)*ρ by unfold l;ring,Real.mul_rpow (by norm_num:(0:ℝ)≤1/8) ρp.le,
    Real.mul_rpow (by norm_num:(0:ℝ)≤4) ρp.le,Real.mul_rpow (by norm_num:(0:ℝ)≤2) ρp.le]
  unfold d1 d2
  rw [show (A*B*((1/8:ℝ)^(-k)*ρ^(-k)))*((4*Real.pi)*((4:ℝ)^(3-p)*ρ^(3-p))/(3-p))=
    A*B*((1/8:ℝ)^(-k)*(4*Real.pi)*(4:ℝ)^(3-p)/(3-p))*(ρ^(-k)*ρ^(3-p)) by ring,combine]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_same_moving_separated_kernel_price
