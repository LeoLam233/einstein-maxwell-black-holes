import TOD2_NORM_HARMONIC_NEWTON_ANCHORED_NEAR_TAIL_R2

/-! Original all-space centered Newton correction, with the true
nonintegrable source and the scale-invariant O(r^{1-δ}) value norm. -/
namespace EMClassification
open Set Filter MeasureTheory
open Tod4
open scoped ENNReal
noncomputable section
set_option autoImplicit false

def normActualHarmonicAnchoredNewton (f:SpaceModel→ℝ) (x:SpaceModel) : ℝ :=
  ∫ y,normActualHarmonicAnchoredKernel x y*f y

theorem norm_actual_harmonic_anchor_at_origin
    (f:SpaceModel→ℝ) : normActualHarmonicAnchoredNewton f 0=0 := by
  simp [normActualHarmonicAnchoredNewton,normActualHarmonicAnchoredKernel]

theorem norm_actual_harmonic_anchored_Newton_absolute_budget
    (f:SpaceModel→ℝ) (δ C:ℝ) (δ0:0<δ) (δ1:δ<1) (C0:0≤C)
    (fm:Measurable f) (H:∀ y,y≠0→|f y|≤C*‖y‖^(-1-δ)) :
    ∀ x:SpaceModel, Integrable (fun y=>normActualHarmonicAnchoredKernel x y*f y) volume ∧
      (∫ y,|normActualHarmonicAnchoredKernel x y*f y|)≤
        (graphNewtonScale*C*(4*Real.pi)*
          (2*(1/2:ℝ)^(1-δ)/(1-δ)+(1/2:ℝ)^(-1-δ)*(25/2)+2*(2:ℝ)^(-δ)/δ))*‖x‖^(1-δ) := by
  intro x
  by_cases Z:x=0
  · subst x
    have D:1-δ≠0 := (sub_pos.mpr δ1).ne'
    simp [normActualHarmonicAnchoredKernel,Real.zero_rpow D]
  let r := ‖x‖
  let s := r/2
  let U:Set SpaceModel := {y|‖y‖≤2*r}
  let V:Set SpaceModel := {y|2*r<‖y‖}
  let F := fun y=>normActualHarmonicAnchoredKernel x y*f y
  have r0 : 0<r := norm_pos_iff.mpr Z
  have N := norm_actual_harmonic_anchored_source_near_field f x δ C r0 δ0 δ1 C0 fm H
  have B := norm_actual_harmonic_anchored_source_far_tail f x (2*r) δ C (by positivity)
    (by rfl) δ0 C0 fm (fun y hy=>H y ((norm_pos_iff.mp ((by positivity : 0<2*r).trans hy))))
  have UI : Integrable (U.indicator F) volume := N.1
  have VI : Integrable (V.indicator F) volume := B.1
  have E : F=fun y=>U.indicator F y+V.indicator F y := by
    funext y
    by_cases hy:y∈U
    · have h:y∉V := fun h=>not_lt_of_ge (show ‖y‖≤2*r from hy) (show 2*r<‖y‖ from h)
      rw [indicator_of_mem hy,indicator_of_notMem h,add_zero]
    · have h:y∈V := lt_of_not_ge (show ¬(‖y‖≤2*r) from hy)
      rw [indicator_of_notMem hy,indicator_of_mem h,zero_add]
  have EA : (fun y=>|F y|)=fun y=>|U.indicator F y|+|V.indicator F y| := by
    funext y
    by_cases hy:y∈U
    · have h:y∉V := fun h=>not_lt_of_ge (show ‖y‖≤2*r from hy) (show 2*r<‖y‖ from h)
      rw [indicator_of_mem hy,indicator_of_notMem h,abs_zero,add_zero]
    · have h:y∈V := lt_of_not_ge (show ¬(‖y‖≤2*r) from hy)
      rw [indicator_of_notMem hy,indicator_of_mem h,abs_zero,zero_add]
  have I : Integrable F volume := by
    rw [E]
    exact UI.add VI
  refine ⟨I,?_⟩
  change (∫ y,|F y|)≤_
  rw [EA,integral_add (f:=fun y=>|U.indicator F y|) (g:=fun y=>|V.indicator F y|) UI.abs VI.abs]
  calc
    _≤(2*graphNewtonScale*C)*((4*Real.pi)*(s^(1-δ)/(1-δ)))+
        graphNewtonScale*(C*s^(-1-δ))*((4*Real.pi)*((4*r)^2/2)+
          (4*Real.pi)*((3*r)^2/2))+
        (2*graphNewtonScale*r*C)*((4*Real.pi)*(2*r)^(-δ)/δ) :=
      add_le_add N.2 B.2
    _=_ := by
      have sq1 : (4*r)^2=16*r^2 := by ring
      have sq2 : (3*r)^2=9*r^2 := by ring
      have S (p:ℝ) : s^p=(1/2:ℝ)^p*r^p := by
        unfold s
        rw [show r/2=(1/2:ℝ)*r by ring,Real.mul_rpow (by positivity) r0.le]
      have R : (2*r)^(-δ)=(2:ℝ)^(-δ)*r^(-δ) :=
        Real.mul_rpow (by norm_num) r0.le
      have cross : r^(-1-δ)*r^2=r^(1-δ) := by
        rw [←Real.rpow_two r,←Real.rpow_add r0]
        congr 1
        ring
      have first : r*r^(-δ)=r^(1-δ) := by
        calc
          _=r^(1:ℝ)*r^(-δ) := by rw [Real.rpow_one]
          _=r^(1-δ) := by rw [←Real.rpow_add r0,show (1:ℝ)+(-δ)=1-δ by ring]
      rw [sq1,sq2,S,S,R]
      have E' : (4*Real.pi)*(16*r^2/2)+(4*Real.pi)*(9*r^2/2) =
          (4*Real.pi)*(25/2)*r^2 := by ring
      rw [E']
      conv_lhs =>
        rw [show graphNewtonScale*(C*((1/2:ℝ)^(-1-δ)*r^(-1-δ)))*((4*Real.pi)*(25/2)*r^2) =
          (graphNewtonScale*C*(4*Real.pi)*(1/2:ℝ)^(-1-δ)*(25/2))*(r^(-1-δ)*r^2) by ring]
        rw [show (2*graphNewtonScale*r*C)*((4*Real.pi)*((2:ℝ)^(-δ)*r^(-δ))/δ) =
          (2*graphNewtonScale*C*(4*Real.pi)*(2:ℝ)^(-δ)/δ)*(r*r^(-δ)) by ring]
      rw [cross,first]
      change _=(graphNewtonScale*C*(4*Real.pi)*
        (2*(1/2:ℝ)^(1-δ)/(1-δ)+(1/2:ℝ)^(-1-δ)*(25/2)+2*(2:ℝ)^(-δ)/δ))*r^(1-δ)
      ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_anchor_at_origin
#print axioms EMClassification.norm_actual_harmonic_anchored_Newton_absolute_budget
