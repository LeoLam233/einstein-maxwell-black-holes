import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_SOLVE_R3
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact spatial blow-up of the original Newton convolution.
The kernel has degree -1 and the original Euclidean density contributes
three powers. The graph derivative sees the same fixed source. -/
namespace EMClassification
open Set Filter MeasureTheory Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_Newton_kernel_positive_homogeneity (R:ℝ) (P:0<R) (z:SpaceModel) :
    graphNewtonPotential (R • z)=R⁻¹*graphNewtonPotential z := by
  rw [actualNewton_potential_length,actualNewton_potential_length,norm_smul,
    Real.norm_of_nonneg P.le,mul_inv_rev]
  ring

theorem norm_actual_Newton_compact_localizer_affine_scale
    (u:SpaceModel→ℝ) (x z:SpaceModel) (R:ℝ) (P:0<R) :
    graphNewtonConvolution u (x+R • z)=R^2*graphNewtonConvolution
      (fun y=>u (x+R • y)) z := by
  let h := fun y:SpaceModel=>graphNewtonPotential y*u (x+R • z-y)
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure SpaceModel) h R (hR:=P.le)
  rw [finrank_euclideanSpace_fin] at H
  have D : (fun y:SpaceModel=>h (R • y))=
      fun y=>R⁻¹*(graphNewtonPotential y*u (x+R • (z-y))) := by
    funext y
    rw [show h (R • y)=graphNewtonPotential (R • y)*u (x+R • z-R • y) from rfl,
      norm_actual_Newton_kernel_positive_homogeneity R P y,smul_sub]
    rw [show x+R • z-R • y=x+(R • z-R • y) by abel]
    ring
  rw [D,integral_const_mul,smul_eq_mul] at H
  change (∫ y, h y)=R^2*(∫ y,graphNewtonPotential y*u (x+R • (z-y)))
  calc
    _=R^3*((R^3)⁻¹*(∫ y,h y)) := by field_simp [P.ne']
    _=R^3*(R⁻¹*(∫ y,graphNewtonPotential y*u (x+R • (z-y)))) := by rw [H]
    _=_ := by field_simp [P.ne']

def normActualNewtonSpatialDilate (x:SpaceModel) (R:ℝ) (y:SpaceModel) : SpaceModel :=
  x+R • y

theorem norm_actual_Newton_spatial_dilate_axis_rule
    (f:SpaceModel→ℝ) (x z:SpaceModel) (R:ℝ) (i:Ix3)
    (D:DifferentiableAt ℝ f (normActualNewtonSpatialDilate x R z)) :
    graphDir (endUnitAxis i) (f ∘ normActualNewtonSpatialDilate x R) z=
      R*graphDir (endUnitAxis i) f (normActualNewtonSpatialDilate x R z) := by
  let L : SpaceModel →L[ℝ] SpaceModel := R • ContinuousLinearMap.id ℝ SpaceModel
  have A : HasFDerivAt (normActualNewtonSpatialDilate x R) L z := by
    exact L.hasFDerivAt.const_add x
  have E := (D.hasFDerivAt.comp z A).fderiv
  unfold graphDir
  rw [E]
  change fderiv ℝ f (normActualNewtonSpatialDilate x R z) (R • endUnitAxis i)=_
  rw [map_smul,smul_eq_mul]

theorem norm_actual_Newton_spatial_const_mul_axis_rule
    (f:SpaceModel→ℝ) (z:SpaceModel) (R:ℝ) (i:Ix3) (D:DifferentiableAt ℝ f z) :
    graphDir (endUnitAxis i) (fun y=>R*f y) z=R*graphDir (endUnitAxis i) f z := by
  have E := (D.hasFDerivAt.const_smul R).fderiv
  unfold graphDir
  change (fderiv ℝ (R • f) z) (endUnitAxis i)=_
  rw [E,smul_apply,smul_eq_mul]

/-- Only derivatives of the same two affine-related functions are
read. In particular, no further powers of R remain for the Hessian. -/
theorem norm_actual_Newton_affine_same_Hessian_axis
    (v w:SpaceModel→ℝ) (x:SpaceModel) (R:ℝ) (P:0<R)
    (V:ContDiff ℝ 2 v) (W:ContDiff ℝ 2 w)
    (E:v ∘ normActualNewtonSpatialDilate x R=fun y=>R^2*w y)
    (z:SpaceModel) (i j:Ix3) :
    graphDir (endUnitAxis i) (graphDir (endUnitAxis j) v)
      (normActualNewtonSpatialDilate x R z)=graphDir (endUnitAxis i) (graphDir (endUnitAxis j) w) z := by
  let A := normActualNewtonSpatialDilate x R
  let v₁ := graphDir (endUnitAxis j) v
  let w₁ := graphDir (endUnitAxis j) w
  have F (y:SpaceModel) : R*v₁ (A y)=R^2*w₁ y := by
    rw [←norm_actual_Newton_spatial_dilate_axis_rule v x y R j (V.differentiable (by simp) (A y))]
    rw [E,norm_actual_Newton_spatial_const_mul_axis_rule w y (R^2) j (W.differentiable (by simp) y)]
  have I : (fun y=>R*v₁ (A y))=fun y=>R^2*w₁ y := funext F
  have vD : DifferentiableAt ℝ v₁ (A z) :=
    ((V.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero (A z)
  have wD : DifferentiableAt ℝ w₁ z :=
    ((W.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero z
  have Ad : DifferentiableAt ℝ A z := by unfold A normActualNewtonSpatialDilate;fun_prop
  have dv : DifferentiableAt ℝ (v₁ ∘ A) z := vD.comp z Ad
  have D := congrArg (fun q=>graphDir (endUnitAxis i) q z) I
  change graphDir (endUnitAxis i) (fun y=>R*(v₁ ∘ A) y) z=
    graphDir (endUnitAxis i) (fun y=>R^2*w₁ y) z at D
  rw [norm_actual_Newton_spatial_const_mul_axis_rule _ z R i dv,
    norm_actual_Newton_spatial_const_mul_axis_rule _ z (R^2) i wD,
    norm_actual_Newton_spatial_dilate_axis_rule v₁ x z R i vD] at D
  apply mul_left_cancel₀ (pow_ne_zero 2 P.ne')
  simpa only [pow_two,mul_assoc] using D

end
end EMClassification
#print axioms EMClassification.norm_actual_Newton_kernel_positive_homogeneity
#print axioms EMClassification.norm_actual_Newton_compact_localizer_affine_scale
#print axioms EMClassification.norm_actual_Newton_affine_same_Hessian_axis
