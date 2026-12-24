import TOD2_NORM_HARMONIC_NEWTON_ANCHORED_WHOLE_VALUE_R4
import integration_tod3.RestNewtonActualCutRepresentation

/-! The same all-space, unbounded-source Newton function splits
into the exact compact Newton solution and a far correction. The
subtracted constant has no physical Laplace contribution. -/
namespace EMClassification
open Set Filter MeasureTheory
open Tod4 Tod3.RestNewton
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_anchored_compact_eq
    (f:SpaceModel→ℝ) (C:Continuous f) (S:HasCompactSupport f) (x:SpaceModel) :
    normActualHarmonicAnchoredNewton f x=graphNewtonConvolution f x-graphNewtonConvolution f 0 := by
  have I (z:SpaceModel) : Integrable (fun y=>graphNewtonPotential (z-y)*f y) volume := by
    let A := graphNewtonReflectAt z
    have E := actualNewton_convolution_raw_integrable f C S z
    have J : Integrable ((fun y=>graphNewtonPotential y*f (z-y)) ∘ A) volume :=
      ((actualNewton_reflect_preserves_volume z).integrable_comp_emb
        (graphNewtonReflectAt_isometry z).isClosedEmbedding.measurableEmbedding).mpr E
    change Integrable (fun y=>graphNewtonPotential (z-y)*f (z-(z-y))) volume at J
    simpa only [sub_sub_cancel] using J
  unfold normActualHarmonicAnchoredNewton normActualHarmonicAnchoredKernel
  simp_rw [sub_mul]
  have I0 : Integrable (fun y=>graphNewtonPotential (-y)*f y) volume := by
    simpa only [zero_sub] using I 0
  rw [integral_sub (I x) I0]
  simp_rw [←zero_sub]
  change (∫ y,graphNewtonPotential (x-y)*f y)-(∫ y,graphNewtonPotential (0-y)*f y)=_
  rw [←actual_rest_reflect_integral_kernel _ _ x,←actual_rest_reflect_integral_kernel _ _ 0]
  rfl

theorem norm_actual_harmonic_anchored_compact_solves
    (f:SpaceModel→ℝ) (C:ContDiff ℝ ∞ f) (S:HasCompactSupport f) (x:SpaceModel) :
    graphNewtonScalarLaplace (normActualHarmonicAnchoredNewton f) x=f x := by
  have E : normActualHarmonicAnchoredNewton f=fun y=>graphNewtonConvolution f y-graphNewtonConvolution f 0 :=
    funext (norm_actual_harmonic_anchored_compact_eq f C.continuous S)
  have H : ContDiff ℝ ∞ (graphNewtonConvolution f) := actualNewton_convolution_smooth f S C
  have D (i:Ix3) : graphDir (endUnitAxis i) (normActualHarmonicAnchoredNewton f)=
      graphDir (endUnitAxis i) (graphNewtonConvolution f) := by
    funext y
    rw [E]
    unfold graphDir
    rw [((H.differentiable (by simp) y).hasFDerivAt.sub_const
      (graphNewtonConvolution f 0)).fderiv]
  unfold graphNewtonScalarLaplace
  simp only [D]
  exact actualNewton_convolution_solves_laplace f C S x

theorem norm_actual_harmonic_anchored_local_decomposition
    (f χ:SpaceModel→ℝ) (x:SpaceModel) (R δ C:ℝ) (R0:0<R) (edge:2*‖x‖≤R)
    (δ0:0<δ) (δ1:δ<1) (C0:0≤C)
    (fm:Measurable f) (data:∀ y,y≠0→|f y|≤C*‖y‖^(-1-δ))
    (χm:Measurable χ) (χp:∀ y,‖y‖≤R→χ y=1) (χ0:∀ y,0≤χ y) (χ1:∀ y,χ y≤1)
    (F:Continuous (fun y=>χ y*f y)) (S:HasCompactSupport (fun y=>χ y*f y)) :
    let h := fun y=>(1-χ y)*f y
    normActualHarmonicAnchoredNewton f x=
      graphNewtonConvolution (fun y=>χ y*f y) x-graphNewtonConvolution (fun y=>χ y*f y) 0+
        normActualHarmonicAnchoredNewton h x ∧
    |normActualHarmonicAnchoredNewton h x|≤
      (2*graphNewtonScale*‖x‖*C)*((4*Real.pi)*R^(-δ)/δ) := by
  let h := fun y=>(1-χ y)*f y
  let u := fun y=>χ y*f y
  let K := fun y=>normActualHarmonicAnchoredKernel x y
  have cap (y:SpaceModel) : |χ y|≤1 := by rw [abs_of_nonneg (χ0 y)];exact χ1 y
  have rest (y:SpaceModel) : |1-χ y|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (χ1 y))]
    linarith only [χ0 y]
  have price (A:SpaceModel→ℝ) (a:∀ y,|A y|≤1) (y:SpaceModel) (y0:y≠0) :
      |A y*f y|≤C*‖y‖^(-1-δ) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (a y) (abs_nonneg _)).trans (by simpa only [one_mul] using data y y0)
  have Uh : Integrable (fun y=>K y*u y) volume :=
    (norm_actual_harmonic_anchored_Newton_absolute_budget u δ C δ0 δ1 C0
      (χm.mul fm) (price χ cap) x).1
  have Hm : Measurable h := (measurable_const.sub χm).mul fm
  have W := norm_actual_harmonic_anchored_source_far_tail h x R δ C R0 edge δ0 C0 Hm
    (fun y hy=>price _ rest y (norm_pos_iff.mp (R0.trans hy)))
  have E : ({y : SpaceModel|R<‖y‖} : Set SpaceModel).indicator (fun y=>K y*h y)=fun y=>K y*h y := by
    funext y
    by_cases H:y∈({z:SpaceModel|R<‖z‖}:Set SpaceModel)
    · exact indicator_of_mem H _
    · rw [indicator_of_notMem H]
      have J : ¬R<‖y‖ := H
      simp [h,χp y (le_of_not_gt J)]
  dsimp only at W
  rw [E] at W
  have A : (fun y=>K y*f y)=fun y=>K y*u y+K y*h y := by funext y;unfold u h;ring
  constructor
  · change (∫ y,K y*f y)=_
    rw [A,integral_add Uh W.1]
    rw [←norm_actual_harmonic_anchored_compact_eq u F S x]
    rfl
  · exact abs_integral_le_integral_abs.trans W.2

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_anchored_compact_eq
#print axioms EMClassification.norm_actual_harmonic_anchored_compact_solves
#print axioms EMClassification.norm_actual_harmonic_anchored_local_decomposition