import TOD2_NORM_HARMONIC_ACTUAL_NO_RECENTER_HESSIAN_R3
import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_GRADIENT_GLOBAL_PRICE_R3

/-! Rejoin the actual near and far gradient integrals before
applying the whole-space decay estimate. This is the derivative
of Kf at the same original center, not just an independently
estimated Newton field. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_center_gradient_reflection_integral
    (u:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3) :
    (∫y,graphNewtonGradient y i*u (x-y))=∫y,graphNewtonGradient (x-y) i*u y := by
  let A := graphNewtonReflectAt x
  let k := fun y=>graphNewtonGradient y i*u (x-y)
  have T := (actualNewton_reflect_preserves_volume x).integral_comp
    (graphNewtonReflectAt_isometry x).isClosedEmbedding.measurableEmbedding k
  change (∫y,graphNewtonGradient (x-y) i*u (x-(x-y)))=∫y,graphNewtonGradient y i*u (x-y) at T
  simpa only [sub_sub_cancel] using T.symm

theorem norm_actual_gradient_same_tail_original_integral
    (w:SpaceModel→ℝ) (x:SpaceModel) (R:ℝ) (_R0:0<R)
    (zero:∀y,‖y‖≤R→w (x+y)=0) (i:Ix3) :
    (∫y,({z:SpaceModel|R<‖z‖}:Set SpaceModel).indicator
      (fun p=>graphNewtonGradient ((0:SpaceModel)-p) i*w (x+p)) y)=
      ∫y,graphNewtonGradient (x-y) i*w y := by
  let k := fun y=>graphNewtonGradient (x-y) i*w y
  have T := (measurePreserving_add_left (volume:Measure SpaceModel) x).integral_comp
    (Homeomorph.addLeft x).measurableEmbedding k
  change (∫y,k (x+y))=∫y,graphNewtonGradient (x-y) i*w y at T
  refine (integral_congr_ae (Eventually.of_forall fun y=>?_)).trans T
  by_cases Y:R<‖y‖
  · rw [indicator_of_mem (show y∈{z:SpaceModel|R<‖z‖} from Y)]
    unfold k
    rw [show x-(x+y)=(0:SpaceModel)-y by abel]
  · rw [indicator_of_notMem (show y∉{z:SpaceModel|R<‖z‖} from Y)]
    simp only [k,zero y (le_of_not_gt Y),mul_zero]

theorem norm_actual_original_anchor_first_axis_reads_whole_same_gradient
    (f χ:SpaceModel→ℝ) (x:SpaceModel) (R δ A:ℝ) (R0:0<R)
    (δ0:0<δ) (δ1:δ<1) (A0:0≤A)
    (F:Measurable f) (W:∀y,|f y|≤A*normHarmonicRadius y^(-(1+δ)))
    (M:Measurable χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1)
    (P:∀y,‖y‖≤R→χ (x+y)=1)
    (C:Continuous (fun y=>χ y*f y)) (S:HasCompactSupport (fun y=>χ y*f y))
    (N:ContDiff ℝ 2 (graphNewtonConvolution (fun y=>χ y*f y)))
    (i:Ix3) (G:graphDir (endUnitAxis i) (graphNewtonConvolution (fun y=>χ y*f y)) x=
      ∫y,graphNewtonGradient y i*(χ (x-y)*f (x-y))) :
    normActualScalarAxisDir i (normActualHarmonicAnchoredNewton f) x=
      ∫y,graphNewtonGradient (x-y) i*f y := by
  let u := fun y=>χ y*f y
  let w := fun y=>(1-χ y)*f y
  have zero (y:SpaceModel) (hy:‖y‖≤R) : w (x+y)=0 := by
    simp only [w,P y hy,sub_self,zero_mul]
  have Z : ‖(0:SpaceModel)‖<R/4 := by rw [norm_zero];positivity
  have Q := (norm_actual_harmonic_receiving_true_axis_hessian_split f χ x R δ A R0 δ0 δ1 A0
    F W M χ0 χ1 P C S N 0 Z i i).1.deriv
  simp only [add_zero] at Q
  change normActualScalarAxisDir i (normActualHarmonicAnchoredNewton f) x=
    graphDir (endUnitAxis i) (graphNewtonConvolution u) x+
      (∫ y,({z:SpaceModel|R<‖z‖}:Set SpaceModel).indicator
        (fun p=>graphNewtonGradient ((0:SpaceModel)-p) i*w (x+p)) y) at Q
  have GG : graphDir (endUnitAxis i) (graphNewtonConvolution u) x=
      ∫y,graphNewtonGradient y i*u (x-y) := G
  rw [Q,GG,norm_actual_gradient_same_tail_original_integral w x R R0 zero i,
    norm_actual_center_gradient_reflection_integral u x i]
  have H := norm_actual_harmonic_anchored_split_any_receiving_cutoff f χ δ A δ0 δ1 A0 F W M χ0 χ1
  obtain ⟨D,_,I⟩ := norm_actual_harmonic_true_whole_gradient_uniform_weight δ δ0 δ1
  rw [←integral_add (I u A A0 (M.mul F) H.1 x i).1
    (I w A A0 ((measurable_const.sub M).mul F) H.2.1 x i).1]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp [u,w]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_original_anchor_first_axis_reads_whole_same_gradient
