import TOD2_NORM_HARMONIC_ACTUAL_RECEIVING_TAIL_TWO_DERIVATIVES_R3
import TOD2_NORM_HARMONIC_ACTUAL_MOVING_TAIL_HESSIAN_HOLDER_R5

/-! The moved DCT Hessian is the same original-space kernel integral.
Thus one and the same actual cutoff tail pays the uniform price. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_moving_tail_Hessian_integral_translate
    (w:SpaceModel→ℝ) (x z:SpaceModel) (i j:Ix3) :
    (∫ y,({p:SpaceModel|normHarmonicRadius x/8<‖p‖}:Set SpaceModel).indicator
      (fun p=>graphNewtonHessian (z-p) i j*w (x+p)) y)=
    normActualMovingTailHessian w x z i j := by
  let S : Set SpaceModel := {p|normHarmonicRadius x/8<‖x-p‖}
  let h := S.indicator (fun p=>graphNewtonHessian (x+z-p) i j*w p)
  have T := (measurePreserving_add_left (volume:Measure SpaceModel) x).integral_comp
    (Homeomorph.addLeft x).measurableEmbedding h
  change (∫ y,h (x+y))=normActualMovingTailHessian w x z i j at T
  refine (integral_congr_ae (Eventually.of_forall fun y=>?_)).trans T
  have nr : ‖x-(x+y)‖=‖y‖ := by rw [show x-(x+y)= -y by abel,norm_neg]
  by_cases Y:normHarmonicRadius x/8<‖y‖
  · have H : x+y∈S := by
      change normHarmonicRadius x/8<‖x-(x+y)‖
      rwa [nr]
    rw [indicator_of_mem (show y∈{p:SpaceModel|normHarmonicRadius x/8<‖p‖} from Y)]
    unfold h
    rw [indicator_of_mem H,show x+z-(x+y)=z-y by abel]
  · have H : x+y∉S := by
      intro t
      apply Y
      rwa [show ‖y‖=‖x-(x+y)‖ from nr.symm]
    rw [indicator_of_notMem (show y∉{p:SpaceModel|normHarmonicRadius x/8<‖p‖} from Y)]
    exact (indicator_of_notMem H _).symm

theorem norm_actual_reception_far_reads_original_Hessian
    (w:SpaceModel→ℝ) (x z:SpaceModel) (δ A:ℝ) (δ0:0<δ) (δ1:δ<1) (A0:0≤A)
    (Z:‖z‖<normHarmonicRadius x/32)
    (Wm:Measurable w) (W:∀y,|w y|≤A*normHarmonicRadius y^(-(1+δ)))
    (zero:∀y,‖y‖≤normHarmonicRadius x/8→w (x+y)=0) (i j:Ix3) :
    normActualScalarAxisDir j (normActualScalarAxisDir i
      (normActualHarmonicAnchoredNewton w)) (x+z)=normActualMovingTailHessian w x z i j := by
  have R0 : 0<normHarmonicRadius x/8 := by have := norm_harmonic_radius_positive x;positivity
  have RZ : ‖z‖<(normHarmonicRadius x/8)/4 := by convert Z using 1;ring
  exact (norm_actual_Harmonic_receiving_tail_same_axis_derivatives w x z _ δ A R0 δ0 δ1 A0
    RZ Wm W zero i j).2.trans (norm_actual_moving_tail_Hessian_integral_translate w x z i j)

end
end EMClassification
#print axioms EMClassification.norm_actual_moving_tail_Hessian_integral_translate
#print axioms EMClassification.norm_actual_reception_far_reads_original_Hessian
