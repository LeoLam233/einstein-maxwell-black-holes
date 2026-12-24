import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_SOURCE_LINEAR
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_TAIL_R3

/-! The subtractive origin anchor changes only the additive constant
on translating to a receiving ball. The true Euclidean measure,
the original source, and the full kernel are unchanged. -/
namespace EMClassification
open Set Filter Function MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_Harmonic_same_anchored_integral_translate
    (f:SpaceModel→ℝ) (x z:SpaceModel)
    (I₁:Integrable (fun y=>normActualHarmonicAnchoredKernel (x+z) y*f y) volume)
    (I₀:Integrable (fun y=>normActualHarmonicAnchoredKernel x y*f y) volume) :
    normActualHarmonicAnchoredNewton f (x+z)-normActualHarmonicAnchoredNewton f x=
      normActualHarmonicAnchoredNewton (fun y=>f (x+y)) z := by
  let h := fun y=>normActualHarmonicAnchoredKernel (x+z) y*f y-
    normActualHarmonicAnchoredKernel x y*f y
  have T := (measurePreserving_add_left (volume:Measure SpaceModel) x).integral_comp
    (Homeomorph.addLeft x).measurableEmbedding h
  change (∫ y,h (x+y))=(∫ y,h y) at T
  unfold normActualHarmonicAnchoredNewton
  rw [←integral_sub I₁ I₀]
  change (∫ y,h y)=_
  rw [←T]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only [h,normActualHarmonicAnchoredKernel]
  rw [show x+z-(x+y)=z-y by abel,show x-(x+y)= -y by abel]
  ring

theorem norm_actual_harmonic_weighted_translated_power
    (f:SpaceModel→ℝ) (p A:ℝ) (p0:0≤p) (A0:0≤A) (x y:SpaceModel) (Y:y≠0)
    (H:∀z,|f z|≤A*normHarmonicRadius z^(-p)) :
    |f (x+y)|≤(A*normHarmonicRadius x^p)*‖y‖^(-p) := by
  let a := normHarmonicRadius x
  let b := normHarmonicRadius (x+y)
  have a0 := norm_harmonic_radius_positive x
  have b0 := norm_harmonic_radius_positive (x+y)
  have t : ‖y‖≤‖x‖+‖x+y‖ := by
    have L := norm_sub_le (x+y) x
    rw [show x+y-x=y by abel,add_comm] at L
    exact L
  have V : ‖y‖≤a*b := t.trans (by
    unfold a b normHarmonicRadius
    nlinarith only [mul_nonneg (norm_nonneg x) (norm_nonneg (x+y))])
  have yp := norm_pos_iff.mpr Y
  have T : ‖y‖/a≤b := (div_le_iff₀ a0).2 (V.trans_eq (mul_comm a b))
  have E := Real.rpow_le_rpow_of_nonpos (div_pos yp a0) T (neg_nonpos.mpr p0)
  refine (H _).trans ((mul_le_mul_of_nonneg_left E A0).trans_eq ?_)
  rw [Real.div_rpow yp.le a0.le,Real.rpow_neg a0.le,div_inv_eq_mul]
  change A*(‖y‖^(-p)*a^p)=A*a^p*‖y‖^(-p)
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_Harmonic_same_anchored_integral_translate
#print axioms EMClassification.norm_actual_harmonic_weighted_translated_power
