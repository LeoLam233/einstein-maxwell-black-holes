import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_SOLVE_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_REFLECTION_R3

/-! Actual first derivative of the Newton potential on the
same compact test source, and true far-field support separation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_convolution_first_same_source
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hK : HasCompactSupport u)
    (x : SpaceModel) (i : Ix3) :
    graphDir (endUnitAxis i) (graphNewtonConvolution u) x=
      ∫ y,graphNewtonGradient y i*u (x-y) := by
  let φ := u ∘ graphNewtonReflectAt x
  let a := endUnitAxis i
  have sφ : ContDiff ℝ ∞ φ := hu.comp (graphNewtonReflectAt_smooth x)
  have cφ : HasCompactSupport φ := hK.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding
  have H := actualNewton_distributional_gradient φ sφ cφ i
  have E := graphNewtonReflectAt_directional u (hu.of_le (by simp)) x a
  change graphDir a (graphNewtonConvolution u) x=_
  rw [show graphDir a (graphNewtonConvolution u) x=graphNewtonConvolution (graphDir a u) x from
    actualNewton_convolution_directional u a x hK (hu.of_le (by simp))]
  change (∫ y,graphNewtonPotential y*graphDir a φ y)=-(∫ y,graphNewtonGradient y i*u (x-y)) at H
  rw [show graphDir a φ=(fun y=>-graphDir a u (graphNewtonReflectAt x y)) from E] at H
  simp_rw [mul_neg,integral_neg] at H
  exact neg_injective H

theorem actualNewton_reflect_preserves_volume (x : SpaceModel) :
    MeasurePreserving (graphNewtonReflectAt x) (volume : Measure SpaceModel) volume := by
  let es : Ix3→ℝ := fun _=>-1
  let L := graphSignedPermIsometry (Equiv.refl Ix3) es (fun i=>by norm_num [es])
  have hL (y : SpaceModel) : L y= -y := by
    apply PiLp.ext
    intro i
    change es i*y i=(-y) i
    simp [es]
  have eq : graphNewtonReflectAt x=(fun y=>x+L y) := by
    funext y
    rw [hL,graphNewtonReflectAt,sub_eq_add_neg]
  rw [eq]
  exact (measurePreserving_add_left (volume : Measure SpaceModel) x).comp L.measurePreserving

theorem actualNewton_reflect_integral_abs (u : SpaceModel→ℝ) (x : SpaceModel) :
    (∫ y,|u (x-y)|)=∫ y,|u y| := by
  have E : MeasurableEmbedding (graphNewtonReflectAt x) :=
    (graphNewtonReflectAt_isometry x).isClosedEmbedding.measurableEmbedding
  exact (actualNewton_reflect_preserves_volume x).integral_comp E (fun y=>|u y|)

theorem actualNewton_separated_source_tail
    (u K : SpaceModel→ℝ) (hu : Continuous u) (hc : HasCompactSupport u)
    (x : SpaceModel) (R A : ℝ) (hA : 0≤A) (hR : 0<R) (hx : 2*R<‖x‖)
    (hSupp : tsupport u⊆closedBall (0:SpaceModel) R) (p : ℕ)
    (hK : ∀ y,y≠0→|K y|≤A*(‖y‖^p)⁻¹)
    (hInt : Integrable (fun y=>K y*u (x-y))) :
    |∫ y,K y*u (x-y)|≤A*((‖x‖/2)^p)⁻¹*(∫ y,|u y|) := by
  let φ := u ∘ graphNewtonReflectAt x
  have hφ : Integrable φ := (hu.comp (graphNewtonReflectAt_isometry x).continuous).integrable_of_hasCompactSupport
    (hc.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding)
  have hX : 0<‖x‖/2 := by linarith only [hR,hx]
  have pDom (y : SpaceModel) : |K y*u (x-y)|≤A*((‖x‖/2)^p)⁻¹*|u (x-y)| := by
    by_cases e : u (x-y)=0
    · rw [e,mul_zero,abs_zero,mul_zero]
    have hm : x-y∈tsupport u := subset_closure e
    have hmN : ‖x-y‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hSupp hm
    have hN := norm_add_le (x-y) y
    rw [sub_add_cancel] at hN
    have hy : ‖x‖/2≤‖y‖ := by linarith only [hN,hmN,hx]
    have hy0 := hX.trans_le hy
    have hp : (‖x‖/2)^p≤‖y‖^p := pow_le_pow_left₀ hX.le hy p
    have hp' := (inv_le_inv₀ (pow_pos hy0 p) (pow_pos hX p)).mpr hp
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((hK y (norm_pos_iff.mp hy0)).trans (mul_le_mul_of_nonneg_left hp' hA)) (abs_nonneg _)
  have G : Integrable (fun y=>A*((‖x‖/2)^p)⁻¹*|u (x-y)|) := hφ.abs.const_mul _
  have J := integral_mono_ae hInt.abs G (Eventually.of_forall pDom)
  rw [integral_const_mul,actualNewton_reflect_integral_abs] at J
  have L := norm_integral_le_integral_norm (μ:=(volume : Measure SpaceModel)) (fun y=>K y*u (x-y))
  simp only [Real.norm_eq_abs] at L
  exact L.trans J

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_convolution_first_same_source
#print axioms EMClassification.Tod4.actualNewton_reflect_preserves_volume
#print axioms EMClassification.Tod4.actualNewton_reflect_integral_abs
#print axioms EMClassification.Tod4.actualNewton_separated_source_tail