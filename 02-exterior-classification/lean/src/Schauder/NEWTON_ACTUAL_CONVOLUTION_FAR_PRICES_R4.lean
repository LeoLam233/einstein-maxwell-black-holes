import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_TAIL_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_HESSIAN_TEST_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_MASS_SLOTS_R4

/-! The actual smooth Newton potential and its first and second
derivatives have genuine far-zone rates from separated support.
The second rate only needs the strict regular Hessian limit. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_gradient_length_price (x : SpaceModel) (i : Ix3) (hx : x≠0) :
    |graphNewtonGradient x i|≤graphNewtonScale*(‖x‖^2)⁻¹ := by
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hR : 0<‖x‖ := norm_pos_iff.mpr hx
  have p : (graphNewtonQ x)^(-(3/2):ℝ)=(‖x‖^3)⁻¹ := by
    rw [actualNewton_q_rpow_length x,show (2:ℝ)*(-(3/2):ℝ)= -(3:ℝ) by norm_num,
      Real.rpow_neg hR.le]
    exact congrArg (fun z : ℝ=>z⁻¹) (Real.rpow_natCast ‖x‖ 3)
  rw [graphNewtonGradient,p,abs_mul,abs_mul,abs_of_nonneg hc,
    abs_of_nonneg (by positivity : 0≤(‖x‖^3)⁻¹),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ (‖x‖^3)⁻¹*‖x‖ := mul_le_mul_of_nonneg_left
      (actualNewton_coordinate_abs_le_norm x i) (by positivity)
    _ = _ := by field_simp [hR.ne']

theorem actualNewton_convolution_same_far_two_jets
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (x : SpaceModel) (R : ℝ) (hR : 0<R) (hx : 2*R<‖x‖)
    (hSupp : tsupport u⊆closedBall (0:SpaceModel) R) :
    let C := ∫ y,|u y|
    let r := ‖x‖/2
    |graphNewtonConvolution u x|≤graphNewtonScale*r⁻¹*C ∧
    (∀ i : Ix3,|graphDir (endUnitAxis i) (graphNewtonConvolution u) x|≤
      graphNewtonScale*(r^2)⁻¹*C) ∧
    ∀ i j : Ix3,|graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (graphNewtonConvolution u)) x|≤
      4*graphNewtonScale*(r^3)⁻¹*C := by
  let φ := u ∘ graphNewtonReflectAt x
  have hφ : Continuous φ := hu.continuous.comp (graphNewtonReflectAt_isometry x).continuous
  have hcφ : HasCompactSupport φ := hc.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding
  have α : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  refine ⟨?_,?_,?_⟩
  · have hI : Integrable (fun y=>graphNewtonPotential y*u (x-y)) := by
      change Integrable (fun y=>graphNewtonPotential y*φ y) (volume : Measure SpaceModel)
      simpa only [smul_eq_mul] using actualNewton_potential_locally_integrable.integrable_smul_right_of_hasCompactSupport hφ hcφ
    have N (y : SpaceModel) (_ : y≠0) : |graphNewtonPotential y|≤graphNewtonScale*(‖y‖^1)⁻¹ := by
      rw [actualNewton_potential_length,abs_mul,abs_neg,abs_of_nonneg α,abs_of_nonneg
        (inv_nonneg.mpr (norm_nonneg y)),pow_one]
    have q := actualNewton_separated_source_tail u graphNewtonPotential hu.continuous hc x R graphNewtonScale
      α hR hx hSupp 1 N hI
    change |∫ y,graphNewtonPotential y*u (x-y)|≤graphNewtonScale*(‖x‖/2)⁻¹*(∫ y,|u y|)
    simpa only [pow_one] using q
  · intro i
    have hI : Integrable (fun y=>graphNewtonGradient y i*u (x-y)) (volume : Measure SpaceModel) := by
      change Integrable (fun y=>graphNewtonGradient y i*φ y) (volume : Measure SpaceModel)
      simpa only [smul_eq_mul] using (actualNewton_gradient_locally_integrable i).integrable_smul_right_of_hasCompactSupport hφ hcφ
    rw [actualNewton_convolution_first_same_source u hu hc x i]
    exact actualNewton_separated_source_tail u (fun y=>graphNewtonGradient y i) hu.continuous hc x R graphNewtonScale
      α hR hx hSupp 2 (fun y hy=>actualNewton_gradient_length_price y i hy) hI
  · intro i j
    have L := (actualNewton_convolution_hessian_same_regular_limit u hu hc x i j).abs
    apply le_of_tendsto L
    refine Eventually.of_forall (fun n=>?_ )
    let t := ((n:ℝ)+1)⁻¹
    have ht : 0<t := by unfold t; positivity
    have hI : Integrable (fun y=>graphNewtonRegularHessian t y i j*u (x-y)) :=
      ((actualNewton_regular_hessian_continuous t ht i j).mul hφ).integrable_of_hasCompactSupport hcφ.mul_left
    exact actualNewton_separated_source_tail u (fun y=>graphNewtonRegularHessian t y i j) hu.continuous hc
      x R (4*graphNewtonScale) (by positivity) hR hx hSupp 3 (fun y hy=>by
        have z := actualNewtonRegular_hessian_uniform_near_price t ht y hy i j
        rw [Real.rpow_neg (norm_nonneg y),show ‖y‖^(3:ℝ)=‖y‖^(3:ℕ) from Real.rpow_natCast ‖y‖ 3] at z
        exact z) hI

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_gradient_length_price
#print axioms EMClassification.Tod4.actualNewton_convolution_same_far_two_jets