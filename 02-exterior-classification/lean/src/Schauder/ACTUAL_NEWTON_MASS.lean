import TOD4_SCHAUDER_NEWTON_ACTUAL_HOLDER_STRONG_L2_R2

/-! The mass of the actual smooth Hessian and the scalar mollified
datum pays the L² hypotheses of the compact H² comparison.
No unverified bounded operator on unweighted L² is assumed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_memLp_two_of_integrable_square
    (f : SpaceModel→ℝ) (hm : AEStronglyMeasurable f (volume : Measure SpaceModel))
    (I : Integrable (fun x=>(f x)^2) volume) : MemLp f 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simpa only [Real.norm_eq_abs,sq_abs] using I

theorem actualGraph_compact_continuous_memLp_two
    (f : SpaceModel→ℝ) (h : Continuous f) (k : HasCompactSupport f) :
    MemLp f 2 volume := by
  apply actualGraph_memLp_two_of_integrable_square f h.measurable.aestronglyMeasurable
  exact (h.pow 2).integrable_of_hasCompactSupport (by
    simp only [pow_two]
    exact k.mul_right)

theorem actualNewton_smooth_compact_output_memLp_two
    (f : SpaceModel→ℝ) (h : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    (S : ℝ) (hS : 0<S) (supp : tsupport f⊆closedBall (0:SpaceModel) S) (i j : Ix3) :
    MemLp (fun x=>graphCoreHessian (graphNewtonConvolution f) x i j) 2 volume := by
  let H := fun x=>graphCoreHessian (graphNewtonConvolution f) x i j
  let T := 2*S
  let B := closedBall (0:SpaceModel) T
  have hT : 0<T := by dsimp only [T]; positivity
  have c : Continuous H := (graphCoreHessian_smooth _ (actualNewton_convolution_smooth f k h) i j).continuous
  have Hnear : Integrable (B.indicator (fun x=>H x^2)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  let C := (∫ y,|f y|)*32*graphNewtonScale
  have hC : 0≤C := by
    unfold C graphNewtonScale
    positivity
  let D := fun x : SpaceModel=>C^2*(Ioi T).indicator (fun r=>((r^3)⁻¹)^2) ‖x‖
  have iD : Integrable D volume := (actualNewton_far_squared_radial_exact T hT).const_mul _
  apply actualGraph_memLp_two_of_integrable_square H c.measurable.aestronglyMeasurable
  refine (Hnear.add iD).mono' (c.pow 2).aestronglyMeasurable (Eventually.of_forall (fun x=>?_))
  change ‖H x^2‖≤B.indicator (fun y=>H y^2) x+D x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x∈B
  · rw [indicator_of_mem hx]
    have hx' : ‖x‖∉Ioi T := fun h=>h.not_ge (by simpa only [B,mem_closedBall,dist_zero_right] using hx)
    simp only [D,indicator_of_notMem hx',mul_zero,add_zero,le_rfl]
  · have hx' : T<‖x‖ := by simpa only [B,mem_closedBall,dist_zero_right,not_le] using hx
    have P := (actualNewton_convolution_same_far_two_jets f h k x S hS hx' supp).2.2 i j
    change |H x|≤_ at P
    have P' : |H x|≤C*(‖x‖^3)⁻¹ := P.trans_eq (by
      unfold C
      rw [show (‖x‖/2)^3=‖x‖^3/8 by ring,inv_div,div_eq_mul_inv]
      ring)
    have q := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)))).2 P'
    simp only [indicator_of_notMem hx,zero_add,D,indicator_of_mem (show ‖x‖∈Ioi T from hx')]
    rw [sq_abs,mul_pow] at q
    exact q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_memLp_two_of_integrable_square
#print axioms EMClassification.Tod4.actualGraph_compact_continuous_memLp_two
#print axioms EMClassification.Tod4.actualNewton_smooth_compact_output_memLp_two
