import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_KERNEL
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DERIVATIVE_R4

/-! Genuine global derivative bound for N_t for each t>0 and its
axis limit away from the original Newton pole. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_regular_pointwise_clm_price (t : ℝ) (ht : 0<t) (x : SpaceModel) :
    ‖fderiv ℝ (graphNewtonRegular t) x‖≤graphNewtonScale/t := by
  let Q := graphNewtonQ x+t
  have hQ : 0<Q := add_pos_of_nonneg_of_pos (actualNewtonQ_nonnegative x) ht
  have tQ : t≤Q := le_add_of_nonneg_left (actualNewtonQ_nonnegative x)
  have hC : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC ht.le)
  intro u
  rw [Real.norm_eq_abs,(actualNewton_regular_differentiates t ht x u).2,abs_mul,abs_mul,
    abs_of_nonneg hC,abs_of_nonneg (Real.rpow_nonneg hQ.le _)]
  have hx : ‖x‖≤Real.sqrt Q := by
    have h := Real.sqrt_le_sqrt (show ‖x‖^2≤Q from (graphNewtonQ_norm x) ▸
      (le_add_of_nonneg_right ht.le : graphNewtonQ x≤Q))
    simpa only [Real.sqrt_sq (norm_nonneg x)] using h
  have r : Q^(-(3/2):ℝ)*Real.sqrt Q=Q⁻¹ := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hQ,show (-(3/2):ℝ)+1/2= -1 by norm_num,Real.rpow_neg_one]
  have a := (actualNewton_coordinate_dot_le x u).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg u))
  change graphNewtonScale*Q^(-(3/2):ℝ)*|∑ i : Ix3,x i*u i|≤_
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
  calc
    _ = graphNewtonScale*(Q^(-(3/2):ℝ)*Real.sqrt Q)*‖u‖ := by ring
    _ ≤ _ := by
      rw [r,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hQ ht).2 tQ) hC) (norm_nonneg u)

theorem actualNewton_regular_global_lipschitz (t : ℝ) (ht : 0<t) :
    LipschitzWith (Real.toNNReal (graphNewtonScale/t)) (graphNewtonRegular t) := by
  refine lipschitzWith_of_nnnorm_fderiv_le
    (fun x=>(actualNewton_regular_differentiates t ht x 0).1) (fun x=>?_ )
  have h := actualNewton_regular_pointwise_clm_price t ht x
  have hC : 0≤graphNewtonScale/t := by unfold graphNewtonScale; positivity
  rw [←Real.coe_toNNReal _ hC] at h
  exact_mod_cast h

theorem actualNewton_regular_limit_off_pole
    (x : SpaceModel) (hx : x≠0) (i : Ix3) :
    ContinuousAt (fun t=>graphNewtonRegular t x) 0 ∧
      ContinuousAt (fun t=>graphNewtonRegularGradient t x i) 0 ∧
      graphNewtonRegular 0 x=graphNewtonPotential x ∧
      graphNewtonRegularGradient 0 x i=graphNewtonGradient x i := by
  have hQ : 0<graphNewtonQ x := by rw [graphNewtonQ_norm]; positivity
  have C (p : ℝ) : ContinuousAt (fun t : ℝ=>(graphNewtonQ x+t)^p) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simpa only [Pi.add_apply,id_eq,add_zero] using hQ.ne'))
  exact ⟨continuousAt_const.mul (C _),(continuousAt_const.mul (C _)).mul continuousAt_const,
    by simp [graphNewtonRegular,graphNewtonPotential],
    by simp [graphNewtonRegularGradient,graphNewtonGradient]⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_pointwise_clm_price
#print axioms EMClassification.Tod4.actualNewton_regular_global_lipschitz
#print axioms EMClassification.Tod4.actualNewton_regular_limit_off_pole
