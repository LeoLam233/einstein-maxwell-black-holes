import TOD4_SCHAUDER_NEWTON_ACTUAL_NEAR_HOLDER_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_MASS_SLOTS_R4
import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_HESSIAN_TEST_R2

/-! The true Hessian, after subtracting the same value at the
pole on the unit ball, is an ordinary convergent integral plus
the exact δᵢⱼ u(x)/3 term. No singular integration is postulated. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

def graphNewtonSubtractedSource (u : SpaceModel→ℝ) (x y : SpaceModel) : ℝ :=
  u (x-y)-(graphNewtonAnnulus 0 1).indicator (fun _=>u x) y

theorem actualNewton_regular_Hessian_off_pole_slot
    (y : SpaceModel) (hy : y≠0) (i j : Ix3) :
    Tendsto (fun t : ℝ=>graphNewtonRegularHessian t y i j) (𝓝 0)
      (𝓝 (graphNewtonHessian y i j)) := by
  have hq : 0<graphNewtonQ y := by rw [graphNewtonQ_norm]; positivity
  have h0 : ((fun _ : ℝ=>graphNewtonQ y)+(id : ℝ→ℝ)) (0:ℝ)≠0 := by
    change graphNewtonQ y+0≠0
    simpa only [add_zero] using hq.ne'
  have hp (p : ℝ) : ContinuousAt (fun t : ℝ=>(graphNewtonQ y+t)^p) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl h0)
  have hA : ContinuousAt (fun t : ℝ=>graphNewtonRegularHessian t y i j) 0 :=
    continuousAt_const.mul (((hp _).mul continuousAt_const).sub
      (((continuousAt_const.mul (hp _)).mul continuousAt_const).mul continuousAt_const))
  simpa only [graphNewtonRegularHessian,graphNewtonHessian,add_zero] using hA.tendsto

theorem actualNewton_regularization_parameter :
    Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem actualNewton_convolution_subtracted_Hessian_limit
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hK : HasCompactSupport u)
    (x : SpaceModel) (i j : Ix3) :
    Tendsto (fun n : ℕ=>∫ y,graphNewtonRegularHessian (((n:ℝ)+1)⁻¹) y i j*
      graphNewtonSubtractedSource u x y) atTop
      (𝓝 (∫ y,graphNewtonHessian y i j*graphNewtonSubtractedSource u x y)) := by
  let f := graphNewtonSubtractedSource u x
  let t := fun n : ℕ=>((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have A : MeasurableSet (graphNewtonAnnulus 0 1) := (graphNewtonAnnulus_compact 0 1).measurableSet
  let φ := u ∘ graphNewtonReflectAt x
  have cφ : Continuous φ := hu.continuous.comp (graphNewtonReflectAt_isometry x).continuous
  have kφ : HasCompactSupport φ := hK.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding
  have hf : Measurable f := cφ.measurable.sub (measurable_const.indicator A)
  have hφInt : Integrable φ := cφ.integrable_of_hasCompactSupport kφ
  obtain ⟨C,hC⟩ := graphActual_compactSmooth_global_lipschitz u (hu.of_le (by simp)) hK
  let D := 4*graphNewtonScale
  let g : SpaceModel→ℝ := fun y=>graphNewtonNearHolder 1 2 ‖y‖
  have hg : Integrable g := (actualNewton_full_nearHolder_radial 1 2 (by norm_num) (by norm_num)).1
  have hD : 0≤D := by unfold D graphNewtonScale; positivity
  let W := fun y=>D*(C:ℝ)*g y+D*|φ y|
  have hW : Integrable W := (hg.const_mul (D*(C:ℝ))).add (hφInt.abs.const_mul D)
  have hOff : ∀ᵐ y ∂(volume : Measure SpaceModel),y≠0 := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using measure_singleton (0:SpaceModel)
  have hG (y : SpaceModel) : 0≤g y := by
    unfold g graphNewtonNearHolder
    by_cases h : ‖y‖∈Ioo (0:ℝ) 2
    · rw [indicator_of_mem h]; positivity
    · rw [indicator_of_notMem h]
  have hDom (n : ℕ) (y : SpaceModel) (hy : y≠0) :
      ‖graphNewtonRegularHessian (t n) y i j*f y‖≤W y := by
    have hy0 : 0<‖y‖ := norm_pos_iff.mpr hy
    have hKn := actualNewtonRegular_hessian_uniform_near_price (t n) (ht n) y hy i j
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases hAy : y∈graphNewtonAnnulus 0 1
    · have hr : ‖y‖<2 := hAy.2.trans_lt (by norm_num)
      have hVal : f y=u (x-y)-u x := by unfold f graphNewtonSubtractedSource; rw [indicator_of_mem hAy]
      have hSlope : |f y|≤(C:ℝ)*‖y‖ := by
        rw [hVal]
        have h := hC.dist_le_mul (x-y) x
        rw [Real.dist_eq,dist_eq_norm,show (x-y)-x = -y by abel,norm_neg] at h
        exact h
      have hGr : g y=‖y‖^((-3:ℝ)+1) := by
        unfold g graphNewtonNearHolder
        rw [indicator_of_mem (show ‖y‖∈Ioo (0:ℝ) 2 from ⟨hy0,hr⟩)]
        congr 1
        norm_num
      calc
        _ ≤ (D*‖y‖^(-3:ℝ))*((C:ℝ)*‖y‖) :=
          mul_le_mul hKn hSlope (abs_nonneg _) (mul_nonneg hD (Real.rpow_nonneg hy0.le _))
        _ = D*(C:ℝ)*g y := by
          rw [hGr,Real.rpow_add hy0,Real.rpow_one]
          ring
        _ ≤ W y := le_add_of_nonneg_right (mul_nonneg hD (abs_nonneg _))
    · have hu1 : 1≤‖y‖ := (lt_of_not_ge (fun h : ‖y‖≤1=>hAy ⟨hy0.le,h⟩)).le
      have hSmall : ‖y‖^(-3:ℝ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      have hVal : f y=φ y := by unfold f graphNewtonSubtractedSource φ; rw [indicator_of_notMem hAy,sub_zero]; rfl
      rw [hVal]
      exact (mul_le_mul_of_nonneg_right (hKn.trans (mul_le_of_le_one_right hD hSmall)) (abs_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hD C.coe_nonneg) (hG y)))
  change Tendsto (fun n : ℕ=>∫ y,graphNewtonRegularHessian (t n) y i j*f y) atTop _
  apply tendsto_integral_of_dominated_convergence W
  · intro n
    exact ((actualNewton_regular_hessian_continuous (t n) (ht n) i j).measurable.mul hf).aestronglyMeasurable
  · exact hW
  · intro n
    exact hOff.mono (hDom n)
  · filter_upwards [hOff] with y hy
    exact ((actualNewton_regular_Hessian_off_pole_slot y hy i j).comp actualNewton_regularization_parameter).mul
      (tendsto_const_nhds (x:=f y))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_regular_Hessian_off_pole_slot
#print axioms EMClassification.Tod4.actualNewton_regularization_parameter
#print axioms EMClassification.Tod4.actualNewton_convolution_subtracted_Hessian_limit