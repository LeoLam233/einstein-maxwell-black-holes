import TOD4_GRAPH_APPENDIX_ACTUAL_LOCAL_LINEAR_H1_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_C1_PHYSICAL_LINEAR_FAMILY_R3
import integration_tod3.SpinActualDifferenceWeakL2
import integration_tod3.SpinActualPeriodCellPoincare

/-! The quantitative L² price for the same graph quotients is the
true weak Hessian of the original graph. Localization only changes
the gradient away from the actual test domain. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_original_weak_Hessian_from_quotient_gradients
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (x : SpaceModel) (r E : ℝ) (hE : 0≤E) (e a : SpaceModel) (ha : ‖a‖=1)
    (η : SpaceModel→ℝ) (ηc : HasCompactSupport η) (ηm : Measurable η) (ηB : ∀ y,|η y|≤1)
    (h : ℕ→ℝ) (hn : ∀ n,h n≠0) (h₀ : Tendsto h atTop (𝓝 0))
    (hη : ∀ n y,y∈ball x r→η y=1 ∧ η (y+h n • e)=1)
    (pay : ∀ n,(∫ y in ball x r,‖fderiv ℝ (actualGraphDifferenceQuotient u e (h n)) y‖^2)≤E) :
    let Ω : Opens SpaceModel := ⟨ball x r,isOpen_ball⟩
    let ν := (volume : Measure SpaceModel).restrict Ω
    ∃ g : Lp ℝ 2 ν,‖g‖≤Real.sqrt E ∧
    ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ →
      (∫ y,φ y*g y ∂ν)= -(∫ y,chartDirectional e φ y*fderiv ℝ u y a) := by
  intro Ω ν
  let U := fun y=>η y*fderiv ℝ u y a
  have Um : Measurable U := ηm.mul (measurable_fderiv_apply_const ℝ u a)
  have Bu (y : SpaceModel) : |U y|≤(L:ℝ) := by
    unfold U
    rw [abs_mul,←Real.norm_eq_abs (fderiv ℝ u y a)]
    have H := (ContinuousLinearMap.le_opNorm (fderiv ℝ u y) a).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))
    rw [ha,mul_one] at H
    exact (mul_le_mul (ηB y) H (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
  let K := tsupport η
  have Ku : IsCompact K := ηc
  have Uo : U=K.indicator U := by
    funext x
    by_cases hk : x∈K
    · exact (indicator_of_mem hk _).symm
    · rw [indicator_of_notMem hk]
      change η x*(fderiv ℝ u x) a=0
      simp only [show η x=0 from image_eq_zero_of_notMem_tsupport hk,zero_mul]
  have Ui : Integrable U volume := by
    have c : IntegrableOn (fun _ : SpaceModel=>(L:ℝ)) K volume :=
      continuous_const.continuousOn.integrableOn_compact Ku
    rw [Uo]
    apply (integrable_indicator_iff isClosed_closure.measurableSet).2
    exact c.mono' Um.aestronglyMeasurable (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using Bu y))
  let w := fun n=>actualGraphDifferenceQuotient u e (h n)
  let D := fun n=>actualChartDifference U e (h n)
  have dM (n : ℕ) : Measurable (D n) := by
    unfold D actualChartDifference
    exact ((Um.comp (measurable_id.add measurable_const)).sub Um).div measurable_const
  have aE (n : ℕ) : D n=ᵐ[ν] fun y=>fderiv ℝ (w n) y a := by
    have O := hu.ae_differentiableAt (μ:=(volume : Measure SpaceModel))
    have S := (measurePreserving_add_left (volume : Measure SpaceModel) (h n • e)).quasiMeasurePreserving.ae O
    have S' : ∀ᵐ y ∂(volume : Measure SpaceModel),DifferentiableAt ℝ u (y+h n • e) := by
      simpa only [add_comm (h n • e)] using S
    filter_upwards [ae_restrict_of_ae O,ae_restrict_of_ae S',ae_restrict_mem measurableSet_ball] with y p q hy
    obtain ⟨η₁,η₂⟩ := hη n y hy
    change D n y=fderiv ℝ (actualGraphDifferenceQuotient u e (h n)) y a
    rw [actualGraph_difference_quotient_same_gradient u y e (h n) p q]
    change (η (y+h n • e)*fderiv ℝ u (y+h n • e) a-η y*fderiv ℝ u y a)/h n=_
    rw [η₁,η₂,one_mul,one_mul]
  have dI (n : ℕ) : Integrable (fun y=>‖D n y‖^2) ν := by
    have H := actualGraph_square_gradient_integrableOn_ball (w n) _
      (actualGraph_difference_quotient_lipschitz u L hu e (h n)) x r
    exact H.mono' ((dM n).aestronglyMeasurable.norm.pow 2)
      ((aE n).mono (fun y eq=>by
        rw [eq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [ha,mul_one] using ContinuousLinearMap.le_opNorm (fderiv ℝ (w n) y) a))
  have dL (n : ℕ) : MemLp (D n) 2 ν := (memLp_two_iff_integrable_sq_norm
    (dM n).aestronglyMeasurable).2 (dI n)
  have bound (n : ℕ) : ‖(dL n).toLp (D n)‖≤Real.sqrt E := by
    have H := actualGraph_square_gradient_integrableOn_ball (w n) _
      (actualGraph_difference_quotient_lipschitz u L hu e (h n)) x r
    have P := integral_mono_ae (dI n) H ((aE n).mono (fun y eq=>by
      change ‖D n y‖^2≤‖fderiv ℝ (w n) y‖^2
      rw [eq]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [ha,mul_one] using ContinuousLinearMap.le_opNorm (fderiv ℝ (w n) y) a))
    have DQ := P.trans (pay n)
    rw [←EMClassification.Tod3.SpinWeak.actual_Lp_norm_sq_integral (dL n)] at DQ
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    simpa only [Real.sq_sqrt hE] using DQ
  obtain ⟨g,hg,weak⟩ := actual_bounded_difference_weak_L2_derivative Ω U Ui e h hn h₀ dL
    (Real.sqrt E) (Real.sqrt_nonneg _) bound
  refine ⟨g,hg,?_⟩
  intro φ hφ
  have E' : (∫ y,chartDirectional e φ y*U y)=(∫ y,chartDirectional e φ y*fderiv ℝ u y a) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : y∈ball x r
    · simp only [U,(hη 0 y hy).1,one_mul]
    · have dz : fderiv ℝ φ y=0 := image_eq_zero_of_notMem_tsupport
        (fun p=>hy (hφ.2.2 (tsupport_fderiv_subset ℝ p)))
      simp only [chartDirectional,dz,zero_apply,zero_mul]
  rw [tested_integral_restrict_to_chart hφ g,weak φ hφ,E']

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_weak_Hessian_from_quotient_gradients
