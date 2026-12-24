import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_HOLDER_R9
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_TAIL_R3

/-! Uniform supremum of the same compensated Hessian on a fixed
source support. No derivative of the Hölder input is used. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_compensated_Hessian_supremum
    (u : SpaceModel→ℝ) (hu : Continuous u) (hK : HasCompactSupport u)
    (α B C : ℝ) (hα : 0<α) (hB : 0≤B) (hU : ∀ y,|u y|≤B) (hC : 0≤C)
    (hH : ∀ y z,|u y-u z|≤C*‖y-z‖^α) (x : SpaceModel) (i j : Ix3) :
    |actualNewtonCompensatedHessian u x i j|≤
      4*C*((2:ℝ)^α/α)+4*graphNewtonScale*(∫ y,|u y|)+B/3 := by
  let Q := closedBall (0:SpaceModel) 1
  let k := fun y=>graphNewtonHessian y i j
  let F := fun y=>k y*(u (x-y)-u x)
  let G := fun y=>k y*u (x-y)
  have mQ : MeasurableSet Q := measurableSet_closedBall
  have hκ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have near (y : SpaceModel) : |u (x-y)-u x|≤C*‖y‖^α := by
    have h := hH (x-y) x
    rwa [show x-y-x= -y by abel,norm_neg] at h
  have Near := actualNewton_Hessian_near_closed_price u hu.measurable x α 1 C
    hα one_pos hC near i j
  have I : Integrable (fun y=>|u (x-y)|) (volume : Measure SpaceModel) :=
    (((hu.comp (graphNewtonReflectAt_isometry x).continuous).abs).integrable_of_hasCompactSupport
      (hK.comp_isClosedEmbedding (graphNewtonReflectAt_isometry x).isClosedEmbedding).norm)
  have hG : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict Qᶜ,
      |G y|≤(4*graphNewtonScale)*|u (x-y)| := by
    filter_upwards [ae_restrict_mem mQ.compl] with y hy
    have hd : 1<‖y‖ := by simpa only [Q,mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hy
    have h₀ : 0<‖y‖ := one_pos.trans hd
    have H := actualNewton_hessian_size y i j (norm_pos_iff.mp h₀)
    rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(3/2):ℝ)= -3 by norm_num,
      Real.rpow_neg h₀.le,
      show ‖y‖^(3:ℝ)=‖y‖^(3:ℕ) from Real.rpow_natCast ‖y‖ 3] at H
    have p : (‖y‖^3)⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith only [hd,pow_nonneg h₀.le 2])
    have hb : |k y|≤4*graphNewtonScale :=
      H.trans ((mul_le_mul_of_nonneg_left p (by positivity)).trans_eq (mul_one _))
    unfold G
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have GI : IntegrableOn G Qᶜ :=
    ((I.const_mul (4*graphNewtonScale)).integrableOn).mono'
      ((actualNewton_Hessian_slot_measurable i j).mul
        (hu.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (hG.mono (fun y h=>by simpa only [Real.norm_eq_abs] using h))
  have GF : (∫ y in Qᶜ,|G y|)≤(4*graphNewtonScale)*(∫ y,|u y|) := by
    have v := integral_mono_ae GI.abs (I.const_mul (4*graphNewtonScale)).integrableOn hG
    have X : (∫ y in Qᶜ,4*graphNewtonScale*|u (x-y)|)≤
        ∫ y in Set.univ,4*graphNewtonScale*|u (x-y)| :=
      setIntegral_mono_set (I.const_mul _).integrableOn
        (Eventually.of_forall (fun y=>by positivity))
        (Eventually.of_forall (fun y (_ : y∈Qᶜ)=>mem_univ y))
    rw [setIntegral_univ] at X
    have M : (∫ y,4*graphNewtonScale*|u (x-y)|)=4*graphNewtonScale*(∫ y,|u y|) := by
      rw [integral_const_mul,actualNewton_reflect_integral_abs]
    rw [M] at X
    exact v.trans X
  have E : (fun y=>k y*graphNewtonSubtractedSource u x y)=fun y=>Q.indicator F y+Qᶜ.indicator G y := by
    funext y
    have A : y∈graphNewtonAnnulus 0 1 ↔ y∈Q := by
      change (0≤‖y‖ ∧ ‖y‖≤1)↔y∈closedBall (0:SpaceModel) 1
      simp only [mem_closedBall,dist_zero_right,norm_nonneg,true_and]
    by_cases hy : y∈Q
    · have hn : y∉Qᶜ := fun h=>(show y∉Q from h) hy
      rw [indicator_of_mem hy,indicator_of_notMem hn,add_zero,
        graphNewtonSubtractedSource,indicator_of_mem (A.mpr hy)]
    · rw [indicator_of_notMem hy,indicator_of_mem hy,zero_add,
        graphNewtonSubtractedSource,indicator_of_notMem (fun h=>hy (A.mp h)),sub_zero]
  have Iq := (integrable_indicator_iff mQ).2 Near.1
  have Ig := (integrable_indicator_iff mQ.compl).2 GI
  have Ieq : (∫ y,k y*graphNewtonSubtractedSource u x y)=(∫ y in Q,F y)+(∫ y in Qᶜ,G y) := by
    rw [E,integral_add Iq Ig,integral_indicator mQ,integral_indicator mQ.compl]
  have nAbs (Y : Set SpaceModel) (f : SpaceModel→ℝ) : |∫ y in Y,f y|≤∫ y in Y,|f y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ:=(volume : Measure SpaceModel).restrict Y) f
  have hm : |(if i=j then (1/3:ℝ) else 0)*u x|≤B/3 := by
    split_ifs with h
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
      exact (mul_le_mul_of_nonneg_left (hU x) (by norm_num)).trans_eq (by ring)
    · simp only [zero_mul,abs_zero]
      positivity
  unfold actualNewtonCompensatedHessian
  change |(∫ y,k y*graphNewtonSubtractedSource u x y)+(if i=j then (1/3:ℝ) else 0)*u x|≤_
  rw [Ieq]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add ((nAbs Q F).trans (by simpa only [mul_one] using Near.2))
      ((nAbs Qᶜ G).trans GF)) hm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_compensated_Hessian_supremum
