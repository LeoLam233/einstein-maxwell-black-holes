import TOD4_SCHAUDER_NEWTON_ACTUAL_SHIFTED_TRUNCATION
import TOD4_SCHAUDER_NEWTON_ACTUAL_NEAR_HOLDER_R3

/-! The original Newton kernel cancels also on a half-open
annulus. The one omitted sphere has zero kernel integral by
the already computed exact radial shell measure. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_Hessian_single_sphere_integral_zero
    (r : ℝ) (hr : 0<r) (i j : Ix3) :
    (∫ y in graphNewtonAnnulus r r,graphNewtonHessian y i j)=0 := by
  let S := graphNewtonAnnulus r r
  let F := fun y=>graphNewtonHessian y i j
  let g := graphNewtonShellPrice r r
  let A := 4*graphNewtonScale
  have iF : IntegrableOn F S := actualNewtonHessian_integrable_annulus r r hr i j
  have hG := actualNewton_shell_rpow_integral r r hr le_rfl
  have mS : MeasurableSet S := (graphNewtonAnnulus_compact r r).measurableSet
  have M : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict S,|F y|≤A*g y := by
    filter_upwards [ae_restrict_mem mS] with y hy
    have hy0 : y≠0 := norm_pos_iff.mp (hr.trans_le hy.1)
    have b := actualNewton_hessian_size y i j hy0
    rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(3/2):ℝ)= -3 by norm_num] at b
    change |F y|≤A*S.indicator (fun z=>‖z‖^(-3:ℝ)) y
    rwa [indicator_of_mem hy]
  have h0 : (∫ y in S,A*g y)=0 := by
    rw [integral_const_mul]
    change A*(∫ y in S,S.indicator (fun z=>‖z‖^(-3:ℝ)) y)=0
    rw [setIntegral_indicator mS,inter_self,←integral_indicator mS]
    change A*(∫ y,g y)=0
    rw [hG.2,div_self hr.ne',Real.log_one,mul_zero,mul_zero]
  have b := integral_mono_ae iF.abs (hG.1.const_mul A).integrableOn M
  rw [h0] at b
  have k := norm_integral_le_integral_norm (μ:=(volume : Measure SpaceModel).restrict S) F
  simp only [Real.norm_eq_abs] at k
  exact abs_eq_zero.mp (le_antisymm (k.trans b) (abs_nonneg _))

theorem actualNewton_Hessian_halfopen_annulus_cancellation
    (a R : ℝ) (ha : 0<a) (hR : a≤R) (i j : Ix3) :
    (∫ y in graphNewtonCenteredOpenClosedAnnulus 0 a R,graphNewtonHessian y i j)=0 := by
  let S := graphNewtonCenteredOpenClosedAnnulus 0 a R
  let C := graphNewtonAnnulus a a
  let T := graphNewtonAnnulus a R
  let F := fun y=>graphNewtonHessian y i j
  have hI : IntegrableOn F T := actualNewtonHessian_integrable_annulus a R ha i j
  have hS : S⊆T := by
    intro y hy
    change a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R at hy
    rw [sub_zero] at hy
    exact ⟨hy.1.le,hy.2⟩
  have hC : C⊆T := fun y p=>⟨p.1,p.2.trans hR⟩
  have sep : Disjoint S C := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    change a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R at hy
    rw [sub_zero] at hy
    exact (not_lt_of_ge hz.2) hy.1
  have Eq : S∪C=T := by
    ext y
    constructor
    · rintro (hy|hy)
      · exact hS hy
      · exact hC hy
    · intro hy
      by_cases e : a<‖y‖
      · left
        change a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R
        rw [sub_zero]
        exact ⟨e,hy.2⟩
      · exact Or.inr ⟨hy.1,le_of_not_gt e⟩
  have H := setIntegral_union sep (graphNewtonAnnulus_compact a a).measurableSet
    (hI.mono_set hS) (hI.mono_set hC)
  rw [Eq,actualNewtonHessian_annulus_cancellation a R ha i j,
    actualNewton_Hessian_single_sphere_integral_zero a ha i j,add_zero] at H
  exact H.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_Hessian_single_sphere_integral_zero
#print axioms EMClassification.Tod4.actualNewton_Hessian_halfopen_annulus_cancellation
