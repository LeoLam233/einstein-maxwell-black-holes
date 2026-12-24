import TOD4_HORIZONTAL_CONTACT_ACTUAL_WEAK_SIGN_R2
import TOD6_HORIZON_LOG_WEAK_ROUGH_WITH_SOURCE_R2
import TOD6_HORIZON_COMPACT_LIPSCHITZ_FDERIV_MEMLP_R3

/-! Same physical contact flux accepts the actual nonnegative
Lipschitz test required by the log estimate, including the bounded
dq drift. No differentiability assumption on the test survives. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualHorizontal_contact_IBP_lipschitz_test
    (F φ : SpaceModel→ℝ) (e : SpaceModel) (C D : NNReal)
    (hF : LipschitzWith C F) (hp : LipschitzWith D φ)
    (hK : HasCompactSupport φ) :
    (∫ x,fderiv ℝ F x e*φ x)= -(∫ x,F x*fderiv ℝ φ x e) := by
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ:=(volume : Measure SpaceModel)) hF hp hK e
  have e₁ : (fun x=>lineDeriv ℝ F x e*φ x) =ᵐ[(volume : Measure SpaceModel)]
      (fun x=>fderiv ℝ F x e*φ x) := by
    filter_upwards [hF.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hFx
    rw [hFx.lineDeriv_eq_fderiv]
  have e₂ : (fun x=>lineDeriv ℝ φ x (-e)*F x) =ᵐ[(volume : Measure SpaceModel)]
      (fun x=> -(F x*fderiv ℝ φ x e)) := by
    filter_upwards [hp.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hpx
    rw [hpx.lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm]
  rw [integral_congr_ae e₁,integral_congr_ae e₂,integral_neg] at h
  exact h

theorem actualHorizontal_contact_rough_weak_divergence
    (F : SpaceModel→Ix3→ℝ) (L φ : SpaceModel→ℝ)
    (axis : Ix3→SpaceModel) (U : Set SpaceModel) (K : Set SpaceModel) (hK : IsCompact K)
    (hKU : K⊆U) (C : Ix3→NNReal) (D : NNReal)
    (hF : ∀ i,LipschitzWith (C i) (fun y=>F y i))
    (hFC : ∀ i,HasCompactSupport (fun y=>F y i))
    (hR : ∀ i,ContDiff ℝ 1 (fun y=>F y i))
    (hL : Continuous L)
    (hφ : LipschitzWith D φ) (hSupp : tsupport φ⊆K) (hφ0 : ∀ y,0≤φ y)
    (hRight : ∀ y∈U,(∑ i : Ix3,fderiv ℝ (fun z=>F z i) y (axis i))≤L y) :
    0 ≤ ∫ y,(∑ i : Ix3,F y i*fderiv ℝ φ y (axis i))+L y*φ y := by
  have hφC : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hSupp
  have hF₁ (i : Ix3) : Integrable (fun y=>fderiv ℝ (fun z=>F z i) y (axis i)*φ y) := by
    have C₁ : Continuous (fun y=>fderiv ℝ (fun z=>F z i) y (axis i)) :=
      ((hR i).fderiv_right (m:=0) (by simp)).continuous.clm_apply continuous_const
    exact (C₁.mul hφ.continuous).integrable_of_hasCompactSupport hφC.mul_left
  have hF₂ (i : Ix3) : Integrable (fun y=>F y i*fderiv ℝ φ y (axis i)) := by
    let Cᵢ := (D:ℝ)*‖axis i‖
    have hFᵢ : Integrable (fun y=>F y i) (volume : Measure SpaceModel) :=
      (hF i).continuous.integrable_of_hasCompactSupport (hFC i)
    have hI := hFᵢ.norm.const_mul Cᵢ
    have hM : AEStronglyMeasurable (fun y=>fderiv ℝ φ y (axis i)) (volume : Measure SpaceModel) :=
      ((ContinuousLinearMap.apply ℝ ℝ (axis i)).continuous.measurable.comp (measurable_fderiv ℝ φ)).aestronglyMeasurable
    apply hI.mono' ((hF i).continuous.aestronglyMeasurable.mul hM)
    filter_upwards [] with y
    change ‖F y i*fderiv ℝ φ y (axis i)‖≤Cᵢ*‖F y i‖
    rw [norm_mul]
    have b : ‖fderiv ℝ φ y (axis i)‖≤Cᵢ :=
      ((fderiv ℝ φ y).le_opNorm (axis i)).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ (x₀:=y) hφ) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hFSum : Integrable (fun y=>∑ i : Ix3,F y i*fderiv ℝ φ y (axis i)) :=
    integrable_finsetSum _ (fun i _=>hF₂ i)
  have hL' : Integrable (fun y=>L y*φ y) :=
    (hL.mul hφ.continuous).integrable_of_hasCompactSupport hφC.mul_left
  have hDiv' : Integrable (fun y=>(∑ i : Ix3,fderiv ℝ (fun z=>F z i) y (axis i))*φ y) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _=>hF₁ i)
  have hD := integral_mono hDiv' hL' (fun y=>by
    by_cases hy : φ y=0
    · simp only [hy,mul_zero,le_refl]
    · exact mul_le_mul_of_nonneg_right (hRight y (hKU (hSupp (subset_tsupport φ hy)))) (hφ0 y))
  have hIBP : (∫ y,(∑ i : Ix3,fderiv ℝ (fun z=>F z i) y (axis i))*φ y) =
      -(∫ y,∑ i : Ix3,F y i*fderiv ℝ φ y (axis i)) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _=>hF₁ i),integral_finsetSum _ (fun i _=>hF₂ i),←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _=>actualHorizontal_contact_IBP_lipschitz_test
      (fun y=>F y i) φ (axis i) (C i) D (hF i) hφ hφC)
  rw [hIBP] at hD
  rw [integral_add hFSum hL']
  linarith only [hD]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_contact_IBP_lipschitz_test
#print axioms EMClassification.Tod4.actualHorizontal_contact_rough_weak_divergence
