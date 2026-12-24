import TOD6_HORIZON_SCREEN_CLM_INJECTIVE
import TOD6_HORIZON_TRUE_EXP_IMMERSION_AT_CENTER_R2
import TOD6_HORIZON_ACTUAL_EXP_ORIENTED_PROJECTION

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_screen_gram_nonnegative
    (B : ChartBilinear) (hSym : ∀ a b, B a b = B b a)
    (T K U V : SpaceTimeModel) (h : HorizonScreenGram B T K U V)
    (x : SpaceModel) :
    0 ≤ B (horizonScreenParameterCLM K U V x) (horizonScreenParameterCLM K U V x) := by
  rcases h with ⟨hKK,hKU,hKV,hUU,hVV,hUV,_⟩
  have hUK := (hSym U K).trans hKU
  have hVK := (hSym V K).trans hKV
  have hVU := (hSym V U).trans hUV
  simp only [horizonScreenParameterCLM_read,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    hKK,hKU,hKV,hUK,hVK,hUU,hVV,hUV,hVU,mul_zero,mul_one,zero_add,add_zero]
  nlinarith only [sq_nonneg (x 1),sq_nonneg (x 2)]

theorem horizon_actual_upper_surface_oriented_projection
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hSym : ∀ a b, chartB G z a b = chartB G z b a)
    (hT : chartB G z (L (eAxis 0)) (L (eAxis 0)) < 0)
    (T K U V : SpaceTimeModel) (h : HorizonScreenGram (chartB G z) T K U V) :
    let W := fun y => A.exp (z,horizonScreenParameterCLM K U V y)
    let W' := fun y => L.symm (W y-z)
    W' 0 = 0 ∧ ContDiffAt ℝ (1+1) W' 0 ∧
      Injective (fderiv ℝ (nullAreaGraphProjection ∘ W') 0) := by
  dsimp only
  let P := horizonScreenParameterCLM K U V
  obtain ⟨h0,hW,hD⟩ := horizon_true_exp_immersion_at_center A P
  change A.exp (z,P 0) = z at h0
  refine ⟨by change L.symm (A.exp (z,P 0)-z) = 0; rw [h0,sub_self,map_zero], L.symm.contDiff.contDiffAt.comp 0 (hW.sub contDiffAt_const),?_⟩
  apply horizon_actual_exp_projection_in_oriented_box G z L hD.differentiableAt
  · rw [hD.fderiv]
    exact horizonScreenParameter_injective_of_gram (chartB G z) hSym T K U V h
  · rwa [h0]
  · intro x
    rw [h0,hD.fderiv]
    exact horizon_screen_gram_nonnegative (chartB G z) hSym T K U V h x

end
end EMClassification
#print axioms EMClassification.horizon_screen_gram_nonnegative
#print axioms EMClassification.horizon_actual_upper_surface_oriented_projection
