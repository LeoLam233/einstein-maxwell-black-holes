import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_null_shape_vanishes_implies_immersion_tangent
    (G : Cov2) (W : SpaceModel → SpaceTimeModel) (k : SpaceTimeModel → SpaceTimeModel)
    {x : SpaceModel} (hW : ContDiffAt ℝ (1+1) W x)
    (hk : DifferentiableAt ℝ k (W x)) (hConn : MetricConnectionAt G (W x))
    (hNormal : ∀ᶠ y in 𝓝 x, ∀ a, chartB G (W y) (k (W y)) (fderiv ℝ W y a) = 0)
    (hShape : ∀ a b : SpaceModel,
      chartB G (W x) (fderiv ℝ k (W x) (fderiv ℝ W x a) +
        chartGamma G (W x) (fderiv ℝ W x a) (k (W x))) (fderiv ℝ W x b) = 0) :
    ∀ a b : SpaceModel,
      chartB G (W x) (k (W x)) (immersionSecond G W x a b) = 0 := by
  intro a b
  let γ := fun t : ℝ => x+t • a
  have hγ₀ : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  let c := W ∘ γ
  have hc : HasDerivAt c (fderiv ℝ W x a) 0 :=
    (hW.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hc₀ : c 0 = W x := congrArg W hγ₀
  let u := k ∘ c
  have hu : HasDerivAt u (fderiv ℝ k (W x) (fderiv ℝ W x a)) 0 :=
    hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  let v := fun t => fderiv ℝ W (γ t) b
  have hv : HasDerivAt v (fderiv ℝ (fderiv ℝ W) x a b) 0 := by
    have hD := hW.fderiv_right_succ.differentiableAt (by norm_num)
    have hF := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    exact hF.clm_apply (hasDerivAt_const 0 b) |>.congr_deriv (by simp)
  have hD := hConn.pair_deriv hc hc₀ hu hv
  have hEq : (fun t => chartB G (c t) (u t) (v t)) =ᶠ[𝓝 0] 0 := by
    have hT : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ hγ.continuousAt.tendsto
    exact (hT.eventually hNormal).mono (fun t ht => ht b)
  have hD₀ := hD.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hEq)
  simp only [u,v,Function.comp_apply,hc₀,hγ₀] at hD₀
  rw [immersionSecond_apply]
  linarith only [hD₀,hShape a b]

end
end EMClassification
#print axioms EMClassification.horizon_null_shape_vanishes_implies_immersion_tangent
