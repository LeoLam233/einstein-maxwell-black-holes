import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]

def intervalParamSlot (F : E × ℝ → ℝ) (x : E) (u : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ F (x,u)).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- On a compact affine interval, a jointly C¹ primitive may be
differentiated in its actual finite-dimensional parameter. The
dominating constant comes from the genuine joint written derivative
on a compact parameter rectangle. -/
theorem intervalParam_deriv_jointC1 {F : E × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (x₀ : E) (a b : ℝ) :
    HasFDerivAt (fun x => ∫ t in a..b, F (x,t))
      (∫ t in a..b, intervalParamSlot F x₀ t) x₀ := by
  have hcont : Continuous (fderiv ℝ F) := continuous_iff_continuousAt.mpr (fun z => by
    have hz : ContDiffAt ℝ (0+1) F z := hF.contDiffAt
    exact hz.fderiv_right_succ.continuousAt)
  have hDf : Continuous (fun z : E × ℝ =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    hcont.clm_comp continuous_const
  let C : Set (E × ℝ) := Metric.closedBall x₀ 1 ×ˢ uIcc a b
  have hC : IsCompact C := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨K,hK⟩ := (hC.image hDf.norm).bddAbove
  have hf (x : E) : Continuous (fun t => F (x,t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hD (x : E) : Continuous (intervalParamSlot F x) :=
    hDf.comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=Metric.closedBall x₀ 1) (bound:=fun _ => K)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    ((hf x₀).intervalIntegrable a b) (hD x₀).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx =>
      hK ⟨(x,t),⟨hx,uIoc_subset_uIcc ht⟩,rfl⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun t _ x _ => by
      have hp : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      exact ((hF.differentiable (by decide) _).hasFDerivAt.comp x hp))

end
end EMClassification

#print axioms EMClassification.intervalParam_deriv_jointC1
