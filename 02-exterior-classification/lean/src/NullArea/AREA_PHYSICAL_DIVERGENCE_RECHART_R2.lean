import NULL_AREA_DIVERGENCE_TRACE_R2
import RAY_ACTUAL_PHASE_JET_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The physical covariant derivative of a vector field is conjugate
under its actual chart transition. The second derivative of the chart
is exactly the term in ConnectionMap, not a new condition on V. -/
theorem chartCovariantVectorSlot_rechart {G G' : Cov2}
    {F V V' : SpaceTimeModel → SpaceTimeModel} {z : SpaceTimeModel}
    (hF : ContDiffAt ℝ (1+1) F z) (hConn : ConnectionMap G G' F z)
    (hV : DifferentiableAt ℝ V z) (hV' : DifferentiableAt ℝ V' (F z))
    (hVread : V' ∘ F =ᶠ[𝓝 z] (fun y => fderiv ℝ F y (V y)))
    (v : SpaceTimeModel) :
    chartCovariantVectorSlot G' V' (F z) (fderiv ℝ F z v) =
      fderiv ℝ F z (chartCovariantVectorSlot G V z v) := by
  let J := fderiv ℝ F z
  have hV₀ : V' (F z) = J (V z) := hVread.self_of_nhds
  have hDf := hF.fderiv_right_succ.differentiableAt (by decide)
  have hd := (hDf.hasFDerivAt.clm_apply hV.hasFDerivAt)
  have hp := hV'.hasFDerivAt.comp z (hF.differentiableAt (by decide)).hasFDerivAt
  have he := (hp.congr_of_eventuallyEq hVread.symm).unique hd
  have hD : fderiv ℝ V' (F z) (J v) =
      (fderiv ℝ (fderiv ℝ F) z v) (V z) + J (fderiv ℝ V z v) := by
    have hh := congrArg (fun L : SpaceTimeModel →L[ℝ] SpaceTimeModel => L v) he
    change fderiv ℝ V' (F z) (J v) =
      J (fderiv ℝ V z v) + (fderiv ℝ (fderiv ℝ F) z v) (V z) at hh
    exact hh.trans (add_comm _ _)
  rw [chartCovariantVectorSlot_apply,chartCovariantVectorSlot_apply,show fderiv ℝ F z = J from rfl,
    hD,hV₀,map_add,add_comm _ (J (fderiv ℝ V z v)),add_assoc]
  rw [show (fderiv ℝ (fderiv ℝ F) z v) (V z) + chartGamma G' (F z) (J v) (J (V z)) =
    J (chartGamma G z v (V z)) from hConn v (V z)]

/-- Divergence is a genuine scalar under the same physical rechart. -/
theorem chartVectorDivergence_rechart {G G' : Cov2}
    {F V V' : SpaceTimeModel → SpaceTimeModel} {z : SpaceTimeModel}
    (hF : ContDiffAt ℝ (1+1) F z) (hConn : ConnectionMap G G' F z)
    (hV : DifferentiableAt ℝ V z) (hV' : DifferentiableAt ℝ V' (F z))
    (hVread : V' ∘ F =ᶠ[𝓝 z] (fun y => fderiv ℝ F y (V y)))
    (J : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (hJ : J.toContinuousLinearMap = fderiv ℝ F z) :
    chartVectorDivergence G' V' (F z) = chartVectorDivergence G V z := by
  apply chartVectorDivergence_of_covariant_conjugate G G' V V' z (F z) hV hV' J
  intro v
  have h := chartCovariantVectorSlot_rechart hF hConn hV hV' hVread v
  rw [← hJ] at h
  exact h

end
end EMClassification
#print axioms EMClassification.chartCovariantVectorSlot_rechart
#print axioms EMClassification.chartVectorDivergence_rechart
