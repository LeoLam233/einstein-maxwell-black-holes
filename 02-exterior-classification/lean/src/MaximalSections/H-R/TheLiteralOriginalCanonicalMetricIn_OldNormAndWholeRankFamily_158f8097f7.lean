import C30RSeatHorizontalSourceClock
import C30RSeatHorizontalGlobalTensor
import C30RSeatHorizontalLorentz
import C30RSeatHorizontalPhysicalFloors

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- A retained actual stationary chart reads a common raw old matrix.
Its genuine canonical family is the exact rank family from that
same matrix; the scalar and both positive factors are those of the
same original Ernst input, not chosen independently of the filling. -/
theorem c30rTod5_the_actual_original_retained_stationary_metric_pays_its_strict_old_Killing_norm_and_same_closed_positive_rank_deformation
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (p:C30RBase H)(z:SpaceTimeModel)(inside:c30rInsideSource H p z)
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (G:ℝ→Matrix Ix4 Ix4 ℝ)(δ:ℝ)(d0:0≤δ)(d1:δ≤1)
    (read:∀s∈Icc δ 1,G s=c30rGSharpFromOriginal N Qe p s z):
    sharpNorm (G 1) stationTime<1∧
      ∀s∈Icc δ (1:ℝ),∃ (a ell:ℝ),0<a∧ell∈Icc (0:ℝ) 1∧
        G s=horizontalSharpMetric (G 1) stationTime ell a:=by
  let x:=c30rSourceRoom N p z
  have hx:x∈H.outside:=by unfold x c30rSourceRoom;exact Subtype.property _
  have g1:G 1=c30rSourceMetric N p z:=by
    rw [read 1 ⟨d1,le_rfl⟩]
    ext i j
    rw [c30rEveryChartReadsSameSharpGlobalTensor N Qe p 1 z inside i j,c30rSharpIdentityAtOriginalParameter]
    rfl
  have f:c30rOriginalF H x<1:=gap x hx
  refine ⟨by rw [g1,c30rSourceMetricClock N p z inside];exact f,?_⟩
  intro s hs
  have ss:s∈Icc (0:ℝ) 1:=⟨d0.trans hs.1,hs.2⟩
  have pay:=c30rPhysicalLUniformFloor N Qe p z f
  have Lp:0<c30rSourceL N Qe p s z:=pay.1.trans_le (pay.2 s ss).2
  have hD:=c30rPhysicalDenominator_interval_floor Qe s ss.1 ss.2 x
    (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Qe x f)
  have dp:0<actualPhysicalD H Qe.a Qe.b Qe.ψ s x:=(sq_pos_of_pos hD.1).trans_le hD.2.2.1
  refine ⟨(c30rSourceL N Qe p s z)^(-(2/3):ℝ)*actualPhysicalD H Qe.a Qe.b Qe.ψ s x,
    c30rSourceLambda s,mul_pos (Real.rpow_pos_of_pos Lp _) dp,c30rLambda_price s ss,?_⟩
  rw [read s hs,g1]
  rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_retained_stationary_metric_pays_its_strict_old_Killing_norm_and_same_closed_positive_rank_deformation
