import C30RTod5TheOriginalUnroundedBarrierHeightAndItsActualRescaledClockDifferOnlyByTheSameStationaryConstant
import C30RTod5TheActualNormalizedTwoPowerBarriersWithTheirTrueAffineClockGermsPayBothStrictSignsOfTheSameOriginalWrittenHeightsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The physical height in a deep ratio room is one scalar power of
the true physical radius. Its literal normalized writer supplies
both its slope and its oriented affine defining clock, including an
arbitrary true original time translation. -/
theorem c30rTod5_one_actual_rescaled_power_has_its_exact_native_graph_slope_at_every_positive_real_ratio
    (a p:ℝ)(w:SpaceTimeModel)(pos:0< w 1)(i:Ix3):
    c30rHeightSlope (fun y:SpaceModel=>a*(y 0)^p) w i=
      if i=0 then a*p*(w 1)^(p-1) else 0:=by
  let y:SpaceModel:=(actualAxisRepack w).2
  let f:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj 0
  have rr:f y=w 1:=rfl
  have hp:0<f y:=rr.symm ▸ pos
  have g:HasDerivAt (fun u:ℝ=>a*u^p) (a*(p*(f y)^(p-1))) (f y):=
    (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul a
  have h:=g.hasFDerivAt.comp y f.hasFDerivAt
  change fderiv ℝ ((fun v:ℝ=>a*v^p)∘(f:SpaceModel→ℝ)) y (endUnitAxis i)=_
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,rr]
  have axes:f (endUnitAxis i)=if i=0 then 1 else 0:=by
    simp [f,endUnitAxis,eq_comm]
  rw [axes]
  split <;> ring

theorem c30rTod5_the_true_unbounded_stationary_translation_does_not_change_the_affine_scaled_power_graph_conormal_germ
    (F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (u:SpaceModel→ℝ)(r:SpaceTimeModel→ℝ)
    (c e A k p t:ℝ)(ep:0<e)
    (geom:∀ᶠ w in 𝓝 z,c*(F w) 0=w 0+t ∧ r (F w)=e*w 1 ∧ 0<w 1 ∧
      u (actualAxisRepack (F w)).2=A+k*(r (F w))^p):
    c30rTod5TrueComparisonClock (fun y:SpaceModel=>(c*k*e^p)*(y 0)^p) 0=ᶠ[𝓝 z]
      fun w=>c*c30rTod5TrueComparisonClock u 0 (F w)+(c*A-t):=by
  filter_upwards [geom] with w hw
  obtain ⟨clk,rad,pos,exactValue⟩:=hw
  change w 0-(c*k*e^p)*(w 1)^p+0=
    c*((F w) 0-u (actualAxisRepack (F w)).2+0)+(c*A-t)
  rw [exactValue,rad,Real.mul_rpow ep.le pos.le]
  linear_combination -clk

theorem c30rTod5_the_same_normalized_power_height_is_smooth_in_its_real_open_positive_radial_chart
    (a p:ℝ):
    ContDiffOn ℝ ∞ (fun y:SpaceModel=>a*(y 0)^p) {x:SpaceModel|0<x 0}:=by
  intro x xp
  have h0:0<(EuclideanSpace.proj (0:Ix3):SpaceModel→L[ℝ]ℝ) x:=xp
  let F:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj 0
  have h:ContDiffAt ℝ ∞ (fun y:SpaceModel=>((F y)^p:ℝ)) x:=
    (Real.contDiffAt_rpow_const_of_ne (n:=∞) (p:=p) h0.ne').comp x F.contDiff.contDiffAt
  exact (contDiffAt_const.mul h).contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_rescaled_power_has_its_exact_native_graph_slope_at_every_positive_real_ratio
#print axioms EMClassification.Tod4.c30rTod5_the_true_unbounded_stationary_translation_does_not_change_the_affine_scaled_power_graph_conormal_germ
#print axioms EMClassification.Tod4.c30rTod5_the_same_normalized_power_height_is_smooth_in_its_real_open_positive_radial_chart
