import C30RTod5TheOriginalUnroundedBarrierHeightAndItsActualRescaledClockDifferOnlyByTheSameStationaryConstant
import C30RTod5TheActualScaledPowerComparisonHeightAndItsStationaryTimeTranslationHaveTheLiteralNativeSlopeAndConormalClockGermR2

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.ChartCovariance
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Away from the artificial pure join one uses the same actual
rounded comparison function, now in its genuine unrounded power
germ. Cutting later does not change the scale of a retained room. -/
theorem c30rTod5_the_late_active_or_retained_chart_writes_the_unrounded_normalized_power_of_the_same_even_comparison_on_an_open_germ
    (F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)(r:SpaceTimeModel→ℝ)
    (u:SpaceModel→ℝ)(h:ℝ→ℝ)
    (ρ ε lo hi A k p c t:ℝ)(ep:0<ε)
    (rC:ContinuousAt (r∘F) z)(pos:0< z 1)
    (xRange:r (F z)-ρ∈Ioo lo hi)
    (power:EqOn h (fun y=>A+k*(ρ+y)^p) (Ioo lo hi))
    (read:∀ᶠ w in 𝓝 z,c*(F w) 0=w 0+t ∧ r (F w)=ε*w 1 ∧
      u (actualAxisRepack (F w)).2=h (r (F w)-ρ)):
    ∀σ:ℝ,
    c30rTod5TrueComparisonClock (fun y:SpaceModel=>(c*(σ*k)*ε^p)*(y 0)^p) 0=ᶠ[𝓝 z]
      fun w=>c*c30rTod5TrueComparisonClock (fun y=>σ*u y) 0 (F w)+(c*(σ*A)-t):=by
  intro σ
  have posN:∀ᶠ w in 𝓝 z,0<w 1:=(axisRead 1).continuous.continuousAt.eventually (Ioi_mem_nhds pos)
  have lowN:∀ᶠ w in 𝓝 z,r (F w)-ρ∈Ioo lo hi:=
    (rC.sub continuousAt_const).eventually (isOpen_Ioo.mem_nhds xRange)
  apply c30rTod5_the_true_unbounded_stationary_translation_does_not_change_the_affine_scaled_power_graph_conormal_germ
    F z (fun y=>σ*u y) (fun v=>r v) c ε (σ*A) (σ*k) p t ep
  filter_upwards [read,posN,lowN] with w R W L
  refine ⟨R.1,?_,W,?_⟩
  · exact R.2.1
  · change σ*u (actualAxisRepack (F w)).2=σ*A+σ*k*((r∘id) (F w))^p
    rw [R.2.2,power L]
    change σ*(A+k*(ρ+(r (F w)-ρ))^p)=σ*A+σ*k*(r (F w))^p
    rw [show ρ+(r (F w)-ρ)=r (F w) by ring]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_late_active_or_retained_chart_writes_the_unrounded_normalized_power_of_the_same_even_comparison_on_an_open_germ
