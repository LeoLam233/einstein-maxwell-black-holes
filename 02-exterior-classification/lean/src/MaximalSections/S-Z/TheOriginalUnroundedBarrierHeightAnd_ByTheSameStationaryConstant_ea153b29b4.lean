import C30RTod5TheTrueOpenGraphClockAndSameMetricPullbackPayTheirFullActualPressureAndCurvatureAfterOnePhysicalRechartR5
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- In each untouched/active physical annulus the same upper or
lower original height is a single power law in its true original
radius. Under the actual phase map the scaled law is precisely
the same graph clock, up to its common positive scaling and an
additive stationary constant. This handles both original powers
and either time-unit convention without a second model height. -/
theorem c30rTod5_the_same_original_power_height_defining_function_has_the_exact_scaled_graph_germ
    (F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (t r h:SpaceTimeModel→ℝ)
    (c e B k p R:ℝ)(ep:0<e)
    (geom:∀ᶠ w in 𝓝 z,c*t (F w)=w 0 ∧ r (F w)=e*w 1 ∧ 0<w 1 ∧
      h (F w)=B+k*((r (F w))^p-R^p)):
    let φ:=fun w=>t w-h w
    let ψ:=fun w:SpaceTimeModel=>w 0-(c*k*e^p)*(w 1)^p
    ψ=ᶠ[𝓝 z](fun w=>c*φ (F w)+(c*B-c*k*R^p)):=by
  intro φ ψ
  filter_upwards [geom] with w hw
  obtain ⟨T,Rp,hp,H⟩:=hw
  dsimp only [φ,ψ]
  rw [H,Rp,Real.mul_rpow ep.le hp.le,←T]
  ring

/-- The genuine written height on the pure cap is an even function
of the one signed, unrounded physical gap. In a true ordinary
radial rechart its defining clock pulls back without changing
any of its positive-pressure or complete-curvature derivatives. -/
theorem c30rTod5_the_same_pure_cap_height_has_its_actual_even_signed_graph_germ
    (F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (t h:SpaceTimeModel→ℝ)(b:ℝ→ℝ)
    (geom:∀ᶠ w in 𝓝 z,t (F w)=w 0 ∧ h (F w)=b (w 1)):
    (fun w:SpaceTimeModel=>w 0-b (w 1))=ᶠ[𝓝 z] (fun w=>t (F w)-h (F w)):=by
  filter_upwards [geom] with w hw
  exact congrArg₂ (·-·) hw.1.symm hw.2.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_power_height_defining_function_has_the_exact_scaled_graph_germ
#print axioms EMClassification.Tod4.c30rTod5_the_same_pure_cap_height_has_its_actual_even_signed_graph_germ
