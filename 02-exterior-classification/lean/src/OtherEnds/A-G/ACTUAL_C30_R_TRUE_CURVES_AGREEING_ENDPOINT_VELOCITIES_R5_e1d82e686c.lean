import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem two_differentiable_spacetime_curves_agreeing_on_the_closed_positive_parameter_germ_have_the_same_actual_velocity_at_the_endpoint
    (f g:ℝ→M)(df:MDifferentiableAt RModel STModel f 0)(dg:MDifferentiableAt RModel STModel g 0)
    (eq:∀ᶠ t:ℝ in 𝓝 0,0≤t→f t=g t):velocity f 0=velocity g 0:=by
  let p:=f 0
  let e:=extChartAt STModel p
  have at0:f 0=g 0:=eq.self_of_nhds le_rfl
  have ps:f 0∈e.source:=mem_extChartAt_source p
  have gs:g 0∈e.source:=at0 ▸ ps
  have h:∀ᶠ t in 𝓝[Ici (0:ℝ)] 0,(e∘f) t=(e∘g) t:=by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t a b
    exact congrArg e (a b)
  have ef:HasDerivAt (e∘f) (chartForward p (f 0) (velocity f 0)) 0:=(chronologyActualForwardChartJet f p 0 df ps).1
  have eg:HasDerivAt (e∘g) (chartForward p (g 0) (velocity g 0)) 0:=(chronologyActualForwardChartJet g p 0 dg gs).1
  have a:=ef.hasDerivWithinAt.congr_of_eventuallyEq (h.mono (fun _ e=>e.symm)) (congrArg e at0.symm)
  have ud:UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0:=uniqueDiffOn_Ici _ _ self_mem_Ici
  have z:chartForward p (f 0) (velocity f 0)=chartForward p (g 0) (velocity g 0):=(a.derivWithin ud).symm.trans (eg.hasDerivWithinAt.derivWithin ud)
  have diff:chartForward p (g 0)=chartForward p p:=by rw [show g 0=p from at0.symm]
  rw [diff] at z
  have retract:=congrArg (fun x:SpaceTimeModel=>chartBackward p p x) z
  change chartBackward p p (chartForward p p (velocity f 0))=chartBackward p p (chartForward p p (velocity g 0)) at retract
  have rev(w:SpaceTimeModel):chartBackward p p (chartForward p p w)=w:=chartBackward_forward p p ps w
  exact (rev (velocity f 0)).symm.trans (retract.trans (rev (velocity g 0)))

theorem a_differentiable_real_clock_starting_at_zero_and_nonnegative_on_its_original_outgoing_half_interval_has_nonnegative_speed
    (f:ℝ→ℝ)(w:ℝ)(d:HasDerivAt f w 0)(h0:f 0=0)(pos:∀ᶠ t:ℝ in 𝓝 0,0≤t→0≤f t):0≤w:=by
  have lim:Tendsto (slope f 0) (𝓝[>] 0) (𝓝 w):=(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp d.hasDerivWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [pos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  have tpos:(0:ℝ)<t:=ht
  rw [slope_def_module,h0,sub_zero,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr tpos.le) (h tpos.le)
end
end EMClassification
#print axioms EMClassification.two_differentiable_spacetime_curves_agreeing_on_the_closed_positive_parameter_germ_have_the_same_actual_velocity_at_the_endpoint
