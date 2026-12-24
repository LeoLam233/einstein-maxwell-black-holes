import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NULL_RADICAL_ON_THE_ORIGINAL_SHEET_IS_THE_ENTIRE_COMMON_KERNEL_OF_THE_NATIVE_HEIGHT_AND_EACH_TRUE_NULL_TANGENT_IN_AN_OPEN_AMBIENT_NEIGHBORHOOD_R4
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

theorem ClassificationInput.ActualHorizonGraphBox.the_native_affine_chart_reconstruction_of_an_actual_curve_has_its_true_physical_velocity_and_original_metric_at_every_admissible_point
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M} (D:H.ActualHorizonGraphBox p V)
    (b:ℝ→SpaceTimeModel) (t:ℝ) (v:SpaceTimeModel) (vel:HasDerivAt b v t)
    (admissible:(extChartAt STModel p) p + D.L (b t)∈(extChartAt STModel p).target):
    let e:=extChartAt STModel p
    let c:=fun s:ℝ=>e.symm (e p+D.L (b s))
    MDifferentiableAt RModel STModel c t ∧
      chartForward p (c t) (velocity c t)=D.L v ∧
      (velocity c t=0 ↔ v=0) ∧
      H.g (c t) (velocity c t) (velocity c t)=chartB (nullFluxBoxMetric (coordTensor H.g p) (e p) D.L) (b t) v v:=by
  let e:=extChartAt STModel p
  let A:=fun s:ℝ=>e p+D.L (b s)
  let c:=fun s:ℝ=>e.symm (A s)
  have a:HasDerivAt A (D.L v) t:=(D.L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t vel).const_add (e p)
  have target:∀ᶠ s in 𝓝 t,A s∈e.target:=a.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds admissible)
  have hs:∀ᶠ s in 𝓝 t,c s∈e.source:=target.mono fun _ h=>e.map_target h
  have eq:(e ∘ c)=ᶠ[𝓝 t] A:=target.mono fun _ h=>e.right_inv h
  have j:HasDerivAt (e ∘ c) (D.L v) t:=a.congr_of_eventuallyEq eq
  obtain ⟨d,_⟩:=H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p c t 1 1 hs j.differentiableAt
  have ee:MDifferentiableAt STModel STModel e (c t):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hs.self_of_nhds)
  have ev:fderiv ℝ (e ∘ c) t 1=chartForward p (c t) (velocity c t):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp t ee d];rfl
  have df:fderiv ℝ (e ∘ c) t 1=D.L v:=j.differentiableAt.hasFDerivAt.hasDerivAt.unique j
  have row:chartForward p (c t) (velocity c t)=D.L v:=ev.symm.trans df
  refine ⟨d,row,⟨?_,?_⟩,?_⟩
  · intro h
    apply D.L.injective
    rw [←row,h,map_zero,map_zero]
  · intro h
    have h':chartForward p (c t) (velocity c t)=0:=by rw [row,h,map_zero]
    calc
      velocity c t=chartBackward p (c t) (chartForward p (c t) (velocity c t)):=(chartBackward_forward p (c t) hs.self_of_nhds _).symm
      _=0:=by rw [h',map_zero]
  · rw [nullFluxBoxMetric_bilinear,←row,←show e (c t)=e p+D.L (b t) from eq.self_of_nhds,
      chartB_read_at_source _ p (c t) hs.self_of_nhds,chartBackward_forward p (c t) hs.self_of_nhds]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_native_affine_chart_reconstruction_of_an_actual_curve_has_its_true_physical_velocity_and_original_metric_at_every_admissible_point
