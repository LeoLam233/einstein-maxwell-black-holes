import integration_tod3.RestActualGeodesicCoordinateGamma
import integration_tod3.RestActualTrueHarmonicSlice
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_two_jet_of_any_original_physical_section_which_is_the_zero_clock_in_a_Killing_chart_is_exactly_its_three_true_spatial_columns_and_its_full_spatial_Hessian_without_a_linear_chart_assumption
    (f:E→E) (Ω:Set E) (op:IsOpen Ω) (fs:ContDiffOn ℝ 2 f Ω) (σ:SpaceModel→E) (τ:ℝ) (x:SpaceModel)
    (hx:restTimeWrittenSlice τ x∈Ω) (actual:σ=ᶠ[𝓝 x](f∘restTimeWrittenSlice τ)):
    let y:=restTimeWrittenSlice τ x
    σ x=f y ∧
    (∀i:Ix3,fderiv ℝ σ x (endUnitAxis i)=fderiv ℝ f y (eAxis i.succ)) ∧
    ∀i j:Ix3,fderiv ℝ (fun z=>fderiv ℝ σ z (endUnitAxis j)) x (endUnitAxis i)=
      fderiv ℝ (fderiv ℝ f) y (eAxis i.succ) (eAxis j.succ):=by
  intro y
  let ι:=restTimeWrittenSlice τ
  have fc:ContDiffAt ℝ 2 f y:=fs.contDiffAt (op.mem_nhds hx)
  have inU:∀ᶠ z in 𝓝 x,ι z∈Ω:=(rest_time_written_slice_hasFDerivAt τ x).continuousAt (op.mem_nhds hx)
  have first(j:Ix3):(fun z=>fderiv ℝ σ z (endUnitAxis j))=ᶠ[𝓝 x](fun z=>fderiv ℝ f (ι z) (eAxis j.succ)):=by
    filter_upwards [eventually_eventually_nhds.2 actual,inU] with z eq hz
    have fd:DifferentiableAt ℝ f (ι z):=(fs.contDiffAt (op.mem_nhds hz)).differentiableAt (by norm_num)
    have ee:σ=ᶠ[𝓝 z](f∘restTimeWrittenSlice τ):=eq
    rw [ee.fderiv_eq,(fd.hasFDerivAt.comp z (rest_time_written_slice_hasFDerivAt τ z)).fderiv,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes]
  refine ⟨actual.self_of_nhds,fun i=>(first i).self_of_nhds,?_⟩
  intro i j
  let ev:(E→L[ℝ]E)→L[ℝ]E:=ContinuousLinearMap.apply ℝ E (eAxis j.succ)
  have dd:DifferentiableAt ℝ (fderiv ℝ f) y:=(fc.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have jet:=ev.hasFDerivAt.comp x (dd.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt τ x))
  have right:fderiv ℝ (fun z=>fderiv ℝ f (ι z) (eAxis j.succ)) x=
      ev.comp ((fderiv ℝ (fderiv ℝ f) y).comp restSpatialToSpaceTime):=jet.fderiv
  rw [(first j).fderiv_eq,right,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,rest_spatial_to_true_axes]
  rfl
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_two_jet_of_any_original_physical_section_which_is_the_zero_clock_in_a_Killing_chart_is_exactly_its_three_true_spatial_columns_and_its_full_spatial_Hessian_without_a_linear_chart_assumption
