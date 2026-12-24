import integration_tod3.RecoveryActualOnePhysicalZeroCostThroughoutAnOriginalWindowBuildsAllStaticFieldAndLapseRowsOfItsRealChart
import integration_tod3.RecoveryActualTheTrueForwardSliceTensorSlotsGiveTheWrittenStaticHodgeGermAndItsHarmonicEquationOnEachChart

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

theorem actual_recovery_the_original_positive_static_chart_already_contains_the_harmonic_equation_of_its_own_spatial_potential
    (Ω:Set SpaceTimeModel) (g:Cov2) (Er Φ:SpaceTimeModel→ℂ) (F B:SpaceTimeModel→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F B) (safe:∀x∈Ω,0<1+g x 0 0) (sg:ℝ) (sign:sg=1 ∨ sg= -1)
    (h₀:SpatialCov2) (u₀:SpaceModel→ℝ) (clock:ℝ) (q:SpaceModel) (mem:restTimeWrittenSlice clock q∈Ω)
    (good:∀ᶠ x in 𝓝 q,DifferentiableAt ℝ u₀ x ∧ 0<(h₀ x).det) :
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ F B W t)
    let F₂:=registeredAngleSecond U B W t
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U B
    let N:=restMassTrueGraphLapse G
    let h:=restMassPhysicalSpatialBlock G
    let p:=fun x=>actualRecoveryOriginalNativePotentialP (U x)
    let b:=fun x=>actualRecoveryOriginalNativePotentialB (U x)
    (∀x∈Ω,∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h x) v) →
    (∀x∈Ω,0<p x ∧ (p x)^2=(N x)^2 ∧ spinPhysicalQuadratic (h x) (actualRecoveryTrueProductShift G x).ofLp+(b x)^2=0) →
    (∀x∈Ω,ActualRecoveryOneMeasuredOriginalNativePositiveStaticBook G F₁ (readRealTwo F₂) Ω₀ sg x) →
    (N=ᶠ[𝓝 (restTimeWrittenSlice clock q)] fun v=>Real.exp (u₀ (restActualGraphProjection v))) →
    (h=ᶠ[𝓝 (restTimeWrittenSlice clock q)] fun v=>h₀ (restActualGraphProjection v)) →
    actualRecoveryDensityLaplace h₀ u₀ q=0 := by
  intro U t w W G F₁ F₂ Ω₀ N h p b pos stat one lapse metric
  let y:=restTimeWrittenSlice clock q
  have fields:=actual_recovery_one_measured_physical_frame_and_the_positive_scalar_branch_give_a_smooth_closed_true_static_window_before_any_spatial_harmonic_equation Ω g Er Φ F B P safe sg sign pos stat one
  have sl:ContinuousAt (restTimeWrittenSlice clock) q:=(rest_time_written_slice_hasFDerivAt clock q).continuousAt
  have op:∀ᶠ x in 𝓝 q,restTimeWrittenSlice clock x∈Ω:=sl.eventually (P.ernst.isOpen.eventually_mem mem)
  have lap:∀ᶠ x in 𝓝 q,N=ᶠ[𝓝 (restTimeWrittenSlice clock x)] fun v=>Real.exp (u₀ (restActualGraphProjection v)):=
    sl.eventually (eventually_eventually_nhds.2 lapse)
  have hval:∀ᶠ x in 𝓝 q,h (restTimeWrittenSlice clock x)=h₀ x:=by
    filter_upwards [sl.eventually metric] with x hx
    exact hx.trans (congrArg h₀ (rest_actual_graph_projection_slice clock x))
  apply actual_recovery_original_written_static_harmonicity_follows_from_the_same_native_slices_and_Maxwell_field G F₂ h₀ u₀ clock q (fields y mem).1 (fields y mem).2.1
  filter_upwards [op,good,lap,hval] with x hx ud hd hm
  exact ⟨ud.1,(fields _ hx).2.2.1,ud.2,hm,hd,(fields _ hx).2.2.2⟩

#print axioms actual_recovery_the_original_positive_static_chart_already_contains_the_harmonic_equation_of_its_own_spatial_potential
end
end EMClassification.Tod3.Recovery