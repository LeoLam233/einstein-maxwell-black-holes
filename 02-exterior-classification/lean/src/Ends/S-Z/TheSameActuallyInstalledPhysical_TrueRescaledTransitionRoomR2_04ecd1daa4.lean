import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
import C30RSeatEndsTheInstalledNonlinearADMAnnularCutoffCommutesExactlyWithItsGenuineTimeAndRatioCoframeEvenWithAngularDriftAndAnOverallMetricRescalingR2
import C30RTod5TheTwoIdenticalOriginalCopiesAndTheActualModelPlateauxGiveTheSameReflectionR3

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {B I J L:Type*} [TopologicalSpace B] {d:B→ℝ} {S:Set ℝ}
variable {C:ActualPhysicalDoubleChartCover d I SpaceModel}

/-- On each genuine switch of the installed physical double, evaluate
the actual tensor, not a substitute interpolation or a C⁰ proximity axiom.
The same formula also evaluates its diagonal model on the native room. -/
theorem the_installed_physical_double_in_its_real_signed_switch_room_reads_the_nonlinear_ADM_formula_in_its_original_scaled_coframe
    (W:C30RTod5PhysicalRawAndModelSource C S J L) (j:J)(l:L)(lj:W.kind j=.switch l)
    (s:ℝ)(ss:s∈S)(p:ActualFillingDouble d)(hp:p∈W.room j)
    (P:Matrix Ix4 Ix4 ℝ)(pu:IsUnit P.det)(a:ℝ)(ap:a≠0)(pt:P 0 0=a)(ps:∀i:Ix3,P 0 i.succ=0):
    let y:=C.chart (W.home j) p
    let G:=W.G j s y
    let M:=W.M j s y
    let F:=W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j) y
    let χ:=W.cut j y
    let T:=fun H:Matrix Ix4 Ix4 ℝ=>P.transpose*H*P
    T F=c30rTod5GenuineNativeTemporalCutoff (T G) (T M) χ ∧
      c30rTod5GenuineNativeTemporalCutoff (T M) (T M) χ=T M:=by
  intro y G M F χ T
  have raw:(W.kind j).hasRaw:=by rw [lj];trivial
  have lab:(W.kind j).modelLabel=some l:=by rw [lj];rfl
  obtain ⟨dg,_,_,_⟩:=W.rawFrame j raw s ss p hp
  obtain ⟨⟨dm,sm,E,ef⟩,tm⟩:=W.modelTemporal j l lab s ss p hp
  have gu:IsUnit G.det:=isUnit_iff_ne_zero.mpr dg.ne
  have mu:IsUnit M.det:=isUnit_iff_ne_zero.mpr dm.ne
  have gt:(G⁻¹) 0 0<0:=W.rawAnnularClock j l lj s ss p hp
  have read:F=c30rTod5GenuineNativeTemporalCutoff G M χ:=by
    have h:=W.actual_physical_filling_reads_its_written_home s ss j p hp
    rw [C30RTod5PhysicalRawAndModelSource.tensor,lj] at h
    exact h
  have D:=the_actual_original_ADM_switch_is_identically_its_same_model_at_equal_endpoints_for_every_cutoff_value M χ mu sm tm E ef
  constructor
  · rw [read];exact (the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart G M P a χ ap gu mu pu gt tm pt ps).symm
  · exact (the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart M M P a χ ap mu mu pu tm tm pt ps).trans (congrArg T D)

/-- First derivatives are taken *after* pulling back the installed tensor.
Only the true raw-model error is charged.  The ratio cutoff and its
derivative are the actual ones on that same written piece. -/
theorem the_unchanged_physical_family_installed_on_the_actual_double_has_a_uniform_scaled_C_one_switch_price_from_its_own_written_raw_and_model_endpoints
    (W:C30RTod5PhysicalRawAndModelSource C S J L)
    (K:Set ActualNativeSwitchJet)(kc:IsCompact K)(ko:K⊆genuineTemporalTerminalSwitchRoom ×ˢ univ):
    ∃r>0,∃b≥0,∀(j:J)(l:L),W.kind j=.switch l→∀s∈S,
      ∀(p:SpaceTimeModel→ActualFillingDouble d)(P:SpaceTimeModel→Matrix Ix4 Ix4 ℝ)(z:SpaceTimeModel),
      let y:=fun x=>C.chart (W.home j) (p x)
      let pull:=fun (m:SpaceModel→Matrix Ix4 Ix4 ℝ) (x:SpaceTimeModel)=>(P x).transpose*m (y x)*P x
      let G:=pull (W.G j s)
      let M:=pull (W.M j s)
      let F:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j))
      let χ:=fun x=>W.cut j (y x)
      (∀ᶠ x in 𝓝 z,p x∈W.room j ∧ IsUnit (P x).det ∧ P x 0 0≠0 ∧ ∀i:Ix3,P x 0 i.succ=0)→
      DifferentiableAt ℝ G z→DifferentiableAt ℝ M z→DifferentiableAt ℝ χ z→
      actualCutInterpolationJet M M χ z∈K→
      ∀A e:ℝ,A*e≤r→‖G z-M z‖≤A*e→
      (∀i:Ix4,‖fderiv ℝ G z (eAxis i)-fderiv ℝ M z (eAxis i)‖≤A*e)→
      ‖actualPhysicalFullMetricJet F z-actualPhysicalFullMetricJet M z‖≤(b*A)*e:=by
  obtain ⟨r,rp,b,b0,price⟩:=the_actual_installed_ADM_rim_switch_keeps_the_same_uniform_first_jet_error_in_its_real_ratio_coordinates K kc ko
  refine ⟨r,rp,b,b0,?_⟩
  intro j l jl s ss p P z y pull G M F χ whereAt gs ms cs mk A e small base cols
  have both:∀ᶠ x in 𝓝 z,F x=c30rTod5GenuineNativeTemporalCutoff (G x) (M x) (χ x) ∧
      c30rTod5GenuineNativeTemporalCutoff (M x) (M x) (χ x)=M x:=by
    filter_upwards [whereAt] with x hx
    exact the_installed_physical_double_in_its_real_signed_switch_room_reads_the_nonlinear_ADM_formula_in_its_original_scaled_coframe W j l jl s ss (p x) hx.1 (P x) hx.2.1 (P x 0 0) hx.2.2.1 rfl hx.2.2.2
  let mix:=fun x=>c30rTod5GenuineNativeTemporalCutoff (G x) (M x) (χ x)
  have fg:F=ᶠ[𝓝 z] mix:=both.mono (fun _ hx=>hx.1)
  have mg:(fun x=>c30rTod5GenuineNativeTemporalCutoff (M x) (M x) (χ x))=ᶠ[𝓝 z] M:=both.mono (fun _ hx=>hx.2)
  have je:actualPhysicalFullMetricJet F z=actualPhysicalFullMetricJet mix z:=by
    apply Prod.ext
    · exact fg.self_of_nhds
    · funext i
      exact congrArg (fun v:SpaceTimeModel→L[ℝ]Matrix Ix4 Ix4 ℝ=>v (eAxis i)) fg.fderiv_eq
  rw [je]
  exact price G M χ z A e gs ms cs mk mg small base cols

#print axioms the_installed_physical_double_in_its_real_signed_switch_room_reads_the_nonlinear_ADM_formula_in_its_original_scaled_coframe
#print axioms the_unchanged_physical_family_installed_on_the_actual_double_has_a_uniform_scaled_C_one_switch_price_from_its_own_written_raw_and_model_endpoints
end
end EMClassification.C30RSeatEnds
