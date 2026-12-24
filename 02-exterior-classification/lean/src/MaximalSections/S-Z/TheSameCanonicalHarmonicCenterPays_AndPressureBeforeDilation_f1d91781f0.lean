import C30RTod5TheTrueUnequalHarmonicLogRoofGivesTheExactPhysicalCartesianDifferentialOfItsSameSolvedHeightR2
import C30RTod5TheSameActuallySolvedOldHarmonicTailHasItsTruePressureClassicalFluxAndMeasuredCoerciveFirstJetBeforeAnyDilationR2
namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

set_option maxHeartbeats 0 in
/-- The complete measured pressure of the true logarithmic roof is
exactly the stationary pressure of the same original harmonic graph
when it is read in its true canonical time and length units. This
is the input for taking the local first-jet modulus on a Cartesian
annulus; no limiting observer or liminf inequality is needed. -/
theorem c30rTod5_the_exact_canonically_normalized_cartesian_height_has_the_same_three_log_center_slopes_and_true_stationary_pressure
    (v:V→ℝ)(B:V→Mat)(q:V)(e ν ℓ:ℝ)(ep:0<e)(νp:0<ν):
    let F:=c30rTod5TrueAffineHarmonicLogRoom q e ν
    let X:=fun y:V=>(actualAxisRepack (F (actualAxisRepack.symm (0,y)))).2
    let h:=fun y=>v (X y)/(e*ν)
    let v₀:=fun y=>v y/ν
    let a:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
    let B₀:=fun (y:V) (i j:Ix4)=>a i*a j*B y i j
    let G:=c30rTod5HarmonicLogWrittenMetric (fun y:V=>B₀ (q+e • y))
    let x:=endUnitAxis (0:Ix3)
    let z:=actualGraphTiltedRepackImmersion h x
    ContDiffAt ℝ ∞ h x→
    ContDiffAt ℝ ∞ v₀ q ∧ fderiv ℝ v₀ q=fderiv ℝ h x ∧
    stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z=
      c30rTod5OldStationaryMetricPressure (B₀ q,actualGraphSpatialLiftSlope v₀ q):=by
  intro F X h v₀ a B₀ G x z hs
  obtain ⟨vs,grad⟩:=c30rTod5_the_true_unequal_clock_log_roof_pays_its_literal_cartesian_smooth_height_and_its_exact_unscaled_center_gradient
    v q e ν ep νp hs
  have qS:ContDiffAt ℝ ∞ v₀ q:=vs.div_const ν
  have xp:0<x 0:=by simp [x,endUnitAxis]
  let H₀:=fun y:V=>e⁻¹*v₀ (q+e • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,y)))
  have eq:h=ᶠ[𝓝 x]H₀:=by
    filter_upwards [(isOpen_lt continuous_const (normActualEuclideanAxisProjection (0:Ix3)).continuous).eventually_mem xp] with y hy
    have py:X y=q+e • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,y)):=
      congrArg Prod.snd
        (c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column
          q e ν (actualAxisRepack.symm (0,y)) hy).1
    change v (X y)/(e*ν)=e⁻¹*(v (q+e • c30rTod5HarmonicLogSpatialReceiver (actualAxisRepack.symm (0,y)))/ν)
    rw [py]
    field_simp [ep.ne',νp.ne']
  have ga:=c30rTod5_the_same_old_harmonic_height_recovers_its_exact_unscaled_cartesian_slope_at_the_true_logarithmic_wall_center
    v₀ q e ep (qS.differentiableAt (by simp))
  have j:fderiv ℝ H₀ x=fderiv ℝ v₀ q:=ga.2.1
  refine ⟨qS,(eq.fderiv_eq.trans j).symm,?_⟩
  have same:z=actualGraphTiltedRepackImmersion H₀ x:=
    congrArg (fun t:ℝ=>actualAxisRepack.symm (t,x)) (eq.self_of_nhds)
  have p:actualGraphVerticalPhysicalSlope h z=
      actualGraphVerticalPhysicalSlope H₀ (actualGraphTiltedRepackImmersion H₀ x):=by
    funext i
    have a₀:actualGraphVerticalPhysicalSlope h z i=fderiv ℝ h x (endUnitAxis i):=
      actualGraph_same_regraph_actual_slope_in_Appendix_axis h x i
    have a₁:actualGraphVerticalPhysicalSlope H₀ (actualGraphTiltedRepackImmersion H₀ x) i=
        fderiv ℝ H₀ x (endUnitAxis i):=actualGraph_same_regraph_actual_slope_in_Appendix_axis H₀ x i
    rw [a₀,a₁,eq.fderiv_eq]
  let C:Cov2:=fun w=>B₀ (actualAxisRepack w).2
  have P₁:stationaryGraphPressure G (actualGraphVerticalPhysicalSlope H₀) (actualGraphTiltedRepackImmersion H₀ x)=
      stationaryGraphPressure C (actualGraphVerticalPhysicalSlope v₀) (actualGraphTiltedRepackImmersion v₀ q):=
    (c30rTod5_the_actual_old_harmonic_center_preserves_its_complete_physical_metric_conormal_and_native_pressure_in_the_original_Cartesian_graph
      B₀ v₀ q e ep (qS.differentiableAt (by simp))).2.1
  have P₂:stationaryGraphPressure C (actualGraphVerticalPhysicalSlope v₀) (actualGraphTiltedRepackImmersion v₀ q)=
      c30rTod5OldStationaryMetricPressure (B₀ q,actualGraphSpatialLiftSlope v₀ q):=by
    unfold C c30rTod5OldStationaryMetricPressure stationaryGraphPressure
      actualGraphVerticalPhysicalSlope actualGraphTiltedRepackImmersion actualGraphSpatialLiftSlope
    simp only [actualAxisRepack.apply_symm_apply] <;> rfl
  unfold stationaryGraphPressure at P₁ ⊢
  rw [p,same]
  exact P₁.trans P₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_canonically_normalized_cartesian_height_has_the_same_three_log_center_slopes_and_true_stationary_pressure
