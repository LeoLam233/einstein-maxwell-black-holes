import C30RTod5TheSameUncutOldMaximalLimitPaysItsActualAdaptedNormalDivergenceInEveryRealSpatialChartAndEveryPositivePhysicalClock
import C30RTod5TheVerySameMatchedHarmonicProductWritesTheActualFarMetricAndPhysicalTimeOnItsOriginalLogRatioBufferR3
import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- Freezing only the genuine value of the same written metric
and the same actual differential, not the base derivative. -/
def c30rTod5OldHarmonicCartesianFlux (G:V→Mat)(i:Ix3)(Z:V×V):ℝ:=
  stationaryGraphSpatialFlux (fun _=>G Z.1) (fun _ j=>Z.2 j) (0:E) i

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The surface itself, on the actual old harmonic chart and
at its original positive affine unit, satisfies the written
stationary divergence equation. The full physical matrix is
the original one and its precise time independence removes
no derivative of the genuine spatial flux. -/
theorem c30rTod5_the_actual_old_uncut_maximal_section_pays_its_original_classical_harmonic_cartesian_stationary_flux_on_the_whole_same_physical_end
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q V)(r:ℝ)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)(u:Q→ℝ):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let v:=fun q:V=>N.a*u (k.symm q)
    let B:=fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
    ContMDiff CutModel RModel ∞ u →
    (∀p:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H u p)) →
    ∀x:V,r<‖x‖→
      (∑i:Ix3,graphDir (endUnitAxis i)
        (fun y=>c30rTod5OldHarmonicCartesianFlux B i (y,actualGraphSpatialLiftSlope v y)) x)=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro v B uc law
  obtain ⟨R,Rr,RP,RD,kt,ks,kS,ki,cut⟩:=AF
  let c:=N.a⁻¹
  have cp:0<c:=inv_pos.mpr N.a0
  have spacelike:=c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section
    N Qe u uc law
  obtain ⟨_,_,_,_,_,zero⟩:=
    c30rTod5_every_true_rechart_and_positive_rescaling_of_the_same_original_old_maximal_limit_pays_its_actual_adapted_normal_divergence
      N Qe u k c cp uc law kS ki
  obtain ⟨_,_,_,_,_,flux⟩:=
    the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
      N.product u k c cp.ne' uc N.productSmooth N.productInverseSmooth kS ki N.flow spacelike
  let U:=restActualGraphProjection ⁻¹' k.target
  let raw:=restMassActualNativeSpacetimeTensorPull (fun z=>(restMassActualProductChartRead N.product k c z).val) H.g
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ N R RD).toPhysicalChart
  have eqRaw:EqOn raw C.metric (U∩normActualRestPhysicalFarCoordinates R):=
    rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ N R RD RP k cut ki
  have eqC:C.metric=N.A.toPhysicalChart.metric:=
    (rest_mass_actual_same_original_whole_stationary_chart_literal_fields H τ N R RD).1
  let O:Set V:={x|r<‖x‖}
  have Oo:IsOpen O:=isOpen_Ioi.preimage continuous_norm
  have ky(x:V)(X:x∈O):x∈k.target:=by rw [kt];exact Rr.trans X
  let z:=fun y:V=>restActualGraphTimeShear v (restTimeWrittenSlice 0 y)
  have wr(y:V):z y=restTimeWrittenSlice (v y) y:=by
    unfold z
    rw [rest_actual_graph_time_shear_really_translates,zero_add]
  have read(y:V)(Y:y∈O):raw (z y)=B y:=by
    have p:∀t,restTimeWrittenSlice t y∈normActualRestPhysicalFarCoordinates R:=by
      intro t
      change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t y)‖
      rw [rest_mass_actual_harmonic_slice_density_projection]
      exact Rr.trans Y
    have po:z y∈U:=by
      change restActualGraphProjection (z y)∈k.target
      rw [wr,rest_actual_graph_projection_slice]
      exact ky y Y
    rw [eqRaw ⟨po,by rw [wr];exact p _⟩,wr,
      rest_actual_graph_original_metric_constant_along_true_time_fiber C y τ (v y) (fun t _=>p t),eqC] <;> rfl
  have inner(y:V)(i:Ix3):restMassActualOriginalWrittenSlope v (z y) i=actualGraphSpatialLiftSlope v y i:=by
    unfold restMassActualOriginalWrittenSlope
    rw [wr,rest_actual_graph_projection_slice]
    exact (actualGraph_same_regraph_actual_slope_in_Appendix_axis v y i).symm
  have rows(i:Ix3):EqOn (fun y=>stationaryGraphSpatialFlux raw (restMassActualOriginalWrittenSlope v) (z y) i)
      (fun y=>c30rTod5OldHarmonicCartesianFlux B i (y,actualGraphSpatialLiftSlope v y)) O:=by
    intro y Y
    have vᵢ:=inner y
    unfold c30rTod5OldHarmonicCartesianFlux stationaryGraphSpatialFlux stationaryGraphNormalCoord
      stationaryGraphPressure chartVolumeDensity
    dsimp only
    simp only [read y Y,vᵢ] <;> rfl
  intro x X
  have Xo:x∈O:=X
  have z₀:= (flux x (ky x Xo)).mpr (zero x (ky x Xo))
  have eqv : (fun y:V=>c⁻¹*u (k.symm y))=v:=by funext y;dsimp only [c,v];rw [inv_inv]
  unfold sameOldPhysicalPointwiseMaximalFlux at z₀
  dsimp only at z₀
  rw [eqv] at z₀
  change (∑ i:Ix3,graphDir (endUnitAxis i)
    (fun y=>stationaryGraphSpatialFlux raw (restMassActualOriginalWrittenSlope v) (z y) i) x)=0 at z₀
  have d(i:Ix3):
      graphDir (endUnitAxis i) (fun y=>stationaryGraphSpatialFlux raw (restMassActualOriginalWrittenSlope v) (z y) i) x=
      graphDir (endUnitAxis i) (fun y=>c30rTod5OldHarmonicCartesianFlux B i (y,actualGraphSpatialLiftSlope v y)) x:=by
    have germ: (fun y=>stationaryGraphSpatialFlux raw (restMassActualOriginalWrittenSlope v) (z y) i)=ᶠ[𝓝 x]
      (fun y=>c30rTod5OldHarmonicCartesianFlux B i (y,actualGraphSpatialLiftSlope v y)):=
      (Oo.eventually_mem Xo).mono (fun y Y=>rows i Y)
    unfold graphDir
    rw [germ.fderiv_eq]
  simpa only [d] using z₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_uncut_maximal_section_pays_its_original_classical_harmonic_cartesian_stationary_flux_on_the_whole_same_physical_end
