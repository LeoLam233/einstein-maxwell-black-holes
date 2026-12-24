import C30RTod5TheActualBoundedOldMaximalSectionPaysItsOwnUniformCartesianPressureAndSlopeAllTheWayDownItsTrueHarmonicTailR3
import C30RTod5TheOneActualStationaryHarmonicFluxIsSmoothInItsFullOriginalMetricAndPressureCoordinatesR4
import C30RTod5TheSameSixteenPhysicalScalarJetPricesGiveFullCartesianMatrixDerivativeAndItsLipschitzRateR3
import TOD4_GRAPH_APPENDIX_ACTUAL_LINEARIZED_LOCAL_REGULAR

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- Without rechoosing the solved section or its true harmonic
chart, the old zeroth-order bound and true maximal equation give
a common far exterior with smooth original stationary flux, its
classical divergence zero, and the measured pressure and both
Cartesian norm bounds of the same old height. -/
theorem c30rTod5_the_same_actual_uncut_old_section_pays_its_whole_classical_harmonic_tail_with_pressure_and_norm_bounds_before_centering
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (k:OpenPartialHomeomorph Q V)(r:ℝ)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (u:Q→ℝ)(r₀ A:ℝ)(A0:0≤A)
    (height:∀y∈k.target,r₀<‖y‖→|u (k.symm y)|≤A):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let v:=fun y:V=>N.a*u (k.symm y)
    let B:=fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
    ContMDiff CutModel RModel ∞ u →
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H u q)) →
    ∃R≥1,∃P>0,∃J≥0,
      let O:=restActualExteriorOpen R
      IsOpen O ∧ ContDiffOn ℝ ∞ v O ∧
      (∀i:Ix3,ContDiffOn ℝ ∞ (fun y=>c30rTod5OldHarmonicCartesianFlux B i
        (y,actualGraphSpatialLiftSlope v y)) O) ∧
      ∀y∈O,
        |v y|≤N.a*A ∧
        ‖fderiv ℝ v y‖≤3*J ∧ ‖actualGraphSpatialLiftSlope v y‖≤3*J ∧
        P≤c30rTod5OldStationaryMetricPressure (B y,actualGraphSpatialLiftSlope v y) ∧
        (∑i:Ix3,graphDir (endUnitAxis i)
          (fun z=>c30rTod5OldHarmonicCartesianFlux B i (z,actualGraphSpatialLiftSlope v z)) y)=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro v B us law
  obtain ⟨S₀,S₁,P,P0,J,J0,price⟩:=
    c30rTod5_the_same_bounded_old_uncut_maximal_graph_has_one_native_cartesian_gradient_bound_and_strict_pressure_floor_on_its_entire_harmonic_end
      N Qe k r eAF AF T Tread u r₀ A A0 height us law
  have eq:=c30rTod5_the_actual_old_uncut_maximal_section_pays_its_original_classical_harmonic_cartesian_stationary_flux_on_the_whole_same_physical_end
    N Qe k r eAF AF u us law
  obtain ⟨R₀,Rr,RP,RD,kt,ks,kS,ki,cut⟩:=AF
  let R:=max (max r r₀) (max N.cutRadius S₀)
  let O:=restActualExteriorOpen R
  have Oo:IsOpen O:=rest_actual_exterior_isOpen R
  have rR:r≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have r₀R:r₀≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have NR:N.cutRadius≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have SR:S₀≤R:=(le_max_right _ _).trans (le_max_right _ _)
  have useK (y:V)(Y:y∈O):y∈k.target:=by
    rw [kt]
    exact Rr.trans (rR.trans_lt Y)
  have VS:ContDiffOn ℝ ∞ v O:=
    contDiffOn_const.mul (us.comp_contMDiffOn (ki.mono useK)).contDiffOn
  have BS:ContDiffOn ℝ ∞ B O:=by
    change ContDiffOn ℝ ∞ (fun y:V=>fun i:Ix4=>fun j:Ix4=>B y i j) O
    refine contDiffOn_pi.mpr (fun i=>contDiffOn_pi.mpr (fun j=>?_))
    have s:ContDiff ℝ ∞ (restTimeWrittenSlice τ):=
      contDiff_const.add restSpatialToSpaceTime.contDiff
    exact (N.A.toPhysicalChart.metricSmooth i j).comp s.contDiffOn
      (fun y Y=>N.cutDomain y (NR.trans_lt Y))
  let p:=actualGraphSpatialLiftSlope v
  let g:Cov2:=fun z=>B (actualAxisRepack z).2
  have grad (y:V)(Y:y∈O)(i:Ix3):|fderiv ℝ v y (endUnitAxis i)|≤J:=
    (price y (SR.trans_lt Y)).1 i
  have pgrad (y:V)(Y:y∈O)(i:Ix3):|p y i|≤J:=by
    change |(actualGraphFullJetDisplay v y).2.2 i|≤J
    rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis]
    exact grad y Y i
  have pr (y:V)(Y:y∈O):P≤c30rTod5OldStationaryMetricPressure (B y,p y):=by
    have d:stationaryGraphPressure g (actualGraphVerticalPhysicalSlope v)
        (actualGraphTiltedRepackImmersion v y)=c30rTod5OldStationaryMetricPressure (B y,p y):=by
      unfold g p c30rTod5OldStationaryMetricPressure stationaryGraphPressure
        actualGraphVerticalPhysicalSlope actualGraphTiltedRepackImmersion actualGraphSpatialLiftSlope
      simp only [actualAxisRepack.apply_symm_apply] <;> rfl
    rw [←d]
    exact (price y (SR.trans_lt Y)).2
  have into (y:V)(Y:y∈O):(B y,p y)∈c30rTod5OldStationaryMetricPressureDomain:=
    ⟨N.A.toPhysicalChart.negativeDet _ (N.cutDomain y (NR.trans_lt Y)),P0.trans_le (pr y Y)⟩
  have pS:ContDiffOn ℝ ∞ p O:=by
    let Z:=fun (z:ActualGraphFullJet)=>z.2.2
    have ZS:ContDiff ℝ ∞ Z:=contDiff_snd.comp contDiff_snd
    change ContDiffOn ℝ ∞ (Z ∘ actualGraphFullJetDisplay v) O
    exact ZS.comp_contDiffOn (actualGraph_full_jet_local_regular O Oo v ∞ (by simpa using VS))
  have fS (i:Ix3):ContDiffOn ℝ ∞ (fun y=>c30rTod5OldHarmonicCartesianFlux B i (y,p y)) O:=by
    simp_rw [c30rTod5_the_real_cartesian_flux_is_an_exact_composition_with_the_same_smooth_metric_slope_map]
    exact (c30rTod5_the_actual_cartesian_stationary_flux_has_one_open_smooth_metric_pressure_domain.2.2 i).comp
      (BS.prodMk pS) into
  refine ⟨R,S₁.trans SR,P,P0,J,J0,Oo,VS,fS,fun y Y=>?_⟩
  have h:|v y|≤N.a*A:=by
    dsimp [v];rw [abs_mul,abs_of_pos N.a0]
    exact mul_le_mul_of_nonneg_left (height y (useK y Y) (r₀R.trans_lt Y)) N.a0.le
  have pN:‖p y‖≤3*J:=by
    have e:=sum_smul_endUnitAxis (p y)
    rw [←e]
    calc
      _≤∑i:Ix3,‖p y i • endUnitAxis i‖:=norm_sum_le _ _
      _≤∑_:Ix3,J:=Finset.sum_le_sum (fun i _=>by
        have a:‖endUnitAxis i‖=1:=by
          rw [endUnitAxis_basis]
          exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
        rw [norm_smul,Real.norm_eq_abs,a,mul_one]
        exact pgrad y Y i)
      _=_:=by simp
  exact ⟨h,c30rTod5_the_actual_spatial_basis_rows_bound_the_true_scalar_linear_slot _ J J0 (grad y Y),
    pN,pr y Y,eq y (rR.trans_lt Y)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_uncut_old_section_pays_its_whole_classical_harmonic_tail_with_pressure_and_norm_bounds_before_centering
