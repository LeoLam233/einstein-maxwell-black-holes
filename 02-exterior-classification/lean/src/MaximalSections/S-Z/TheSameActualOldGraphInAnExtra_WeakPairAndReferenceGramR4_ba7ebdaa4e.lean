import C30RTod5TheActualUnweightedCartesianWeakTestAndItsPositiveGraphPressureCarryExactlyTheSameNativeHeightAndVolumeInTheExtraPhysicalAnnulus
import C30RTod5TheOriginalWeakStationaryTestKeepsItsUnweightedPairedFluxOnTheTwoActualAdditionalCartesianAnnuliR3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_INDUCED_METRIC_ATLAS_OVERLAP_R3

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X]
 [IsManifold CutModel ∞ X][T2Space X][MeasurableSpace X][BorelSpace X]
 [Nonempty X][SecondCountableTopology X][CompactSpace X][PreconnectedSpace X]

set_option maxHeartbeats 0 in
/-- The extra Cartesian chart receives its positive graph pressure,
its exact weak-test scalar, and the volume of the same physical
annulus from the actually solved compact graph. Its graph is not
renewed or normalized again. -/
theorem c30rTod5_the_same_solved_graph_in_a_real_extra_cartesian_chart_has_the_literal_pressure_weak_pair_and_same_reference_gram
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (D:ActualFillingNativeADMAtlas A)(s:ℝ)(u:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)
    (he:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
    (e:OpenPartialHomeomorph X SpaceModel)(x p:X)(hx:x∈(A.chart p).source)(ex:x∈e.source)
    (G:Cov2)(z:SpaceTimeModel)
    (FGs:(G z).transpose=G z)(FGn:(G z).det<0):
    let R:=D.registerSameHeight s u
      (fun q=>(contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he q))).of_le (by simp)) P
    let flux:=∑ i:Ix3,
      chartDirectional (endUnitAxis i) (u∘(A.chart x).symm) (A.chart x x)*
        R.current.field x (A.chart x x) i
    let y:=(A.chart p) x
    let ζ:=actualFillingNativeADMRead p y
    let H:=D.metricAt s p
    let F:SpaceModel→SpaceModel:=(A.chart p)∘e.symm
    let w:=u∘e.symm
    let J:=actualSpatialTransferMatrix (fderiv ℝ F (e x))
    let B:=actualFillingStationaryBlock J
    let Γ:=actualFillingAdaptedSpatialMetric (G z)
    (H ζ).det<0→(H ζ).transpose=H ζ→
    A.metric p y=actualFillingAdaptedSpatialMetric (H ζ)→
    DifferentiableAt ℝ F (e x)→IsUnit J.det→G z=B.transpose*H ζ*B→
    (Γ=actualNativeSpatialMetricPull (A.metric p) F (e x)) ∧
    DifferentiableAt ℝ w (e x) ∧
    0<stationaryGraphPressure G (fun _ i=>fderiv ℝ w (e x) (endUnitAxis i)) z ∧
    Real.sqrt Γ.det*flux=
      ∑i:Ix3,fderiv ℝ w (e x) (endUnitAxis i)*
        stationaryGraphSpatialFlux G (fun _ i=>fderiv ℝ w (e x) (endUnitAxis i)) z i:=by
  intro R flux y ζ H F w J B Γ
  -- Here the reference block is evaluated directly as a matrix.
  intro hn hs ref fd ju met
  let a:=u∘(A.chart p).symm
  have fy:F (e x)=y:=congrArg (A.chart p) (e.left_inv ex)
  have Y:y∈(A.chart p).target:=(A.chart p).map_source hx
  have Ad:DifferentiableAt ℝ a y:=
    ((contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))).contDiffAt
      ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have near:∀ᶠ v in 𝓝 (e x),v∈e.target∩e.symm ⁻¹' (A.chart p).source:=by
    have O:=e.continuousOn_symm.isOpen_inter_preimage e.open_target (A.chart p).open_source
    refine O.eventually_mem ⟨e.map_source ex,?_⟩
    change e.symm (e x)∈(A.chart p).source
    rw [e.left_inv ex]
    exact hx
  have heights:w=ᶠ[𝓝 (e x)] a∘F:=by
    filter_upwards [near] with v V
    change u (e.symm v)=u ((A.chart p).symm ((A.chart p) (e.symm v)))
    rw [(A.chart p).left_inv (show e.symm v∈(A.chart p).source from V.2)]
  have diff:DifferentiableAt ℝ (a∘F) (e x):=
    (show DifferentiableAt ℝ a (F (e x)) by rw [fy];exact Ad).comp _ fd
  have wd:DifferentiableAt ℝ w (e x):=diff.congr_of_eventuallyEq heights
  let p₀:=actualFillingNativeGraphSlope A u p
  let p₁:GraphSlopeField:=fun _ i=>fderiv ℝ w (e x) (endUnitAxis i)
  have old(i:Ix3):p₀ ζ i=fderiv ℝ a (F (e x)) (endUnitAxis i):=by
    rw [fy]
    unfold p₀ actualFillingNativeGraphSlope
    change chartDirectional (endUnitAxis i) a (actualAxisRepack (actualAxisRepack.symm (0,y))).2=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have new(i:Ix3):p₁ z i=fderiv ℝ (a∘F) (e x) (endUnitAxis i):=by rw [←heights.fderiv_eq]
  have is (G:Matrix Ix4 Ix4 ℝ)(h:G.transpose=G):(G⁻¹).transpose=G⁻¹:=by rw [Matrix.transpose_nonsing_inv,h]
  have press:0<stationaryGraphPressure H p₀ ζ:=P p y Y
  have refD:0<(A.metric p (F (e x))).det:=by rw [fy];exact A.metricPositive p y Y
  have paid:=c30rTod5_an_actual_time_preserving_cartesian_rechart_transfers_the_same_graph_pressure_and_the_same_weak_maximal_flux_and_its_measure
    H G ζ z p₀ p₁ (A.metric p) a F (e x) fd ju (fy.symm ▸ Ad) refD
    (isUnit_iff_ne_zero.mpr hn.ne) (isUnit_iff_ne_zero.mpr FGn.ne) (is _ hs) (is _ FGs)
    old new met press
  have gr:Γ=actualNativeSpatialMetricPull (A.metric p) F (e x):=by
    change actualFillingAdaptedSpatialMetric (G z)=J.transpose*A.metric p (F (e x))*J
    rw [met,actualFilling_true_spatial_block_overlap,fy,ref]
  obtain ⟨_,_,reads,_⟩:=
    c30rTod5_the_actual_maximal_graph_on_its_closed_filling_owns_its_padded_end_tests_and_the_same_continuous_flux_in_every_original_chart
      A D s u u U U he P zero 1 (fun _=>Or.inr Filter.EventuallyEq.rfl)
  have fe:flux=(∑i:Ix3,p₀ ζ i*stationaryGraphSpatialFlux H p₀ ζ i)/
      actualHorizontalChartDensity (A.metric p) (F (e x)):=by
    rw [fy,show flux=_ from reads p x hx]
    congr 1
  refine ⟨gr,wd,paid.1,?_⟩
  rw [fe,gr]
  exact paid.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_solved_graph_in_a_real_extra_cartesian_chart_has_the_literal_pressure_weak_pair_and_same_reference_gram
