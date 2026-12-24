import C30RTod5TheSameMatchedPhysicalTimeRetainsEveryTrueOriginalHarmonicCartesianDomainAndEveryInnerZeroEvent
import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2
import C30RTod5TheActualHarmonicLogGramCongruenceAndItsFixedCompactDiagonalFactorsKeepEveryTrueDerivativeR2
import C30RTod5TheSameActualHarmonicFarProductSuppliesItsWholeOriginalStationaryClockAndMatchingApertureR4
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

local notation "Q" => OrbitSpace H.flow H.outside

/-- The old harmonic large-radius product itself, in a local
logarithmic ratio coordinate. The event, physical time, and normalized
four-metric all come from the same original matched ADM chart; this
does not put an independently chosen nearly-flat metric on an old graph. -/
theorem c30rTod5_the_matched_old_ADM_product_reads_its_true_centered_log_metric_and_clock_throughout_one_actual_four_dimensional_buffer
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph Q V)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e r)
    (T:M→ℝ)(Tread:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (q:V)(ε:ℝ)(ep:0<ε)(W:Set E)(Wo:IsOpen W)
    (Wr:∀z∈W,0<axisRead 1 z)
    (far:∀z∈W,r<‖actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)‖):
    let ψ:=c30rTod5HarmonicLogRatioShape
    let F:=fun w:E=>actualAxisRepack.symm (0,q)+ε • ψ w
    let A:=fun w:E=>restMassActualProductChartRead N.product k N.a⁻¹ (F w)
    let X:=fun w:E=>(A w).val
    let B:=fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q ε y))
    let G:=c30rTod5HarmonicLogWrittenMetric B
    ContMDiffOn STModel STModel ∞ X W ∧
    (∀ z∈W,let y:=actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)
      y∈k.target ∧ N.product.symm (A z)=(N.a⁻¹*(ε*axisRead 0 z),k.symm y) ∧
      T (X z)=N.a⁻¹*(ε*axisRead 0 z) ∧ (G z)=
        (ε⁻¹^2) • restMassActualNativeSpacetimeTensorPull X H.g z):=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  intro ψ F A X B G
  obtain ⟨R,Rr,RP,RD,kt,_,_,ki,cut⟩:=AF
  let Y:=fun w:E=>actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver w)
  let P:=fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val
  let U:=restActualGraphProjection ⁻¹' k.target
  have Uo:IsOpen U:=k.open_target.preimage restActualGraphProjection.continuous
  have Ps:ContMDiffOn STModel STModel ∞ P U:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth N.product k N.a⁻¹ N.productSmooth ki)
  let raw:=restMassActualNativeSpacetimeTensorPull P H.g
  have geometry (z:E)(Z:z∈W) :=
    c30rTod5_the_actual_harmonic_log_ratio_dilation_retains_its_complete_cartesian_physical_tensor_and_true_time_slot
      raw q ε ep z (Wr z Z)
  have xy(z:E)(Z:z∈W):(actualAxisRepack (F z)).2=Y z:=by
    have s:=(c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape z (Wr z Z)).1
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),q)+ε • ψ z)).2=_
    rw [map_add,map_smul,actualAxisRepack.apply_symm_apply]
    change q+ε • (actualAxisRepack (ψ z)).2=_
    rw [s]
    rfl
  have fAir(z:E)(Z:z∈W):F z=restTimeWrittenSlice (ε*axisRead 0 z) (Y z):=by
    have gp:restActualGraphProjection (F z)=Y z:=xy z Z
    have eq:normOriginalRestDensitySpatialCL (F z)=Y z:=
      (rest_mass_actual_harmonic_true_graph_projection_eq_spatial (F z)).symm.trans gp
    calc
      F z=restTimeWrittenSlice (axisRead 0 (F z)) (normOriginalRestDensitySpatialCL (F z)):=
        (rest_mass_actual_written_time_and_space_reconstitute_same_point (F z)).symm
      _=_:=by rw [(geometry z Z).2.1 z,eq]
  have into:MapsTo F W U:=by
    intro z Z
    change restActualGraphProjection (F z)∈k.target
    rw [fAir z Z,rest_actual_graph_projection_slice,kt]
    exact lt_trans Rr (far z Z)
  have Fs:ContMDiffOn STModel STModel ∞ F W:=by
    intro z Z
    exact ((geometry z Z).1.contDiffWithinAt).contMDiffWithinAt
  have Xs:ContMDiffOn STModel STModel ∞ X W:=Ps.comp Fs into
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ N R RD).toPhysicalChart
  have Qraw:EqOn raw C.metric (U∩normActualRestPhysicalFarCoordinates R):=
    rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ N R RD RP k cut ki
  have sameMetric:C.metric=N.A.toPhysicalChart.metric:=
    (rest_mass_actual_same_original_whole_stationary_chart_literal_fields H τ N R RD).1
  have rawAt(z:E)(Z:z∈W):raw (F z)=B (c30rTod5HarmonicLogSpatialReceiver z):=by
    have rr:R<‖Y z‖:=lt_trans Rr (far z Z)
    have read(t:ℝ):restTimeWrittenSlice t (Y z)∈normActualRestPhysicalFarCoordinates R:=by
      change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t (Y z))‖
      rw [rest_mass_actual_harmonic_slice_density_projection]
      exact rr
    have comp:raw (F z)=C.metric (F z):=Qraw ⟨into Z,by rw [fAir z Z];exact read _⟩
    rw [comp,fAir z Z,rest_actual_graph_original_metric_constant_along_true_time_fiber C (Y z) τ
      (ε*axisRead 0 z) (fun t _=>read t),sameMetric] <;> rfl
  refine ⟨Xs,?_⟩
  intro z Z y
  have event:N.product.symm (A z)=(N.a⁻¹*(ε*axisRead 0 z),k.symm (Y z)):=by
    change N.product.symm (N.product (N.a⁻¹*axisRead 0 (F z),k.symm (restActualGraphProjection (F z))))=_
    rw [N.product.symm_apply_apply,(geometry z Z).2.1 z,fAir z Z,rest_actual_graph_projection_slice]
  have t:T (X z)=N.a⁻¹*(ε*axisRead 0 z):=
    congrArg Prod.fst ((Tread (A z)).symm.trans event)
  have xt:Y z∈k.target:=by rw [kt];exact lt_trans Rr (far z Z)
  refine ⟨xt,event,t,?_⟩
  have dF:DifferentiableAt ℝ F z:=(geometry z Z).1.differentiableAt (by simp)
  have dP:MDifferentiableAt STModel STModel P (F z):=
    (Ps.contMDiffAt (Uo.mem_nhds (into Z))).mdifferentiableAt (by simp)
  have dep:restMassActualNativeSpacetimeTensorPull X H.g z=
      (actualChartJacobian F z).transpose*raw (F z)*actualChartJacobian F z:=
    the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
      P X H.g F z dF dP (Filter.EventuallyEq.rfl)
  have J:actualChartJacobian F z=normalizedRindlerShapeJacobian F z:=by
    ext i j
    exact actual_axis_jacobian F z dF i j
  rw [dep,J]
  have K:=(geometry z Z).2.2.2
  dsimp only at K
  rw [rawAt z Z] at K
  exact (c30rTod5_the_log_harmonic_gram_has_the_exact_true_diagonal_column_factors B z).trans
    ((by
      have s:=(c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape z (Wr z Z)).1
      rw [s,rawAt z Z]
      exact K.symm))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_matched_old_ADM_product_reads_its_true_centered_log_metric_and_clock_throughout_one_actual_four_dimensional_buffer
