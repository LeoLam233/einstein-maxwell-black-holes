import C30RTod5TheSameUnnormalizedOriginalClockHasTheActualInverseShiftInputFromItsOwnFasterCovariantHarmonicMixedRowR4
import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

set_option maxHeartbeats 0 in

set_option maxHeartbeats 0 in
/-- The true old Cartesian tensor is already smooth on its
physical outer domain. The actual nonlinear cutoff has no
regularity loss at either physical transition endpoint. -/
theorem c30rTod5_the_old_harmonic_cutoff_tensor_is_smooth_as_one_literal_cartesian_field_on_its_own_true_outer_domain
    (D:RestActualOriginalPhysicalEndReceipt H τ)(R:ℝ)(RD:D.cutRadius≤R)(RP:D.productRadius≤R)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (et:e.target={y|R<‖y‖})
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)):
    letI:=H.actualOrbitChartedSpace
    ContMDiffOn CutModel CutModel ∞ e.symm e.target→
    let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead D.product e 1 z).val
    let G:=fun y:SpaceModel=>restMassActualNativeSpacetimeTensorPull V H.g (restTimeWrittenSlice 0 y)
    let M:=c30rTod5ActualTimeSpatialBlock (-D.a^2) (1:Matrix Ix3 Ix3 ℝ)
    (∀i j,ContDiffOn ℝ ∞ (fun y=>G y i j) e.target) ∧
      ∀ (ε:ℝ)(O:Set SpaceModel),O⊆e.target→(∀y∈O,0<‖y‖)→
        (∀y∈O,(G y).det≠0 ∧ ((G y)⁻¹) 0 0<0)→
        M.det≠0→(M⁻¹) 0 0<0→
        ∀i j,ContDiffOn ℝ ∞ (fun y=>c30rTod5GenuineNativeTemporalCutoff (G y) M (Real.smoothTransition ((‖y‖-ε)/ε)) i j) O:=by
  letI:=H.actualOrbitChartedSpace
  intro he V G M
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
  let F:=restMassActualNativeSpacetimeTensorPull
    (fun z:SpaceTimeModel=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
  let c:Ix4→ℝ:=Fin.cases D.a (fun _=>1)
  have far(y:SpaceModel)(hy:y∈e.target)(t:ℝ):restTimeWrittenSlice t y∈normActualRestPhysicalFarCoordinates R:=by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t y)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    rw [et] at hy
    exact hy
  have exactG(y:SpaceModel)(hy:y∈e.target)(i j:Ix4):
      G y i j=(c i*c j)*(C.state τ (.inl (i,j)) y+originalRestFlatMetric i j):=by
    have X:restActualGraphProjection (restTimeWrittenSlice 0 y)∈e.target:=by rw [rest_actual_graph_projection_slice];exact hy
    have f:F (restTimeWrittenSlice 0 y)=C.metric (restTimeWrittenSlice 0 y):=
      rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D R RD RP e cut he ⟨X,far y hy 0⟩
    have read: G y i j=c i*c j*F (restTimeWrittenSlice (D.a*0) y) i j:=
      c30rTod5_the_actual_original_clock_and_the_same_harmonic_time_give_exactly_the_same_native_metric_columns D e he 0 y hy i j
    rw [mul_zero,f,rest_actual_graph_original_metric_constant_along_true_time_fiber C y τ 0 (fun b _=>far y hy b)] at read
    change G y i j=_
    rw [read]
    change c i*c j*C.metric (restTimeWrittenSlice τ y) i j=
      c i*c j*(C.metric (restTimeWrittenSlice τ y) i j-originalRestFlatMetric i j+originalRestFlatMetric i j)
    rw [sub_add_cancel]
  have GC(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>G y i j) e.target:=by
    have X:=rest_original_stationary_state_smooth C τ (.inl (i,j)) e.target (fun y hy=>far y hy τ)
    exact (contDiffOn_const.mul (X.add contDiffOn_const)).congr (fun y hy=>exactG y hy i j)
  refine ⟨GC,?_⟩
  intro ε O sub pos good md mt
  have normS:ContDiffOn ℝ ∞ (fun y:SpaceModel=>‖y‖) O:=
    fun y hy=>(contDiffAt_norm ℝ (ne_zero_of_norm_ne_zero (pos y hy).ne')).contDiffWithinAt
  have cS:ContDiffOn ℝ ∞ (fun y:SpaceModel=>Real.smoothTransition ((‖y‖-ε)/ε)) O:=
    Real.smoothTransition.contDiff.comp_contDiffOn ((normS.sub contDiffOn_const).div_const _)
  exact c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
    O G (fun _=>M) _ cS (fun i j=>(GC i j).mono sub) (fun _ _=>contDiffOn_const)
      (fun y hy=>(good y hy).1) (fun _ _=>md) (fun y hy=>(good y hy).2) (fun _ _=>mt)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_harmonic_cutoff_tensor_is_smooth_as_one_literal_cartesian_field_on_its_own_true_outer_domain
