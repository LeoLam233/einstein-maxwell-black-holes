import integration_tod3.RecoveryActualHarmonicADMProductUsesTheActualSpatialAtlasMetricOnTheWholeTangent
import integration_tod3.RecoveryActualEveryNativeAtlasChartIsSmoothOnItsEntireOriginalOrbitWindow

/-! Bare coordinate marking on the original harmonic outer tube, not a
postulated static ADM block. The original physical stationary inverse
proved from the forward horizontal slice is pulled along that exact
same harmonic product to derive the complete written static read. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
theorem actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
    (g:MetricField M) (s:SpaceTimeModel→M) (z v w:SpaceTimeModel) :
    let L:SpaceTimeModel→L[ℝ]TVec (s z):=mfderiv NativeSpaceTimeModel STModel s z
    chartB (restMassActualNativeSpacetimeTensorPull s g) z v w=g (s z) (L v) (L w) := by
  intro L
  rw [chartB_eval]
  change (∑i:Ix4,∑j:Ix4,g (s z) (L (eAxis i)) (L (eAxis j))*(v i*w j))=_
  conv_rhs => rw [←sum_smul_eAxis v,←sum_smul_eAxis w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_recovery_same_original_harmonic_end_static_ADM_tensor_is_forced_by_the_real_forward_slices
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (slots:∀z,actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z)
    (o:OrbitSpace H.flow H.outside) (R:ℝ) (hc:D.cutRadius≤R) (hp:D.productRadius≤R)
    (cut:∀y∈(A.chart o).target,(D.product (0,(A.chart o).symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (tr:∀b c x,x∈(A.chart b).source∩(A.chart c).source→ContDiffAt ℝ ∞ (A.transition b c) (A.chart b x)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q)) →
    ContMDiff CutModel STModel ∞ σ →
    ∀y∈(A.chart o).target,R<‖y‖→actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric
      (restTimeWrittenSlice τ y) (A.metric o y) (Real.exp (u ((A.chart o).symm y))) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro cmp σC y hy hr
  let z:=restTimeWrittenSlice τ y
  let e:=A.chart o
  let S:=restMassActualProductChartRead D.product e D.a⁻¹
  let s:=fun v:SpaceTimeModel=>(S v).val
  let p:=S z
  let q:=H.actualOrbitProjection p
  let N:=actualRecoveryOriginalOrbitLapse H u
  let t:TVec p.val→L[ℝ]ℝ:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) p.val
  let dX:TVec p.val→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) p.val
  let L:SpaceTimeModel→L[ℝ]TVec p.val:=mfderiv NativeSpaceTimeModel STModel s z
  have πz:restActualGraphProjection z=y:=rest_actual_graph_projection_slice τ y
  have zt:restActualGraphProjection z∈e.target:=πz.symm ▸ hy
  have qp:q=e.symm y := by
    change H.actualOrbitProjection (D.product (D.a⁻¹*z 0,e.symm (restActualGraphProjection z)))=e.symm y
    rw [D.orbit,πz]
  have nn:N p.val=Real.exp (u (e.symm y)):= (actual_recovery_extended_DOC_read_on_its_physical_source H (1:ℝ)
    (fun v=>Real.exp (u (H.actualOrbitProjection v))) p).trans (congrArg (fun b=>Real.exp (u b)) qp)
  have npos:0<N p.val:=nn.symm ▸ Real.exp_pos _
  have ec:=actual_recovery_native_pointwise_compatibility_gives_every_smooth_inverse_on_whole_orbit_chart A tr cmp o
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  have written:g z=D.A.toPhysicalChart.metric z:=
    rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D R hc hp e cut ec
      ⟨zt,show z∈normActualRestPhysicalFarCoordinates R from by
        change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ y)‖;rwa [rest_mass_actual_harmonic_slice_density_projection]⟩
  have read (v w:SpaceTimeModel) : chartB D.A.toPhysicalChart.metric z v w=H.g p.val (L v) (L w):=by
    have eq:chartB D.A.toPhysicalChart.metric z v w=chartB g z v w:=by
      rw [chartB_eval,chartB_eval,←written]
    exact eq.trans (actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g s z v w)
  have spatial (v w:SpaceTimeModel) : endMatrixPair (A.metric q (A.chart q q)) (dX (L v)) (dX (L w))=
      endMatrixPair (A.metric o y) (restActualGraphProjection v) (restActualGraphProjection w):=by
    have h:=actual_recovery_native_metric_jet_in_the_true_harmonic_product_is_the_original_orbit_metric H D A o z zt ec (cmp q).1 v w
    change _=endMatrixPair (A.metric o (restActualGraphProjection z)) _ _ at h
    rwa [πz] at h
  let T:=D.a⁻¹ • H.T p.val
  have time:L (eAxis 0)=T:=actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector H D e z zt ec
  have t1:t T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ σC p
  have old:=actual_recovery_original_static_slice_slots_for_the_same_H_Maxwell_give_the_full_original_inverse H D σ A u θ slots σC p
  rw [←nn]
  exact actual_recovery_original_inverse_transports_to_the_same_written_original_metric
    (actualRecoveryRealTwoLegs (H.g p.val)) T t.toLinearMap dX.toLinearMap (N p.val) npos D.A.toPhysicalChart.metric z
    (A.metric o y) (A.metric q (A.chart q q)) L.toLinearMap time t1 read spatial (fun v w=>(old v w).1)

#print axioms actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
#print axioms actual_recovery_same_original_harmonic_end_static_ADM_tensor_is_forced_by_the_real_forward_slices
end
end EMClassification.Tod3.Recovery