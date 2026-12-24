import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import integration_tod3.RecoveryActualNativeOriginalRankOneTensorsBeforeAnySpinOrModelCoordinates
import integration_tod3.RestActualOriginalHarmonicBChart
import integration_tod3.RestActualPhysicalGraphNativeMetricCore

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem same_native_orbit_Gram_in_any_true_smooth_section_product
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (B:MetricField M)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (z:SpaceTimeModel)
    (hz:restActualGraphProjection z∈e.target) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let p:=restMassActualProductChartRead D.product e D.a⁻¹ z
    let q:=H.actualOrbitProjection p
    let X:=actualRecoveryOriginalNativeOrbitRead H A q
    let s:=fun w:SpaceTimeModel=>(restMassActualProductChartRead D.product e D.a⁻¹ w).val
    let L:SpaceTimeModel→L[ℝ]TVec p.val:=mfderiv NativeSpaceTimeModel STModel s z
    let dX:TVec p.val→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel X p.val
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀b,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart b) b ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart b).symm (A.chart b b)) →
    (∀b x,A.metric b x=restMassActualNativeSpatialSectionPull (κ∘(A.chart b).symm) B x) →
    ∀v w:SpaceTimeModel,endMatrixPair (A.metric q (A.chart q q)) (dX (L v)) (dX (L w))=
      endMatrixPair (restMassActualNativeSpatialSectionPull (κ∘e.symm) B (restActualGraphProjection z))
        (restActualGraphProjection v) (restActualGraphProjection w) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ p q X s L dX ec σC cmp hA v w
  let π:=restActualGraphProjection
  let F:SpaceModel→SpaceModel:=A.chart q∘e.symm
  have qp:q=e.symm (π z):=D.orbit _ _
  have oq:q∈e.source:=qp.symm ▸ e.map_target hz
  have eqz:e q=π z:=by rw [qp,e.right_inv hz]
  have qr (a:H.actualOutsideOpen):H.actualOrbitProjection a=(D.product.symm a).2:=by
    have h:=D.orbit (D.product.symm a).1 (D.product.symm a).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at h;exact h
  have xc:ContMDiffAt STModel NativeSpaceModel ∞ X p.val:=by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=NativeSpaceModel) (U:=H.actualOutsideOpen) (f:=X) (x:=p)).mp
    have fn:(fun a:H.actualOutsideOpen=>X a.val)=fun a=>A.chart q (D.product.symm a).2 := by
      funext a
      change actualRecoveryExtendDOC H (0:SpaceModel) (fun r=>A.chart q (H.actualOrbitProjection r)) a.val=_
      rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ a,qr]
    rw [fn]
    have zq:ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) (D.product.symm p).2:=qr p ▸ (cmp q).1
    exact zq.comp p (contMDiff_snd.comp D.productInverseSmooth).contMDiffAt
  have sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s z:=by
    have b:=rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth ec
    exact (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp z
      ((b z hz).contMDiffAt ((e.open_target.preimage π.continuous).mem_nhds hz))
  have kc:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp σC
  have ei:ContMDiffAt NativeSpaceModel CutModel ∞ e.symm (π z):=ec.contMDiffAt (e.open_target.mem_nhds hz)
  have ac:ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) (e.symm (π z)) :=
    (congrArg (fun b=>ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) b) qp).mp (cmp q).1
  have Fc:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ F (π z):=ac.comp (π z) ei
  have Fd:DifferentiableAt ℝ F (π z):=(contMDiffAt_iff_contDiffAt.mp Fc).differentiableAt (by simp)
  have composed:X∘s=F∘π:=by
    funext a
    let atP:=restMassActualProductChartRead D.product e D.a⁻¹ a
    change actualRecoveryExtendDOC H (0:SpaceModel) (fun v=>A.chart q (H.actualOrbitProjection v)) atP.val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ atP]
    change A.chart q (H.actualOrbitProjection (D.product (D.a⁻¹*a 0,e.symm (π a))))=_
    rw [D.orbit];rfl
  have jets (v:SpaceTimeModel):dX (L v)=fderiv ℝ F (π z) (π v):=by
    have a:=mfderiv_comp_apply z (show MDifferentiableAt STModel NativeSpaceModel X (s z) from xc.mdifferentiableAt (by simp))
      (sc.mdifferentiableAt (by simp)) v
    change mfderiv NativeSpaceTimeModel NativeSpaceModel (X∘s) z v=dX (L v) at a
    rw [composed,mfderiv_eq_fderiv,fderiv_comp z Fd π.differentiableAt,π.fderiv] at a
    exact a.symm
  have sraw:ContMDiffAt NativeSpaceModel STModel ∞ (κ∘e.symm) (e q):=eqz.symm ▸ kc.contMDiffAt.comp (π z) ei
  have sq:ContMDiffAt NativeSpaceModel STModel ∞ (κ∘(A.chart q).symm) (A.chart q q):=kc.contMDiffAt.comp _ (cmp q).2
  have gram:=rest_mass_actual_native_section_metric_overlap_from_actual_maps κ B e (A.chart q) q ⟨oq,A.memSource q⟩ sraw sq (eqz.symm ▸ Fd)
  change restMassActualNativeSpatialSectionPull (κ∘e.symm) B (e q)=
    actualNativeSpatialMetricPull (restMassActualNativeSpatialSectionPull (κ∘(A.chart q).symm) B) F (e q) at gram
  rw [eqz] at gram
  have fz:F (π z)=A.chart q q:=by change A.chart q (e.symm (π z))=_;rw [←qp]
  rw [jets,jets,gram,actual_recovery_arbitrary_vectors_in_a_native_spatial_metric_pull,fz,hA]

theorem kn_actual_the_unreflected_harmonic_ADM_Schur_measurement_is_paid_by_the_same_optical_section_in_any_genuine_Dirac_atlas_using_the_derivative_of_the_actual_raw_rechart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (metric seed:MetricField M) (original:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u seed z)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (R:ℝ) (hc:D.cutRadius≤R) (hp:D.productRadius≤R)
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q y,A.metric q y=restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘(A.chart q).symm) metric y) →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q)) →
    ContMDiff CutModel STModel ∞ σ →
    ∀y∈e.target,R<‖y‖→actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric
      (restTimeWrittenSlice τ y) (restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘e.symm) metric y) (Real.exp (u (e.symm y))) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ec hA cmp σC y hy hr
  let z:=restTimeWrittenSlice τ y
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
      endMatrixPair (restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘e.symm) metric y) (restActualGraphProjection v) (restActualGraphProjection w):=by
    have h:=same_native_orbit_Gram_in_any_true_smooth_section_product H D σ metric A e z zt ec σC cmp hA v w
    change _=endMatrixPair (restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘e.symm) metric (restActualGraphProjection z)) _ _ at h
    rwa [πz] at h
  let T:=D.a⁻¹ • H.T p.val
  have time:L (eAxis 0)=T:=actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector H D e z zt ec
  have t1:t T=1:=actual_recovery_original_normalized_section_clock_differential_is_one_before_ANY_model H D σ σC p
  have old:=original p
  rw [←nn]
  exact actual_recovery_original_inverse_transports_to_the_same_written_original_metric
    (actualRecoveryRealTwoLegs (H.g p.val)) T t.toLinearMap dX.toLinearMap (N p.val) npos D.A.toPhysicalChart.metric z
    (restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘e.symm) metric y) (A.metric q (A.chart q q)) L.toLinearMap time t1 read spatial (fun v w=>(old v w).1)

theorem kn_actual_the_original_stationary_input_chooses_its_own_smooth_harmonic_end_and_all_large_ADM_spheres_have_the_true_static_Schur_geometry_of_the_very_same_section_without_any_competing_spatial_handedness
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (metric seed:MetricField M)
    (original:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u seed z) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
    (∀q y,A.metric q y=restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘(A.chart q).symm) metric y) →
    (∀b,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart b) b ∧
      ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart b).symm (A.chart b b)) →
    ∃(r S₀:ℝ) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),r≤S₀ ∧
      D.cutRadius≤S₀ ∧ D.productRadius≤r ∧ e.target={y|r<‖y‖} ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target ∧
      (∀y∈e.target,(D.product (0,e.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) ∧
      ∀y,S₀<‖y‖→actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
        (restMassActualNativeSpatialSectionPull ((fun b=>(σ b).val)∘e.symm) metric y) (Real.exp (u (e.symm y))) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro σC native cmp
  obtain ⟨r,pr,e,tar,ec,ei,cut⟩:=rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  let S₀:=max r D.cutRadius
  have rs:r≤S₀:=le_max_left _ _
  have cs:D.cutRadius≤S₀:=le_max_right _ _
  refine ⟨r,S₀,e,rs,cs,pr,tar,ec,ei,cut,?_⟩
  intro y hy
  have source:y∈e.target:=by rw [tar];exact rs.trans_lt hy
  exact kn_actual_the_unreflected_harmonic_ADM_Schur_measurement_is_paid_by_the_same_optical_section_in_any_genuine_Dirac_atlas_using_the_derivative_of_the_actual_raw_rechart
    H D σ A u metric seed original e S₀ cs (pr.trans rs) cut ei native cmp σC y source hy

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_unreflected_harmonic_ADM_Schur_measurement_is_paid_by_the_same_optical_section_in_any_genuine_Dirac_atlas_using_the_derivative_of_the_actual_raw_rechart
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_stationary_input_chooses_its_own_smooth_harmonic_end_and_all_large_ADM_spheres_have_the_true_static_Schur_geometry_of_the_very_same_section_without_any_competing_spatial_handedness
