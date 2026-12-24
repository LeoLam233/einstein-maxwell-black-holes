import integration_tod3.RecoveryActualForwardOriginalStaticSliceContractionsSupplyTheEntirePremodelPair
import integration_tod3.RestActualOriginalNativeProductHarmonicMetric

/-! The original stationary product in the physical outer atlas. Its
time axis differentiates to the normalized original Killing field; all
native orbit-coordinate functions compose, identically on the same
exterior, to the actual spatial change of coordinates. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (z:SpaceTimeModel)
    (hz:restActualGraphProjection z∈e.target) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let s:=fun w:SpaceTimeModel=>(restMassActualProductChartRead D.product e D.a⁻¹ w).val
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (mfderiv NativeSpaceTimeModel STModel s z:SpaceTimeModel→L[ℝ]TVec (s z)) (eAxis 0)=D.a⁻¹ • H.T (s z) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro s ec
  let t:=D.a⁻¹*z 0
  let q:=e.symm (restActualGraphProjection z)
  let x:=s z
  let V:=D.a • eAxis 0
  let l:=fun h:ℝ=>z+h • V
  have curve:s ∘ l=(fun h=>H.flow.eval h x):=by
    funext h
    have space:restActualGraphProjection (l h)=restActualGraphProjection z:=by
      change restActualGraphProjection (z+h • (D.a • eAxis 0))=_
      rw [map_add,map_smul,map_smul]
      simp only [rest_actual_graph_projection_axis0,smul_zero,add_zero]
    have clk:D.a⁻¹*(l h) 0=h+t:=by
      change D.a⁻¹*(z 0+(h*(D.a*(eAxis 0) 0)))=h+D.a⁻¹*z 0
      rw [show (eAxis 0) 0=(1:ℝ) by simp [eAxis],mul_one]
      field_simp [D.a0.ne'];ring
    change (D.product (D.a⁻¹*(l h) 0,e.symm (restActualGraphProjection (l h)))).val=_
    rw [space,clk]
    change (D.product (h+t,q)).val=H.flow.eval h (D.product (t,q)).val
    rw [D.flow,D.flow t q,H.flow.add]
  have sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s z:=by
    have b:=rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth ec
    exact (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp z
      ((b z hz).contMDiffAt ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds hz))
  have l':HasDerivAt l V 0:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add z
  have l0:l 0=z:=by simp [l]
  let L:SpaceTimeModel→L[ℝ]TVec x:=mfderiv NativeSpaceTimeModel STModel s z
  have der:L V=H.T x:=by
    have h:=mfderiv_comp_apply (I:=RModel) (I':=NativeSpaceTimeModel) (I'':=STModel) 0
      (show MDifferentiableAt NativeSpaceTimeModel STModel s (l 0) from l0.symm ▸ sc.mdifferentiableAt (by simp))
      l'.differentiableAt.mdifferentiableAt (1:ℝ)
    rw [curve,mfderiv_eq_fderiv,l'.hasFDerivAt.fderiv,l0] at h
    have val:= (H.complete_generator x).2 0
    rw [H.flow.zero] at val
    change velocity (fun r=>H.flow.eval r x) 0=L ((1:ℝ) • V) at h
    rw [val,one_smul] at h;exact h.symm
  change L (eAxis 0)=D.a⁻¹ • H.T x
  rw [←der,show V=D.a • eAxis 0 from rfl,map_smul,smul_smul,inv_mul_cancel₀ D.a0.ne',one_smul]

theorem actual_recovery_every_native_orbit_read_on_original_product_is_the_actual_spatial_rechart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (o q:OrbitSpace H.flow H.outside) :
    let s:=fun w:SpaceTimeModel=>(restMassActualProductChartRead D.product (A.chart o) D.a⁻¹ w).val
    actualRecoveryOriginalNativeOrbitRead H A q ∘ s=(A.transition o q) ∘ restActualGraphProjection := by
  intro s
  funext w
  let p:=restMassActualProductChartRead D.product (A.chart o) D.a⁻¹ w
  change actualRecoveryExtendDOC H (0:SpaceModel) (fun v=>A.chart q (H.actualOrbitProjection v)) p.val=_
  rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ p]
  change A.chart q (H.actualOrbitProjection (D.product (D.a⁻¹*w 0,(A.chart o).symm (restActualGraphProjection w))))=_
  rw [D.orbit];rfl

#print axioms actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector
#print axioms actual_recovery_every_native_orbit_read_on_original_product_is_the_actual_spatial_rechart
end
end EMClassification.Tod3.Recovery