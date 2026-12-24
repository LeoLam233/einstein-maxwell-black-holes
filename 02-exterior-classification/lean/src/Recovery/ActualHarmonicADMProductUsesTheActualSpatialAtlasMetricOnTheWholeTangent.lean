import integration_tod3.RecoveryActualOriginalHarmonicProductChartReadsItsTrueStationaryAndSpaceJets
import integration_tod3.RecoveryActualNativeOuterStaticInverseIsTheCoordinatePullOfTheOriginalHorizontalPhysics

namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_native_metric_jet_in_the_true_harmonic_product_is_the_original_orbit_metric
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (o:OrbitSpace H.flow H.outside) (z:SpaceTimeModel)
    (hz:restActualGraphProjection z∈(A.chart o).target) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let e:=A.chart o
    let p:=restMassActualProductChartRead D.product e D.a⁻¹ z
    let q:=H.actualOrbitProjection p
    let X:=actualRecoveryOriginalNativeOrbitRead H A q
    let s:=fun w:SpaceTimeModel=>(restMassActualProductChartRead D.product e D.a⁻¹ w).val
    let L:SpaceTimeModel→L[ℝ]TVec p.val:=mfderiv NativeSpaceTimeModel STModel s z
    let dX:TVec p.val→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel X p.val
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target → ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q →
    ∀v w:SpaceTimeModel,endMatrixPair (A.metric q (A.chart q q)) (dX (L v)) (dX (L w))=
      endMatrixPair (A.metric o (restActualGraphProjection z)) (restActualGraphProjection v) (restActualGraphProjection w) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro e p q X s L dX ec qc v w
  let π:=restActualGraphProjection
  let F:=A.transition o q
  have qp:q=e.symm (π z):=D.orbit _ _
  have oq:q∈e.source:=qp.symm ▸ e.map_target hz
  have yz:e q=π z:=by rw [qp,e.right_inv hz]
  have qr (a:H.actualOutsideOpen) : H.actualOrbitProjection a=(D.product.symm a).2:=by
    have h:=D.orbit (D.product.symm a).1 (D.product.symm a).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at h;exact h
  have xc:ContMDiffAt STModel NativeSpaceModel ∞ X p.val:=by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=NativeSpaceModel) (U:=H.actualOutsideOpen) (f:=X) (x:=p)).mp
    have fn:(fun a:H.actualOutsideOpen=>X a.val)=fun a=>A.chart q (D.product.symm a).2 := by
      funext a
      change actualRecoveryExtendDOC H (0:SpaceModel) (fun r=>A.chart q (H.actualOrbitProjection r)) a.val=_
      rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ a,qr]
    rw [fn]
    have zq:ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) (D.product.symm p).2:=qr p ▸ qc
    exact zq.comp p (contMDiff_snd.comp D.productInverseSmooth).contMDiffAt
  have sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s z:=by
    have b:=rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth ec
    exact (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp z
      ((b z hz).contMDiffAt ((e.open_target.preimage π.continuous).mem_nhds hz))
  have Fd:DifferentiableAt ℝ F (π z):=yz ▸ A.transitionDiff o q q ⟨oq,A.memSource q⟩
  have jets (v:SpaceTimeModel) : dX (L v)=fderiv ℝ F (π z) (π v):=by
    have a:=mfderiv_comp_apply z (show MDifferentiableAt STModel NativeSpaceModel X (s z) from xc.mdifferentiableAt (by simp))
      (sc.mdifferentiableAt (by simp)) v
    change mfderiv NativeSpaceTimeModel NativeSpaceModel (X ∘ s) z v=dX (L v) at a
    rw [show X ∘ s=F ∘ π from actual_recovery_every_native_orbit_read_on_original_product_is_the_actual_spatial_rechart H D A o q,
      mfderiv_eq_fderiv,fderiv_comp z Fd π.differentiableAt,π.fderiv] at a
    exact a.symm
  have g:=A.metricTransition o q q ⟨oq,A.memSource q⟩
  change A.metric o (e q)=actualNativeSpatialMetricPull (A.metric q) F (e q) at g
  rw [yz] at g
  have fz:F (π z)=A.chart q q:=by change A.chart q (e.symm (π z))=_;rw [←qp]
  rw [jets,jets,g,actual_recovery_arbitrary_vectors_in_a_native_spatial_metric_pull,fz]

#print axioms actual_recovery_native_metric_jet_in_the_true_harmonic_product_is_the_original_orbit_metric
end
end EMClassification.Tod3.Recovery
