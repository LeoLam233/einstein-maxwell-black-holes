import integration_tod3.RecoveryActualOriginalHarmonicProductChartReadsItsTrueStationaryAndSpaceJets
import integration_tod3.RestActualNativeGraphProductShear
import integration_tod3.RestActualNativeProductAmbientWindow

/-! Fit the chart to the chosen real section, not to a conjectural
model: the zero of the original product is shifted by the actual
time of sigma. The normalized clock and measured orbit coordinates
are its genuine inverse; the same native spacetime pull is therefore
available on every old tangent, including off that section. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualRecoveryNativeSectionAdaptedProduct (H:ClassificationInput (M:=M) (S:=S))
    {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) :
    (ℝ×OrbitSpace H.flow H.outside)≃H.actualOutsideOpen:=
  restMassActualOriginalGraphGlobalProduct D.product (fun q=>(D.product.symm (σ q)).1)

theorem actual_recovery_the_original_normalized_clock_and_native_orbit_are_the_exact_section_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (q:OrbitSpace H.flow H.outside) (z:H.actualOutsideOpen) :
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    (W.symm z).2=H.actualOrbitProjection z ∧
    restMassActualProductChartWrite W (A.chart q) D.a⁻¹ z=
      restTimeWrittenSlice (actualRecoveryOriginalSectionClock H D σ z.val) (actualRecoveryOriginalNativeOrbitRead H A q z.val) := by
  intro W
  have o:(D.product.symm z).2=H.actualOrbitProjection z:=by
    have w:=D.orbit (D.product.symm z).1 (D.product.symm z).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at w;exact w.symm
  refine ⟨o,?_⟩
  have clock:actualRecoveryOriginalSectionClock H D σ z.val=D.a*((D.product.symm z).1-(D.product.symm (σ (H.actualOrbitProjection z))).1):=
    actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  have sp:actualRecoveryOriginalNativeOrbitRead H A q z.val=A.chart q (H.actualOrbitProjection z):=
    actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z
  change restTimeWrittenSlice ((D.a⁻¹)⁻¹*((D.product.symm z).1-(D.product.symm (σ (D.product.symm z).2)).1)) (A.chart q (D.product.symm z).2)=_
  rw [o,inv_inv,clock,sp]

theorem actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (z:H.actualOutsideOpen) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun y:SpaceTimeModel=>(restMassActualProductChartRead W e D.a⁻¹ y).val
    let f:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W e D.a⁻¹)
    let y:=f z.val
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    s y=z.val ∧ y=restTimeWrittenSlice (actualRecoveryOriginalSectionClock H D σ z.val) (e q) ∧
      restActualGraphProjection y∈e.target ∧
      ContMDiffAt STModel NativeSpaceTimeModel ∞ f z.val ∧ ContMDiffAt NativeSpaceTimeModel STModel ∞ s y ∧
      Surjective (mfderiv NativeSpaceTimeModel STModel s y) ∧ (s ∘ f)=ᶠ[𝓝 z.val] id ∧ (f ∘ s)=ᶠ[𝓝 y] id := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro q e W s f y σs ec ei
  let h:=fun p:OrbitSpace H.flow H.outside=>(D.product.symm (σ p)).1
  have hs:ContMDiff CutModel RModel ∞ h:=contMDiff_fst.comp (D.productInverseSmooth.comp σs)
  obtain ⟨ws,wi⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product h hs D.productSmooth D.productInverseSmooth
  let V: Set H.actualOutsideOpen := (fun p:H.actualOutsideOpen=>(W.symm p).2) ⁻¹' e.source
  have vo:IsOpen V:=e.open_source.preimage (contMDiff_snd.comp wi).continuous
  have src:z∈V:=by
    change (W.symm z).2∈e.source
    rw [(actual_recovery_the_original_normalized_clock_and_native_orbit_are_the_exact_section_chart H D σ A q z).1]
    exact A.memSource q
  have fw (x:H.actualOutsideOpen):f x.val=restMassActualProductChartWrite W e D.a⁻¹ x:=actual_recovery_extended_DOC_read_on_its_physical_source H _ _ x
  have orig (x:H.actualOutsideOpen) (hx:x∈V) : s (f x.val)=x.val:=by
    rw [fw]
    exact congrArg Subtype.val (rest_mass_actual_product_chart_write_read_exact W e D.a⁻¹ (inv_ne_zero D.a0.ne') x hx)
  have atz:y=restTimeWrittenSlice (actualRecoveryOriginalSectionClock H D σ z.val) (e q):=by
    rw [show y=f z.val from rfl,fw,(actual_recovery_the_original_normalized_clock_and_native_orbit_are_the_exact_section_chart H D σ A q z).2]
    exact congrArg (restTimeWrittenSlice _) (actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z)
  have sp:restActualGraphProjection y∈e.target:=by rw [atz,rest_actual_graph_projection_slice];exact e.map_source (A.memSource q)
  have fc:ContMDiffAt STModel NativeSpaceTimeModel ∞ f z.val:=by
    apply (contMDiffAt_subtype_iff (I:=STModel) (I':=NativeSpaceTimeModel) (U:=H.actualOutsideOpen) (f:=f) (x:=z)).mp
    rw [show (fun v:H.actualOutsideOpen=>f v.val)=restMassActualProductChartWrite W e D.a⁻¹ from funext fw]
    exact ((rest_mass_actual_product_chart_write_smooth W e D.a⁻¹ wi ec) z src).contMDiffAt (vo.mem_nhds src)
  have sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s y:=by
    apply (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp y
    exact ((rest_mass_actual_product_chart_read_smooth W e D.a⁻¹ ws ei) y sp).contMDiffAt
      ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds sp)
  have germ:(s ∘ f)=ᶠ[𝓝 z.val] id:=by
    have op:IsOpen (Subtype.val '' V:Set M):=H.actualOutside_isOpen.isOpenMap_subtype_val _ vo
    exact (op.eventually_mem ⟨z,src,rfl⟩).mono fun x ⟨a,ha,eq⟩=>eq ▸ orig a ha
  have diff:mfderiv STModel STModel (s ∘ f) z.val=(mfderiv NativeSpaceTimeModel STModel s y).comp (mfderiv STModel NativeSpaceTimeModel f z.val):=
    mfderiv_comp _ (sc.mdifferentiableAt (by simp)) (fc.mdifferentiableAt (by simp))
  have ider:=germ.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [diff,mfderiv_id] at ider
  have other:(f ∘ s)=ᶠ[𝓝 y] id:=((e.open_target.preimage restActualGraphProjection.continuous).eventually_mem sp).mono fun d hd=>
    (fw (restMassActualProductChartRead W e D.a⁻¹ d)).trans (rest_mass_actual_product_chart_read_write_exact W e D.a⁻¹ (inv_ne_zero D.a0.ne') d hd)
  refine ⟨orig z src,atz,sp,fc,sc,?_,germ,other⟩
  intro v
  exact ⟨(mfderiv STModel NativeSpaceTimeModel f z.val) v,congrArg (fun L:TVec z.val→L[ℝ]TVec z.val=>L v) ider⟩

#print axioms actual_recovery_the_original_normalized_clock_and_native_orbit_are_the_exact_section_chart
#print axioms actual_recovery_a_genuine_smooth_section_produces_all_four_real_coordinate_directions_at_every_original_point
end
end EMClassification.Tod3.Recovery