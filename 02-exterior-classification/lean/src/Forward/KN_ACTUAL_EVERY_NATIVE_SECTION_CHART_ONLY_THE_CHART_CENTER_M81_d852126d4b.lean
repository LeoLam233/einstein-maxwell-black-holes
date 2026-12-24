import integration_tod3.RecoveryActualOriginalTimeNormalizationBeforeAnyStaticDevelopment
import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ → ∀z:H.actualOutsideOpen,ContMDiffAt STModel RModel ∞ (actualRecoveryOriginalSectionClock H D σ) z.val:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro ss z
  let cl:=actualRecoveryOriginalSectionClock H D σ
  let clk:=fun w:H.actualOutsideOpen=>(D.product.symm w).1
  let qs:=fun w:H.actualOutsideOpen=>(D.product.symm w).2
  have timeC:ContMDiff STModel RModel ∞ clk:=contMDiff_fst.comp D.productInverseSmooth
  have orbC:ContMDiff STModel CutModel ∞ qs:=contMDiff_snd.comp D.productInverseSmooth
  have rd(v:H.actualOutsideOpen):H.actualOrbitProjection v=qs v:=by
    have b:=D.orbit (D.product.symm v).1 (D.product.symm v).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at b;exact b
  have write:(fun v:H.actualOutsideOpen=>cl v.val)=(fun v=>D.a*(clk v-clk (σ (qs v)))):=by
    funext v
    change actualRecoveryExtendDOC H 0 _ v.val=_
    rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ v]
    change D.a*(clk v-clk (σ (H.actualOrbitProjection v)))=_
    rw [rd]
  apply (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel) (U:=H.actualOutsideOpen) (f:=cl) (x:=z)).mp
  rw [write]
  exact (contMDiff_const.mul (timeC.sub ((timeC.comp ss).comp orbC))).contMDiffAt

theorem kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (y:E):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e D.a⁻¹ z).val
    let cl:=actualRecoveryOriginalSectionClock H D σ
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    restActualGraphProjection y∈e.target →
    ContMDiffAt NativeSpaceTimeModel STModel ∞ s y ∧ cl (s y)=y 0 ∧
      ∀v:E,(mfderiv STModel RModel cl (s y)) (mfderiv NativeSpaceTimeModel STModel s y v)=v 0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro W s cl ss ei target
  let h:=fun a:OrbitSpace H.flow H.outside=>(D.product.symm (σ a)).1
  have hs:ContMDiff CutModel RModel ∞ h:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  obtain ⟨ws,_⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product h hs D.productSmooth D.productInverseSmooth
  have sc:ContMDiffAt NativeSpaceTimeModel STModel ∞ s y:=by
    apply (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp y
    exact ((rest_mass_actual_product_chart_read_smooth W e D.a⁻¹ ws ei) y target).contMDiffAt
      ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds target)
  have read:cl ∘ s=axisRead 0:=by
    funext v
    let p:=e.symm (restActualGraphProjection v)
    let z:=restMassActualProductChartRead W e D.a⁻¹ v
    have qz:H.actualOrbitProjection z=p:=D.orbit (D.a⁻¹*v 0+h p) p
    have org:D.product.symm z=(D.a⁻¹*v 0+h p,p):=D.product.symm_apply_apply _
    have t:cl z.val=D.a*((D.product.symm z).1-(D.product.symm (σ (H.actualOrbitProjection z))).1):=
      actual_recovery_extended_DOC_read_on_its_physical_source H _ _ _
    change cl z.val=v 0
    rw [t,qz,org]
    change D.a*(D.a⁻¹*v 0+h p-h p)=v 0
    rw [add_sub_cancel_right,←mul_assoc,mul_inv_cancel₀ D.a0.ne',one_mul]
  refine ⟨sc,congrFun read y,?_⟩
  intro v
  have dcl:=kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss (restMassActualProductChartRead W e D.a⁻¹ y)
  have der:=mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=RModel) y (show MDifferentiableAt STModel RModel cl (s y) from dcl.mdifferentiableAt (by simp)) (sc.mdifferentiableAt (by simp)) v
  rw [read,mfderiv_eq_fderiv,(axisRead 0).fderiv] at der
  exact der.symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label
