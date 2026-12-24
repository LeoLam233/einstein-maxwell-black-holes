import TOD2_FORWARD_KN_ACTUAL_POSITIVE_RESCALE_OF_THE_ORIGINAL_KILLING_CLOCK_PRESERVES_THE_ENTIRE_CLASSIFICATION_INPUT_ITS_EXACT_DOMAIN_AND_EVERY_ORIGINAL_END_WITHOUT_CHANGING_THE_METRIC_OR_FIELD_M84
import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel
import integration_tod3.StationaryActualAffinePhysicalReceipts
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_an_arbitrary_smooth_orbit_chart_of_the_given_section_is_itself_a_genuine_Maxwell_source_box_in_the_positive_ADM_clock_at_its_own_physical_center
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (q:OrbitSpace H.flow H.outside) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (qe:q∈e.source):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let equiv:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let p:H'.outside:=⟨(σ q).val,equiv.symm ▸ (σ q).property⟩
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=restMassActualProductChartRead W e α
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∃P:ActualAffinePhysicalBox H' p,P.q=e q ∧ P.dom⊆restActualGraphProjection ⁻¹' e.target ∧
      (∀z,(P.read z).val=(s z).val) ∧
      (∀z∈P.dom,∀B:MetricField M,P.pullOriginal B z=restMassActualNativeSpacetimeTensorPull (fun y=>(s y).val) B z):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro α H' equiv p W s ss ec ei
  let inc:H.actualOutsideOpen→H'.actualOutsideOpen:=fun x=>⟨x.val,by change x.val∈H'.outside;rw [equiv];exact x.property⟩
  let t:=fun q=>(D.product.symm (σ q)).1
  have ts:ContMDiff CutModel RModel ∞ t:=contMDiff_fst.comp (D.productInverseSmooth.comp ss)
  obtain ⟨wf,wi⟩:=rest_mass_actual_original_graph_global_product_smooth_both_ways D.product t ts D.productSmooth D.productInverseSmooth
  have rs:=rest_mass_actual_product_chart_read_smooth W e α wf ei
  have isc:ContMDiff STModel STModel ∞ inc:=(ContMDiff.subtypeVal_comp_iff H'.actualOutsideOpen inc).mp (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen))
  let z₀:=actualAxisRepack.symm (0,e q)
  have tz:z₀ 0=0:=congrArg Prod.fst (actualAxisRepack.apply_symm_apply (0,e q))
  have sz:restActualGraphProjection z₀=e q:=congrArg Prod.snd (actualAxisRepack.apply_symm_apply (0,e q))
  have szm:restActualGraphProjection z₀∈e.target:=sz.symm ▸ e.map_source qe
  have yq:(D.product.symm (σ q)).2=q:=by
    have h:=D.orbit (D.product.symm (σ q)).1 (D.product.symm (σ q)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sect] at h
    exact h.symm
  have cz:s z₀=σ q:=by
    change W (α*(z₀ 0),e.symm (restActualGraphProjection z₀))=σ q
    rw [tz,sz,mul_zero,e.left_inv qe]
    change D.product (0+t q,q)=σ q
    rw [zero_add]
    calc
      _=D.product ((D.product.symm (σ q)).1,(D.product.symm (σ q)).2):=congrArg (fun y=>D.product (t q,y)) yq.symm
      _=σ q:=by rw [Prod.mk.eta,D.product.apply_symm_apply]
  let a:=extChartAt STModel p.val
  have ay:(s z₀).val∈a.source:=by rw [cz];exact mem_extChartAt_source p.val
  obtain ⟨U,uo,zu,us,_,_,unit,read⟩:=rest_mass_actual_product_native_true_ambient_window W e α (inv_ne_zero D.a0.ne') wf wi ec ei z₀ szm p.val ay
  let s₁:=fun y=>(s y).val
  let V:=U ∩ s₁ ⁻¹' a.source
  have sc:ContMDiffOn STModel STModel ∞ s₁ U:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn (rs.mono us)
  have vo:IsOpen V:=sc.continuousOn.isOpen_inter_preimage uo (isOpen_extChartAt_source p.val)
  obtain ⟨r,rp,cell⟩:=actual_affineProduct_small_cell (e q) V vo ⟨zu,ay⟩
  have inner (z:E) (hz:z∈actualAffineTimeCell (e q) r):z∈U:=(cell hz).1
  have normal(t:ℝ) (b:OrbitSpace H.flow H.outside):(W (t,b)).val=H.flow.eval t (W (0,b)).val:=
    rest_mass_actual_graph_global_product_has_same_flow D.product _ D.flow t b
  let P:ActualAffinePhysicalBox H' p:={
    q:=e q,radius:=r,radius_pos:=rp,read:=inc ∘ s
    center:=by
      apply Subtype.ext
      change (s z₀).val=(σ q).val
      exact congrArg (fun u:H.actualOutsideOpen=>u.val) cz
    smooth:=(isc.comp_contMDiffOn rs).mono (fun z hz=>us (inner z hz))
    physical:=fun _ hz=>(cell hz).2
    shift:=by
      intro z t
      have sp:restActualGraphProjection (z+t • eAxis 0)=restActualGraphProjection z:=by rw [map_add,map_smul,rest_actual_graph_projection_axis0,smul_zero,add_zero]
      have tm:(z+t • eAxis 0) 0=z 0+t:=congrArg Prod.fst (actual_axisRepack_translate z t)
      change (W (α*((z+t • eAxis 0) 0),e.symm (restActualGraphProjection (z+t • eAxis 0)))).val=H.flow.eval (α*t) (W (α*z 0,e.symm (restActualGraphProjection z))).val
      rw [sp,tm,show α*(z 0+t)=α*t+α*z 0 by ring,normal,normal (α*z 0),H.flow.add]
    unit:=fun z hz=>unit z (inner z hz)}
  exact ⟨P,rfl,fun z hz=>us (inner z hz),fun _=>rfl,fun z hz B=>(read B (inner z hz)).symm⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_an_arbitrary_smooth_orbit_chart_of_the_given_section_is_itself_a_genuine_Maxwell_source_box_in_the_positive_ADM_clock_at_its_own_physical_center
