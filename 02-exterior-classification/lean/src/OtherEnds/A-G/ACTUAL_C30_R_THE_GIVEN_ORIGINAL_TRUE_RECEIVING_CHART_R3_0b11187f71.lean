import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_PRODUCT_INDUCES_ITS_TRUE_QUOTIENT_ORIENTATION_IN_EVERY_ACTUAL_FROM_AND_TO_CHART_WITHOUT_ASSUMING_ANY_SPATIAL_METRIC_OR_FINAL_MAXIMAL_SECTION_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_PHYSICALLY_ORIENTED_QUOTIENT_ADMITS_GENUINE_POSITIVE_RECEIVING_WINDOWS_INSIDE_EVERY_NATIVE_CHART_WITHOUT_CHOOSING_AN_AUXILIARY_VOLUME_R4

namespace EMClassification
open Set Filter Function Tod4 Tod3.RestHarmonic Tod3.SpinClifford Matrix
open scoped Topology ContDiff Manifold
noncomputable section
set_option maxHeartbeats 2000000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Translate the true stationary product by the *actual* time of the
given event.  The new zero-time chart and its original spacetime orientation
therefore calibrate at exactly the same spacetime point as the section;
nothing about the maximal section, a global quotient metric, or the location
of the event on the old zero slice is assumed. -/
theorem ClassificationInput.any_given_original_DOC_point_is_the_actual_zero_of_one_global_stationary_product_with_the_true_future_translation_and_positive_oriented_receiving_chart_cover
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(D:RestActualOriginalPhysicalEndReceipt H τ)
    (v₀:H.actualOutsideOpen):
    let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∃s:(ℝ×Q)≃H.actualOutsideOpen,
      ContMDiff (RModel.prod CutModel) STModel ∞ s∧ContMDiff STModel (RModel.prod CutModel) ∞ s.symm∧
      (∀t q,H.actualOrbitProjection (s (t,q))=q)∧
      (∀t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)∧s (0,H.actualOrbitProjection v₀)=v₀∧
      let j:=fun q:Q=>(s (0,q)).val
      let σ:=fun c:OpenPartialHomeomorph Q SpaceModel=>restMassActualNativeSectionPointSign H D.orientation (j∘c.symm)
      let good:=fun (c:OpenPartialHomeomorph Q SpaceModel)=>ContMDiffOn CutModel NativeSpaceModel ∞ c c.source∧
        ContMDiffOn NativeSpaceModel CutModel ∞ c.symm c.target
      ∃E:Set (OpenPartialHomeomorph Q SpaceModel),
        (∀c,c∈E↔good c∧∀y∈c.target,σ c y=1)∧
        (∀c,good c→∀q∈c.source,∃e∈E,q∈e.source∧e.source⊆c.source∧(∀x,e x=σ c (c q) • c x)∧
          ∀y,e.symm y=c.symm (σ c (c q) • y))∧
        (∀q:Q,∃e∈E,q∈e.source)∧
        ∀e∈E,∀d∈E,let F:=e.symm.trans d
          ContDiffOn ℝ ∞ F F.source∧∀x∈F.source,0<(actualSpatialJacobian F x).det:=by
  intro Q
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  let t₀:=(D.product.symm v₀).1
  let K:(ℝ×Q)≃(ℝ×Q):={
    toFun:=fun z=>(z.1+t₀,z.2),invFun:=fun z=>(z.1-t₀,z.2),
    left_inv:=fun z=>Prod.ext (add_sub_cancel_right z.1 t₀) rfl,
    right_inv:=fun z=>Prod.ext (sub_add_cancel z.1 t₀) rfl }
  let s:=K.trans D.product
  have kc:ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ K:=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have ki:ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ K.symm:=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  have sC:ContMDiff (RModel.prod CutModel) STModel ∞ s:=D.productSmooth.comp kc
  have sI:ContMDiff STModel (RModel.prod CutModel) ∞ s.symm:=ki.comp D.productInverseSmooth
  have sπ(t:ℝ)(q:Q):H.actualOrbitProjection (s (t,q))=q:=D.orbit (t+t₀) q
  have sflow(t:ℝ)(q:Q):(s (t,q)).val=H.flow.eval t (s (0,q)).val:=by
    change (D.product (t+t₀,q)).val=H.flow.eval t (D.product (0+t₀,q)).val
    rw [zero_add,D.flow t₀ q,D.flow (t+t₀) q,H.flow.add]
  have same:s (0,H.actualOrbitProjection v₀)=v₀:=by
    have read:H.actualOrbitProjection v₀=(D.product.symm v₀).2:=by
      have b:=D.orbit (D.product.symm v₀).1 (D.product.symm v₀).2
      change H.actualOrbitProjection (D.product (D.product.symm v₀))=_ at b
      rwa [D.product.apply_symm_apply] at b
    change D.product (0+t₀,H.actualOrbitProjection v₀)=v₀
    rw [zero_add,read]
    exact D.product.apply_symm_apply v₀
  refine ⟨s,sC,sI,sπ,sflow,same,?_⟩
  intro j σ good
  apply trueReceivingCharts_every_physically_signed_chart_has_a_positive_open_subchart_with_the_actual_jacobian_and_all_its_true_transition_laws σ
  intro c cg
  obtain ⟨cs,ci⟩:=cg
  have jc:ContMDiff CutModel STModel ∞ j:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (sC.comp (contMDiff_const.prodMk contMDiff_id))
  let w:=j∘c.symm
  have ws:ContMDiffOn NativeSpaceModel STModel ∞ w c.target:=jc.comp_contMDiffOn ci
  have rank(y:SpaceModel)(hy:y∈c.target):(restMassActualNativeSectionAmbientFrame H w (w y) y).det≠0:=
    actualMaterialOrbit_every_genuine_receiving_chart_on_the_original_quotient_has_its_true_full_stationary_frame
      s sC sI sflow c cs ci y hy
  have outs(v:OrbitSpace H.flow H.outside):j v∈H.outside:=(s (0,v)).property
  constructor
  · intro y hy
    refine ⟨?_,rest_mass_actual_native_section_point_sign_local H D.orientation w c.target c.open_target ws (fun z _=>outs _) y hy (rank y hy)⟩
    let a:=w y
    let e:=extChartAt STModel a
    let b:=D.orientation.sign a (e a)
    let d:=restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H w a y).det
    have ea:a∈e.source:=mem_extChartAt_source _
    have ed:e.symm (e a)∈H.outside:=by rw [e.left_inv ea];exact outs _
    have b1:b*b=1:=by
      rcases D.orientation.sign_unit a (e a) (e.map_source ea) ed with h|h <;>
        change D.orientation.sign a (e a)*D.orientation.sign a (e a)=1 <;> rw [h] <;> norm_num
    have d1:d*d=1:=rest_mass_actual_det_orientation_squared (rank y hy)
    change (b*d)*(b*d)=1
    calc
      _=(b*b)*(d*d):=by ring
      _=1:=by rw [b1,d1,mul_one]
  · intro d dg x hx
    exact actualMaterialOrbit_the_given_four_dimensional_orientation_in_two_genuine_receiving_charts_has_the_exact_spatial_jacobian_sign H D.orientation j outs c d (jc.comp_contMDiffOn dg.2) x hx
      ((rest_mass_actual_native_chart_transition_cinfty c d x hx ci dg.1).differentiableAt (by simp)) (rank _ (c.map_source hx.1))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.any_given_original_DOC_point_is_the_actual_zero_of_one_global_stationary_product_with_the_true_future_translation_and_positive_oriented_receiving_chart_cover
