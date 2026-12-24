import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic SpinClifford StationaryRotation ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (z:SpaceTimeModel)
    :
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun w:SpaceTimeModel=>(restMassActualProductChartRead W e D.a⁻¹ w).val
    MDifferentiableAt NativeSpaceTimeModel STModel s z →
    (mfderiv NativeSpaceTimeModel STModel s z:SpaceTimeModel→L[ℝ]TVec (s z)) (eAxis 0)=D.a⁻¹ • H.T (s z) := by
  intro W s sc
  have wf(t:ℝ) (q:OrbitSpace H.flow H.outside):(W (t,q)).val=H.flow.eval t (W (0,q)).val:=
    rest_mass_actual_graph_global_product_has_same_flow D.product (fun q=>(D.product.symm (σ q)).1) D.flow t q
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
    change (W (D.a⁻¹*(l h) 0,e.symm (restActualGraphProjection (l h)))).val=_
    rw [space,clk]
    change (W (h+t,q)).val=H.flow.eval h (W (t,q)).val
    rw [wf,wf t q,H.flow.add]
  have l':HasDerivAt l V 0:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add z
  have l0:l 0=z:=by simp [l]
  let L:SpaceTimeModel→L[ℝ]TVec x:=mfderiv NativeSpaceTimeModel STModel s z
  have der:L V=H.T x:=by
    have h:=mfderiv_comp_apply (I:=RModel) (I':=NativeSpaceTimeModel) (I'':=STModel) 0
      (show MDifferentiableAt NativeSpaceTimeModel STModel s (l 0) from l0.symm ▸ sc)
      l'.differentiableAt.mdifferentiableAt (1:ℝ)
    rw [curve,mfderiv_eq_fderiv,l'.hasFDerivAt.fderiv,l0] at h
    have val:= (H.complete_generator x).2 0
    rw [H.flow.zero] at val
    change velocity (fun r=>H.flow.eval r x) 0=L ((1:ℝ) • V) at h
    rw [val,one_smul] at h;exact h.symm
  change L (eAxis 0)=D.a⁻¹ • H.T x
  rw [←der,show V=D.a • eAxis 0 from rfl,map_smul,smul_smul,inv_mul_cancel₀ D.a0.ne',one_smul]

theorem kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (a:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (x:SpaceModel):
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun w:SpaceTimeModel=>(restMassActualProductChartRead W a D.a⁻¹ w).val
    let z:=restTimeWrittenSlice 0 x
    let P:=fun y:SpaceModel=>(σ (a.symm y)).val
    MDifferentiableAt NativeSpaceTimeModel STModel s z →
    s z=P x ∧ ∀i:Ix3,mfderiv NativeSpaceTimeModel STModel s z (eAxis i.succ)=
      mfderiv NativeSpaceModel STModel P x (endUnitAxis i):=by
  intro W s z P sd
  have proj(q:OrbitSpace H.flow H.outside):(D.product.symm (σ q)).2=q:=by
    have rep:=D.orbit (D.product.symm (σ q)).1 (D.product.symm (σ q)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sec] at rep
    exact rep.symm
  have eq:s ∘ restTimeWrittenSlice 0=P:=by
    funext y
    let q:=a.symm y
    have back:D.product ((D.product.symm (σ q)).1,q)=σ q:=by
      calc
        _=D.product ((D.product.symm (σ q)).1,(D.product.symm (σ q)).2):=congrArg (fun u=>D.product ((D.product.symm (σ q)).1,u)) (proj q).symm
        _=σ q:=by rw [Prod.mk.eta,D.product.apply_symm_apply]
    have link:=rest_mass_actual_graph_global_product_true_thin_section D.product (fun q=>(D.product.symm (σ q)).1) a D.a⁻¹ y
    exact congrArg Subtype.val (link.trans back)
  refine ⟨congrFun eq x,?_⟩
  intro i
  have h:=mfderiv_comp_apply (I:=NativeSpaceModel) (I':=NativeSpaceTimeModel) (I'':=STModel) x sd (rest_time_written_slice_hasFDerivAt 0 x).differentiableAt.mdifferentiableAt (endUnitAxis i)
  rw [eq,mfderiv_eq_fderiv,(rest_time_written_slice_hasFDerivAt 0 x).fderiv] at h
  let J:SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv NativeSpaceTimeModel STModel s z
  have hJ:J (restSpatialToSpaceTime (endUnitAxis i))=J (eAxis i.succ):=congrArg J (rest_spatial_to_true_axes i)
  exact hJ.symm.trans h.symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_adapted_section_chart_has_the_normalized_original_Killing_field_as_its_own_clock_column_even_away_from_its_zero_section
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself
