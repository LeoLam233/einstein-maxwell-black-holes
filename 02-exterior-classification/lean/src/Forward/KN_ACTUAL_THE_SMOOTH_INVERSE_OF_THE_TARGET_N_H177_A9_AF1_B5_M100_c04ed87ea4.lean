import TOD2_FORWARD_KN_ACTUAL_THE_PREFERRED_TRUE_SPATIAL_NORMAL_CHART_OWNS_ONE_OPEN_GERM_OF_ORIENTATION_PRESERVING_JACOBIANS_AND_ITS_REAL_INVERSE_DIFFERENTIAL_AT_EVERY_NEARBY_ORIGINAL_QUOTIENT_POINT_M100
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 PairedGeometry SpinClifford SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

theorem kn_actual_a_true_spatial_chart_inverse_is_smooth_at_every_positive_Jacobian_event_of_its_actual_target_when_the_forward_map_is_smooth
    (f:SpaceModel→SpaceModel) (F:OpenPartialHomeomorph SpaceModel SpaceModel)
    (ff:(F:SpaceModel→SpaceModel)=f) (sf:ContDiff ℝ ∞ f) (y:SpaceModel) (hy:y∈F.target)
    (pos:0<(actualSpatialJacobian f (F.symm y)).det):
    ContDiffAt ℝ ∞ F.symm y:=by
  let z:=F.symm y
  let B:=actualSpatialJacobian f z
  let L:=actualNativeCoframeVector B
  have df:fderiv ℝ f z=L:=by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    have a:=congrFun (actual_spatial_transfer_vector (fderiv ℝ f z) v) i
    have b:=congrFun (actual_spatial_transfer_vector L v) i
    rw [actual_native_coframe_vector_writes_matrix B] at b
    exact a.symm.trans b
  have jet:HasFDerivAt f L z:=df ▸ (sf.differentiable (by simp) z).hasFDerivAt
  obtain ⟨Q,qz,qf,eq,sm⟩:=actual_native_developing_local_inverse f z B jet sf.contDiffAt (isUnit_iff_ne_zero.mpr pos.ne')
  have value:f z=y:=(congrFun ff z).symm.trans (F.right_inv hy)
  rw [value] at qf sm
  have back:ContinuousAt F.symm y:=F.symm.continuousOn.continuousAt (F.open_target.mem_nhds hy)
  have take:∀ᶠ u in 𝓝 y,F.symm u∈Q.source:=back.eventually (Q.open_source.mem_nhds qz)
  have same:(F.symm:SpaceModel→SpaceModel)=ᶠ[𝓝 y]Q.symm:=by
    filter_upwards [take,F.open_target.mem_nhds hy] with u hu fh
    have v:Q (F.symm u)=u:=(congrFun eq _).trans ((congrFun ff _).symm.trans (F.right_inv fh))
    exact (Q.left_inv hu).symm.trans (congrArg Q.symm v)
  exact sm.congr_of_eventuallyEq same

theorem kn_actual_every_original_positive_physical_metric_has_one_full_smooth_normal_spatial_inverse_chart_with_the_prescribed_spin_frame_at_zero_flat_metric_first_jet_and_positive_jacobian_throughout_its_true_open_target
    (h:SpatialCov2) (x:SpaceModel) (sy:∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (hd:∀a b,DifferentiableAt ℝ (fun y=>h y a b) x):
    ∃(f:SpaceModel→SpaceModel) (F:OpenPartialHomeomorph SpaceModel SpaceModel) (V:Set SpaceModel),
      IsOpen V ∧ x∈V ∧ V⊆F.target ∧ 0∈F.source ∧ (F:SpaceModel→SpaceModel)=f ∧
      ContDiff ℝ ∞ f ∧ f 0=x ∧ F.symm x=0 ∧ actualSpatialJacobian f 0=actualSpinFrame (h x) ∧
      actualCoordinatePull f h 0=1 ∧ (∀d a b,normCutSpatialPartial (fun t=>actualCoordinatePull f h t a b) 0 d=0) ∧
      ContDiffOn ℝ ∞ F.symm V ∧ ∀y∈V,0<(actualSpatialJacobian f (F.symm y)).det:=by
  obtain ⟨f,sf,f0,j0,jp,⟨F,sz,tx,eq,_⟩,normal,flat⟩:=
    kn_actual_the_same_original_positive_spatial_metric_returns_a_true_quadratic_normal_coordinate_germ_whose_differential_is_exactly_the_preferred_positive_spin_frame_and_whose_inverse_is_smooth h x sy po hd
  have zval:F.symm x=0:=by
    have fx:F 0=x:=(congrFun eq 0).trans f0
    rw [←fx,F.left_inv sz]
  have mats(y:SpaceModel):actualSpatialJacobian f y=actualChartJacobian f y:=by
    ext a i
    exact (actual_spatial_transfer_axis (fderiv ℝ f y) a i).trans (actual_axis_jacobian f y (sf.differentiable (by simp) y) a i).symm
  have jc:Continuous (fun y=>actualSpatialJacobian f y):=by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro i
    exact (actual_spatial_jacobian_slot_jet f y (sf.contDiffAt.of_le (by simp)) a i).continuousAt
  let V:=F.target∩(fun y=>(actualSpatialJacobian f (F.symm y)).det) ⁻¹' Set.Ioi 0
  have op:IsOpen V:=(jc.matrix_det.continuousOn.comp F.symm.continuousOn (fun _ _=>mem_univ _)).isOpen_inter_preimage F.open_target isOpen_Ioi
  have q:x∈V:=⟨tx,by change 0<(actualSpatialJacobian f (F.symm x)).det;rw [zval,mats];exact jp⟩
  exact ⟨f,F,V,op,q,inter_subset_left,sz,eq,sf,f0,zval,(mats 0).trans j0,normal,flat,
    fun y hy=>(kn_actual_a_true_spatial_chart_inverse_is_smooth_at_every_positive_Jacobian_event_of_its_actual_target_when_the_forward_map_is_smooth f F eq sf y hy.1 hy.2).contDiffWithinAt,
    fun _ hy=>hy.2⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_original_positive_physical_metric_has_one_full_smooth_normal_spatial_inverse_chart_with_the_prescribed_spin_frame_at_zero_flat_metric_first_jet_and_positive_jacobian_throughout_its_true_open_target
