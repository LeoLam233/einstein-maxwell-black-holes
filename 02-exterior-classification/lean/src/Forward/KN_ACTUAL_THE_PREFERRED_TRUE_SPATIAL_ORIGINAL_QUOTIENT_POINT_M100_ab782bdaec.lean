import TOD2_FORWARD_KN_ACTUAL_EVERY_TRUE_POSITIVE_HORIZONTAL_METRIC_HAS_ITS_OWN_NONLINEAR_NORMAL_CHART_WITH_THE_PREFERRED_POSITIVE_SPIN_JACOBIAN_AND__H905D2CCC24_M96
import integration_tod3.SpinActualSpatialJacobianPiola
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 PairedGeometry SpinClifford SpatialChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem kn_actual_the_canonical_normal_chart_of_the_very_same_original_positive_spatial_metric_has_a_single_positive_orientation_window_with_its_true_two_sided_inverse_and_its_spatial_differential_at_every_neighboring_original_point
    (h:SpatialCov2) (x:SpaceModel) (sy:∀ᶠ y in 𝓝 x,(h y).transpose=h y)
    (po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (hd:∀a b,DifferentiableAt ℝ (fun y=>h y a b) x):
    ∃(f g:SpaceModel→SpaceModel),ContDiff ℝ ∞ f ∧ f 0=x ∧ g x=0 ∧
      actualSpatialJacobian f 0=actualSpinFrame (h x) ∧
      actualCoordinatePull f h 0=1 ∧
      (∀d a b,normCutSpatialPartial (fun t=>actualCoordinatePull f h t a b) 0 d=0) ∧
      (∀y,actualSpatialJacobian f y=actualChartJacobian f y) ∧
      (∀ᶠ y in 𝓝 x, f (g y)=y ∧ (g∘f)=ᶠ[𝓝 (g y)]id ∧
        DifferentiableAt ℝ g y ∧ 0<(actualSpatialJacobian f (g y)).det):=by
  obtain ⟨f,s,f0,j0,jp,⟨K,ks,kt,kf,kg⟩,normal,first⟩:=
    kn_actual_the_same_original_positive_spatial_metric_returns_a_true_quadratic_normal_coordinate_germ_whose_differential_is_exactly_the_preferred_positive_spin_frame_and_whose_inverse_is_smooth h x sy po hd
  let g:=fun y=>K.symm y
  have gx:g x=0:=by
    change K.symm x=0
    have Q:K (0:SpaceModel)=x:=by rw [show K (0:SpaceModel)=f 0 from congrFun kf 0,f0]
    rw [←Q,K.left_inv ks]
  have eq(y:SpaceModel):actualSpatialJacobian f y=actualChartJacobian f y:=by
    ext a i
    exact (actual_spatial_transfer_axis (fderiv ℝ f y) a i).trans (actual_axis_jacobian f y (s.differentiable (by simp) y) a i).symm
  have jc:Continuous (fun y=>actualSpatialJacobian f y):=by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro i
    exact (actual_spatial_jacobian_slot_jet f y (s.contDiffAt.of_le (by simp)) a i).continuousAt
  have jpos:∀ᶠ t in 𝓝 (0:SpaceModel),0<(actualSpatialJacobian f t).det:=
    (jc.matrix_det.continuousAt (x:=(0:SpaceModel))).eventually (Ioi_mem_nhds (show 0<(actualSpatialJacobian f 0).det by rw [eq];exact jp))
  have gt:Tendsto g (𝓝 x) (𝓝 (0:SpaceModel)):=by
    rw [←gx]
    exact K.symm.continuousOn.continuousAt (K.open_target.mem_nhds kt)
  have d1:ContDiffAt ℝ 1 g x:=kg.of_le (by simp)
  obtain ⟨_,S,Sx,_,dS⟩:=contDiffAt_one_iff.mp d1
  refine ⟨f,g,s,f0,gx,(eq 0).trans j0,normal,first,eq,?_⟩
  filter_upwards [K.open_target.mem_nhds kt,Sx,gt.eventually jpos] with y hy ys pos
  have gy:g y∈K.source:=K.symm.map_source hy
  have fgy:f (g y)=y:=(congrFun kf (g y)).symm.trans (K.right_inv hy)
  refine ⟨fgy,?_,(dS _ ys).differentiableAt,pos⟩
  filter_upwards [K.open_source.mem_nhds gy] with u hu
  change K.symm (f u)=u
  rw [←congrFun kf u,K.left_inv hu]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_canonical_normal_chart_of_the_very_same_original_positive_spatial_metric_has_a_single_positive_orientation_window_with_its_true_two_sided_inverse_and_its_spatial_differential_at_every_neighboring_original_point
