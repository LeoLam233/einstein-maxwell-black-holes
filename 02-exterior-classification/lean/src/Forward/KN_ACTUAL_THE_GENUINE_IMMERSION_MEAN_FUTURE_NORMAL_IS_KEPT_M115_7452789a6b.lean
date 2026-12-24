import TOD2_FORWARD_KN_ACTUAL_THE_POSITIVE_HODGE_SPATIAL_RELABELING_IS_A_TRUE_SMOOTH_ORBIT_CHART_WHOSE_ZERO_SECTION_CLOCK_AND_ALL_FOUR_RAW_PRODUCT_COORDINATES_ARE_THE_PHYSICAL_REFLECTION_M87
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART
import integration_tod3.SpinActualPhysicalTransitionChain
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford ChartCovariance StationaryRicci
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
local notation "E" => SpaceTimeModel

theorem kn_actual_each_invertible_real_linear_spatial_relabeling_has_its_true_native_Jacobian_determinant_nonzero_at_every_point
    (A:SpaceModel≃L[ℝ]SpaceModel) (v:SpaceModel):(actualSpatialJacobian A v).det≠0:=by
  let L:=A.toContinuousLinearMap
  let I:=A.symm.toContinuousLinearMap
  have comp:I.comp L=ContinuousLinearMap.id ℝ SpaceModel:=by ext a : 1;exact A.symm_apply_apply a
  have mat:actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1:=by
    change LinearMap.toMatrix _ _ (LinearMap.id:SpaceModel→ₗ[ℝ]SpaceModel)=1
    exact LinearMap.toMatrix_id _
  have prod:actualSpatialTransferMatrix I*actualSpatialTransferMatrix L=1:=by
    rw [←actual_spatial_transfer_comp,comp,mat]
  have det:=congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one] at det
  have der:fderiv ℝ A v=L:=A.hasFDerivAt.fderiv
  change (actualSpatialTransferMatrix (fderiv ℝ A v)).det≠0
  rw [der]
  exact fun zz=>by rw [zz,mul_zero] at det;exact zero_ne_one det

theorem kn_actual_the_original_spacelike_section_has_the_same_true_immersion_mean_curvature_in_its_own_spatial_coordinates_and_in_the_signed_Hodge_chart_with_the_original_normal_unchanged
    {Q:Type*} [TopologicalSpace Q] (e:OpenPartialHomeomorph Q SpaceModel)
    (q:Q) (G:Cov2) (j n:Q→E):
    let a:=knActualReflectedPhysicalOrbitChart e
    let u:=e q
    let f:=j∘e.symm
    let ν:=n∘e.symm
    MetricConnectionAt G (f u) → ContDiffAt ℝ ∞ f u →
    (∀v:SpaceModel,chartB G (f u) (ν u) (fderiv ℝ f u v)=0) →
    (actualGraphImmersionNativeH G f u).det≠0 →
    actualGraphImmersionMaximalGauge G (j∘a.symm) (n∘a.symm) (a q)=
      actualGraphImmersionMaximalGauge G f ν u:=by
  intro a u f ν gm fs orth hd
  let R:=knActualSpatialDomainSignFlip
  let K:=R.symm
  have addr:K (a q)=u:=R.symm_apply_apply _
  have js:ContDiffAt ℝ ∞ f (K (a q)):=addr.symm ▸ fs
  have js2:ContDiffAt ℝ 2 f (K (a q)):=js.of_le (by simp)
  have ks2:ContDiffAt ℝ 2 (fun w:SpaceModel=>K w) (a q):=K.contDiff.contDiffAt
  have nb:∀ᶠ y in 𝓝 (K (a q)),ContDiffAt ℝ 2 f y:=js2.eventually (by norm_num)
  have near:∀ᶠ w in 𝓝 (a q),DifferentiableAt ℝ (fun v:SpaceModel=>K v) w ∧ DifferentiableAt ℝ f (K w):=by
    filter_upwards [K.continuous.continuousAt.tendsto.eventually nb] with w hw
    have h:ContDiffAt ℝ 2 f (K w):=hw
    exact ⟨K.differentiableAt,h.differentiableAt (by norm_num)⟩
  have tr:=actualGraph_same_true_maximal_condition_under_spatial_rechart G f ν K (a q) (addr.symm ▸ gm)
     js2 ks2 near (addr.symm ▸ orth) (addr.symm ▸ hd)
    (kn_actual_each_invertible_real_linear_spatial_relabeling_has_its_true_native_Jacobian_determinant_nonzero_at_every_point K (a q))
  change actualGraphImmersionMaximalGauge G (f∘K) (ν∘K) (a q)=_
  exact tr.trans (congrArg (actualGraphImmersionMaximalGauge G f ν) addr)
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_spacelike_section_has_the_same_true_immersion_mean_curvature_in_its_own_spatial_coordinates_and_in_the_signed_Hodge_chart_with_the_original_normal_unchanged
