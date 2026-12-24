import _native_ldh_flux_15.C30RSeatFluxSelectedMetric
import integration_tod3.SpinActualPhysicalTransitionChain
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem the_actual_selected_metric_mark_has_nonsingular_jacobian_without_any_orientation_input
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {R:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R k)(C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (y:SpaceModel)(hy:y∈k.target):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=k.symm y
    let e:=C.chart q
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (originalSelectedHarmonicJacobian C k y).det≠0 :=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro q e ec ei
  let T:=fun w=>e (k.symm w)
  let U:=fun w=>k (e.symm w)
  have dT:DifferentiableAt ℝ T y:=the_two_actual_smooth_orbit_marks_give_their_true_cartesian_transition_derivative H D mark C y hy ec
  have given:q∈k.source:=k.map_target hy
  have localT:T y∈e.target:=e.map_source (C.memSource q)
  have xn:e.symm (T y)=q:=e.left_inv (C.memSource q)
  have fa:ContMDiffAt CutModel CutModel ∞ k (e.symm (T y)):=by
    rw [xn]; exact (mark.2.1 q given).contMDiffAt (k.open_source.mem_nhds given)
  have fb:ContMDiffAt NativeSpaceModel CutModel ∞ e.symm (T y):=(ei (T y) localT).contMDiffAt (e.open_target.mem_nhds localT)
  have dU:DifferentiableAt ℝ U (T y):=(contMDiffAt_iff_contDiffAt.mp (fa.comp (T y) fb)).differentiableAt (by simp)
  have eq:(U∘T)=ᶠ[𝓝 y] id:=by
    filter_upwards [k.open_target.mem_nhds hy,k.symm.continuousAt hy (e.open_source.mem_nhds (C.memSource q))] with w kw ew
    change k (e.symm (e (k.symm w)))=w
    rw [e.left_inv ew,k.right_inv kw]
  have derive:=(dU.hasFDerivAt.comp y dT.hasFDerivAt).fderiv
  have inv:(fderiv ℝ U (T y)).comp (fderiv ℝ T y)=ContinuousLinearMap.id ℝ SpaceModel:=
    derive.symm.trans (eq.fderiv_eq.trans (hasFDerivAt_id y).fderiv)
  have idM:actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1:=by
    ext i j
    rw [actual_spatial_transfer_axis]
    simp [endUnitAxis,Matrix.one_apply,eq_comm]
  have mati:=congrArg actualSpatialTransferMatrix inv
  rw [actual_spatial_transfer_comp,idM] at mati
  have de:=congrArg Matrix.det mati
  rw [Matrix.det_mul,Matrix.det_one] at de
  intro bad
  change (actualSpatialTransferMatrix (fderiv ℝ T y)).det=0 at bad
  rw [bad,mul_zero] at de
  exact zero_ne_one de

theorem each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad
    (h g J:SpinRealMatrix)(hs:∀i j,h i j=h j i)(hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (gs:∀i j,g i j=g j i)(gp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v)(pull:g=J.transpose*h*J):
    let A:=actualSpinCoframe h
    let B:=actualSpinFrame g
    let U:=A*J*B
    U.transpose*U=1 ∧ U*U.transpose=1 ∧ J*B=actualSpinFrame h*U:=by
  intro A B U
  have ah:A.transpose*A=h:=(actual_spin_coframe_gram_positive h hs hp).1
  let P:=actualSpinCoframe g
  have pp:P.transpose*P=g:=(actual_spin_coframe_gram_positive g gs gp).1
  have pb:P*B=1:=(actual_spin_coframe_dual_exact g gs gp).1
  have ap:actualSpinFrame h*A=1:=(actual_spin_coframe_dual_exact h hs hp).2
  have ort:U.transpose*U=1:=by
    calc
      _=B.transpose*((J.transpose*(A.transpose*A))*J)*B:=by simp only [U,Matrix.transpose_mul];noncomm_ring
      _=B.transpose*g*B:=by rw [ah,←pull]
      _=(P*B).transpose*(P*B):=by rw [←pp,Matrix.transpose_mul];noncomm_ring
      _=1:=by rw [pb,Matrix.transpose_one,Matrix.one_mul]
  have dd:=congrArg Matrix.det ort
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at dd
  have un:U.det≠0:=by intro z;rw [z,zero_mul] at dd;exact zero_ne_one dd
  have iu:U⁻¹=U.transpose:=Matrix.inv_eq_left_inv ort
  refine ⟨ort,?_,?_⟩
  · rw [←iu,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr un)]
  · calc _=(actualSpinFrame h*A)*J*B:=by rw [ap,Matrix.one_mul]
         _=_:=by dsimp only [U];noncomm_ring

#print axioms the_actual_selected_metric_mark_has_nonsingular_jacobian_without_any_orientation_input
#print axioms each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad
end
end EMClassification.Tod3.C30RSeatFlux
