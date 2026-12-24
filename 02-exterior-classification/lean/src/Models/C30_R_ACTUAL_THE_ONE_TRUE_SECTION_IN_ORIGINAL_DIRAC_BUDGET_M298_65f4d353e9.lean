import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIONARY_QUOTIENT_AND_TRUE_ROTATION_BUDGET_PAY_THE_UNSCALED_HORIZONTAL_ADM_METRIC_LIMIT_WITHOUT_A_SEPARATE_SLOPE_OF_EITHER_GRAPH_M282
import integration_tod3.RestActualPhysicalGraphNativeMetricCore
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CONFORMAL_MAXIMAL_SECTION_WRITES_ITS_TRUE_DEVELOPED_SHIFT_DIRECTLY_FROM_THE_SAME_SPACETIME_METRIC_STATIONARY_GENERATOR_AND_INVERSE_CONE_CHART_M62

/-! An end chart is not one of the physically oriented spin charts, and may
have the opposite handedness.  At each ray point use exactly the already
marked native center. Both tensor re-readings and each Cauchy bound come
from the differential of that one genuinely registered transition. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SpatialChartCovariance ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
variable {B M:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

theorem kn_actual_both_original_spatial_Gram_and_mixed_Killing_row_of_the_same_section_pull_to_the_present_marked_end_chart_and_its_true_Dirac_rotation_budget_bounds_all_three_actual_columns
    (A:ActualSpatialMetricAtlas B) (κ:B→M) (g:MetricField M) (T:(w:M)→TVec w)
    (e:OpenPartialHomeomorph B SpaceModel) (y:SpaceModel) (hy:y∈e.target)
    (smooth:ContMDiff CutModel STModel ∞ κ)
    (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (ac:∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q)
    (ai:∀q,ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q))
    (met:∀q z,A.metric q z=restMassActualNativeSpatialSectionPull (κ∘(A.chart q).symm) g z):
    let q:=e.symm y
    let a:=A.chart q
    let z:=a q
    let h:=A.metric q z
    let J:=actualChartJacobian (a∘e.symm) y
    let η:=fun w=>g w (T w)
    let ξ:=knActualNativeMapOneform (κ∘a.symm) η z
    let h₀:=restMassActualNativeSpatialSectionPull (κ∘e.symm) g y
    let ξ₀:=knActualNativeMapOneform (κ∘e.symm) η y
    (∀i k,h i k=h k i) → (∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v) →
    sq3 ((actualSpinFrame h).transpose *ᵥ ξ)≤1 →
    h₀=J.transpose*h*J ∧ ξ₀=J.transpose *ᵥ ξ ∧ ∀i:Ix3,(ξ₀ i)^2≤h₀ i i:=by
  intro q a z h J η ξ h₀ ξ₀ sy pos book
  let f:=a∘e.symm
  have eq:e q=y:=e.right_inv hy
  have both:q∈e.source∩a.source:=⟨e.map_target hy,A.memSource q⟩
  have I:=ei.contMDiffAt (e.open_target.mem_nhds hy)
  have fS:ContMDiffAt NativeSpaceModel NativeSpaceModel ∞ f y:=(ac q).comp y I
  have fd:DifferentiableAt ℝ f y:=(contMDiffAt_iff_contDiffAt.mp fS).differentiableAt (by simp)
  have ss:ContMDiffAt NativeSpaceModel STModel ∞ (κ∘e.symm) y:=smooth.contMDiffAt.comp y I
  have sc:ContMDiffAt NativeSpaceModel STModel ∞ (κ∘a.symm) z:=smooth.contMDiffAt.comp z (ai q)
  have gm:=rest_mass_actual_native_section_metric_overlap_from_actual_maps κ g e a q both (eq.symm ▸ ss) sc (eq.symm ▸ fd)
  rw [eq] at gm
  have mat:actualSpatialTransferMatrix (fderiv ℝ f y)=J:=by
    ext i j
    rw [actual_spatial_transfer_axis]
    exact (SpatialChartCovariance.actual_axis_jacobian f y fd i j).symm
  have gread:h₀=J.transpose*h*J:=by
    change h₀=(actualSpatialTransferMatrix (fderiv ℝ f y)).transpose*
      (restMassActualNativeSpatialSectionPull (κ∘a.symm) g z)*(actualSpatialTransferMatrix (fderiv ℝ f y)) at gm
    rwa [mat,←met q z] at gm
  have near:(κ∘e.symm)=ᶠ[𝓝 y]((κ∘a.symm)∘f):=by
    apply ((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).tendsto.eventually (a.open_source.mem_nhds both.2)).mono
    intro v hv
    change κ (e.symm v)=κ (a.symm (a (e.symm v)))
    rw [a.left_inv hv]
  have eread:ξ₀=J.transpose *ᵥ ξ:=
    kn_actual_the_spacetime_mixed_form_computed_on_the_developed_original_graph_is_the_true_pullback_of_the_native_mixed_form_under_its_genuine_inverse_spatial_chart (κ∘a.symm) (κ∘e.symm) η f y (sc.mdifferentiableAt (by simp)) fd near
  refine ⟨gread,eread,?_⟩
  intro i
  let v:Tangent:=fun k=>J k i
  have mixed:dot3 v ξ=(J.transpose *ᵥ ξ) i:=by
    simp only [v,dot3,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_three]
  have diag:spinPhysicalQuadratic h v=(J.transpose*h*J) i i:=by
    simp only [spinPhysicalQuadratic,v,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
    ring
  rw [gread,eread,←mixed,←diag]
  exact kn_actual_the_unit_original_shift_budget_in_its_native_Dirac_frame_bounds_every_genuine_tangent_covector_read_in_any_physical_column h ξ sy pos book v

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_both_original_spatial_Gram_and_mixed_Killing_row_of_the_same_section_pull_to_the_present_marked_end_chart_and_its_true_Dirac_rotation_budget_bounds_all_three_actual_columns
