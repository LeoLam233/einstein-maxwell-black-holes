import TOD2_FORWARD_KN_ACTUAL_SCALAR_VALUE_AND_FIRST_DIFFERENTIAL_AGREEMENT_IS_PRESERVED_BY_THE_PRECISE_FINITE_SUM_AND_PRODUCTS_USED_TO_RAISE_LOWER_AND_DENSITIZE_THE_VARIABLE_HORIZONTAL_FRAME_M97
import integration_tod3.RecoveryActualNormalConformalRicciPhysical
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford PairedGeometry Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_zero_of_each_true_normal_spatial_axis_derivative_of_a_differentiable_scalar_pays_its_entire_constant_first_jet
    (f:SpaceModel→ℝ) (x:SpaceModel) (d:DifferentiableAt ℝ f x)
    (zero:∀i:Ix3,normCutSpatialPartial f x i=0):
    knActualSameSpatialScalarFirstJet f (fun _=>f x) x:=by
  have der:fderiv ℝ f x=0:=by
    ext u
    let L:=fderiv ℝ f x
    have zz(i:Ix3):L (endUnitAxis i)=0:=zero i
    change L u=0
    rw [←sum_smul_endUnitAxis u,map_sum]
    simp only [map_smul,zz,smul_zero,Finset.sum_const_zero]
  exact knActualSameSpatialScalarFirstJet.constant rfl (der ▸ d.hasFDerivAt)

theorem kn_actual_the_actual_normal_point_of_a_positive_original_spatial_metric_pays_identity_first_jets_for_both_covariant_and_contravariant_metric_and_its_actual_riemannian_volume
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sy:∀y∈Ω,∀i j,h y i j=h y j i)
    (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x:SpaceModel) (hx:x∈Ω) (one:h x=1) (flat:∀k i j,normCutSpatialPartial (fun y=>h y i j) x k=0):
    (∀i j,knActualSameSpatialScalarFirstJet (fun z=>h z i j) (fun _=>(1:SpinRealMatrix) i j) x) ∧
    (∀i j,knActualSameSpatialScalarFirstJet (fun z=>(h z)⁻¹ i j) (fun _=>(1:SpinRealMatrix) i j) x) ∧
      knActualSameSpatialScalarFirstJet (actualHorizontalChartDensity h) (fun _=>1) x:=by
  have hd(i j:Ix3):DifferentiableAt ℝ (fun y=>h y i j) x:=((hs i j).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have hi(i j:Ix3):DifferentiableAt ℝ (fun y=>(h y)⁻¹ i j) x:=((actual_native_spin_inverse_h_smooth Ω h hs sy po i j).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have det:0<(h x).det:=by rw [one,Matrix.det_one];norm_num
  have den0:actualHorizontalChartDensity h x=1:=by simp [actualHorizontalChartDensity,one]
  have dens:=actualHorizontal_density_chart_partial h x 0 det hd
  have flatρ(k:Ix3):normCutSpatialPartial (actualHorizontalChartDensity h) x k=0:=by
    rw [(actualHorizontal_density_chart_partial h x k det hd).2]
    simp only [actualHorizontalRaisedMetricDirectional,flat]
    change actualHorizontalChartDensity h x/2*(∑i:Ix3,((h x)⁻¹*(0:SpinRealMatrix)) i i)=0
    simp
  have id:(1:SpinRealMatrix)⁻¹=1:=by simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
  refine ⟨?_,?_,?_⟩
  · intro i j
    have a:=kn_actual_zero_of_each_true_normal_spatial_axis_derivative_of_a_differentiable_scalar_pays_its_entire_constant_first_jet (fun y=>h y i j) x (hd i j) (fun k=>flat k i j)
    simpa only [one] using a
  · intro i j
    have a:=kn_actual_zero_of_each_true_normal_spatial_axis_derivative_of_a_differentiable_scalar_pays_its_entire_constant_first_jet (fun y=>(h y)⁻¹ i j) x (hi i j) (fun k=>actual_original_h_inverse_normal_first_jet Ω O h hs sy po x hx flat k i j)
    simpa only [one,id] using a
  · have a:=kn_actual_zero_of_each_true_normal_spatial_axis_derivative_of_a_differentiable_scalar_pays_its_entire_constant_first_jet (actualHorizontalChartDensity h) x dens.1 flatρ
    simpa only [den0] using a

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_actual_normal_point_of_a_positive_original_spatial_metric_pays_identity_first_jets_for_both_covariant_and_contravariant_metric_and_its_actual_riemannian_volume
