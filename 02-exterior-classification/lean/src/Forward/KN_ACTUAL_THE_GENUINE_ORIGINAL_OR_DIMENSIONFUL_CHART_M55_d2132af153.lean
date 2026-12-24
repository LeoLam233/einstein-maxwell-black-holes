import integration_tod3.RecoveryActualRoundConeCenter
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_LOG_LAPSE_GRADIENT_GENERATES_ONE_DEVELOPED_CONE_CENTER_AND_ITS_EXACT_RADIUS_M30

namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem kn_actual_the_original_parallel_log_gradient_has_its_unscaled_physical_length_as_the_conformal_cone_homothety_constant
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (x : SpaceModel) (lp : 0<ℓ x)
    (ld : DifferentiableAt ℝ ℓ x)
    (hd : ∀ k j,DifferentiableAt ℝ (fun y=>h y k j) x)
    (sym : ∀ k j,h x k j=h x j k)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (w₀:ℝ) (unit : (∑ j : Ix3,nativeSpinConformalLogDifferential ℓ x j*actualRecoveryLogVector h ℓ x j)=w₀)
    (par : ∀ i k,actualRecoveryWrittenCovariant h (actualRecoveryLogVector h ℓ) x i k=0)
    (i k : Ix3) :
    actualRecoveryWrittenCovariant (nativeSpinConformalMetric h ℓ) (actualRecoveryLogVector h ℓ) x i k=
      (1:SpinRealMatrix) k i*w₀ := by
  let e := nativeSpinConformalLogDifferential ℓ x
  let w := actualRecoveryLogVector h ℓ x
  let c := nativeSpinConformalMetric h ℓ
  have hw : (h x).mulVec w=e := by
    change (h x).mulVec (((h x)⁻¹).mulVec e)=e
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit _ sym pos),Matrix.one_mulVec]
  have A : ∑ j : Ix3,(1:SpinRealMatrix) k j*w j=w k := congrFun (Matrix.one_mulVec w) k
  have B : (∑ j : Ix3,h x i j*w j)=e i := congrFun hw i
  have C (j : Ix3) :
      actualNativeSpinGamma c i x k j*w j=
        actualNativeSpinGamma h i x k j*w j+
          e i*((1:SpinRealMatrix) k j*w j)+(1:SpinRealMatrix) k i*(e j*w j)-
          w k*(h x i j*w j) := by
    rw [actual_native_spin_conformal_Gamma h ℓ x lp ld hd sym pos i k j]
    change (_+e i*(1:SpinRealMatrix) k j+e j*(1:SpinRealMatrix) k i-w k*h x i j)*w j=_
    ring
  unfold actualRecoveryWrittenCovariant
  change normCutSpatialPartial (fun y=>actualRecoveryLogVector h ℓ y k) x i+
    (∑ j : Ix3,actualNativeSpinGamma c i x k j*w j)=_
  simp only [C,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,A,B]
  change normCutSpatialPartial (fun y=>actualRecoveryLogVector h ℓ y k) x i+
    ((∑ j : Ix3,actualNativeSpinGamma h i x k j*w j)+e i*w k+(1:SpinRealMatrix) k i*
      (∑ j : Ix3,e j*w j)-w k*e i)=_
  rw [show (∑ j : Ix3,e j*w j)=w₀ from unit]
  have p := par i k
  unfold actualRecoveryWrittenCovariant at p
  change normCutSpatialPartial (fun y=>actualRecoveryLogVector h ℓ y k) x i+
    (∑ j : Ix3,actualNativeSpinGamma h i x k j*w j)=0 at p
  linarith only [p,mul_comm (e i) (w k)]



theorem kn_actual_constant_physical_scaling_of_a_parallel_spatial_vector_rescales_its_entire_true_covariant_derivative
    (g:SpatialCov2) (W:SpaceModel→Tangent) (x:SpaceModel) (a:ℝ)
    (wd:∀j,DifferentiableAt ℝ (fun z=>W z j) x) (i k:Ix3):
    actualRecoveryWrittenCovariant g (fun z=>a • W z) x i k=a*actualRecoveryWrittenCovariant g W x i k:=by
  have v:normCutSpatialPartial (fun y:SpaceModel=>(a • W y) k) x i=a*normCutSpatialPartial (fun y=>W y k) x i:=by
    change fderiv ℝ (fun y:SpaceModel=>a*W y k) x (endUnitAxis i)=_
    rw [((wd k).hasFDerivAt.const_mul a).fderiv]
    rfl
  unfold actualRecoveryWrittenCovariant
  rw [v,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change _*(a*W x j)=a*(_*W x j)
  ring

theorem kn_actual_in_unscaled_ADM_units_the_square_mass_times_the_true_raised_electric_field_generates_unit_dilation_of_the_development
    (h:SpatialCov2) (l:SpaceModel→ℝ) (x:SpaceModel) (μ:ℝ) (mp:0<μ) (lp:0<l x)
    (ld:DifferentiableAt ℝ l x) (hd:∀i j,DifferentiableAt ℝ (fun y=>h y i j) x)
    (sy:∀i j,h x i j=h x j i) (po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (wc:∀j,DifferentiableAt ℝ (fun y=>actualRecoveryLogVector h l y j) x)
    (len:(∑j:Ix3,nativeSpinConformalLogDifferential l x j*actualRecoveryLogVector h l x j)=μ⁻¹^2)
    (par:∀i k,actualRecoveryWrittenCovariant h (actualRecoveryLogVector h l) x i k=0) (i k:Ix3):
    actualRecoveryWrittenCovariant (nativeSpinConformalMetric h l) (fun z=>μ^2 • actualRecoveryLogVector h l z) x i k=(1:SpinRealMatrix) k i:=by
  rw [kn_actual_constant_physical_scaling_of_a_parallel_spatial_vector_rescales_its_entire_true_covariant_derivative _ _ _ _ wc,
    kn_actual_the_original_parallel_log_gradient_has_its_unscaled_physical_length_as_the_conformal_cone_homothety_constant h l x lp ld hd sy po (μ⁻¹^2) len par]
  field_simp [mp.ne']

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_in_unscaled_ADM_units_the_square_mass_times_the_true_raised_electric_field_generates_unit_dilation_of_the_development
