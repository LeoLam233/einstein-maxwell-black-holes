import integration_tod3.SpinActualNativeGammaSmooth
import integration_tod3.RecoveryActualNormalConformalRicciFromSameFlat
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford PairedGeometry SpinCompactness
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem kn_actual_the_same_normal_spatial_h_and_original_shift_and_curvature_give_the_zero_Levi_Civita_value_on_any_pair_and_the_genuine_entire_first_jets_of_Gamma_and_horizontal_contorsion_without_a_constant_metric_germ
    (Ω:Set SpaceModel) (op:IsOpen Ω) (h:SpatialCov2) (X c:SpaceModel→V3)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω) (sym:∀y∈Ω,∀i j,h y i j=h y j i)
    (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) (x:SpaceModel) (hx:x∈Ω)
    (flat:∀d i j,normCutSpatialPartial (fun y=>h y i j) x d=0)
    (dx:∀i,DifferentiableAt ℝ (fun y=>X y i) x) (dc:∀i,DifferentiableAt ℝ (fun y=>c y i) x):
    (∀u v,normCutIntrinsicGamma h x u v=0) ∧
    (∀i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) x) ∧
    (∀i j k,DifferentiableAt ℝ (fun y=>horizontalContorsionSlot (X y) (c y) i j k) x):=by
  have first(A:SpaceModel):endMatrixDiff h x A=0:=by
    ext i j
    let D:=fderiv ℝ (fun y=>h y i j) x
    have zz(d:Ix3):D (endUnitAxis d)=0:=flat d i j
    change D A=0
    rw [←sum_smul_endUnitAxis A,map_sum]
    simp only [map_smul,zz,smul_zero,Finset.sum_const_zero]
  refine ⟨?_,?_,?_⟩
  · intro u v
    have K:normCutKoszulCov h x u v=0:=by
      funext i
      simp [normCutKoszulCov,first,endMatrixPair]
    ext k
    change (((h x)⁻¹ *ᵥ normCutKoszulCov h x u v) k)=0
    simp only [K,Matrix.mulVec_zero,Pi.zero_apply]
  · intro i j
    let A:=fun z=>normCutIntrinsicGamma h z (endUnitAxis i) (endUnitAxis j)
    have dd(k:Ix3):DifferentiableAt ℝ (fun y=>A y k) x:=
      ((actual_native_spin_Gamma_smooth Ω op h hs sym po i k j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have expand:A=fun y=>∑k:Ix3,(A y k) • endUnitAxis k:=funext (fun y=>(sum_smul_endUnitAxis _).symm)
    change DifferentiableAt ℝ A x
    rw [expand]
    exact (HasFDerivAt.fun_sum (u:=(Finset.univ:Finset Ix3)) (fun k _=>(dd k).hasFDerivAt.smul_const (endUnitAxis k))).differentiableAt
  · have cur(i j:Ix3):DifferentiableAt ℝ (fun y=>horizontalCurvatureMatrix (c y) i j) x:=by
      fin_cases i <;> fin_cases j <;> first | exact dc _ | exact (dc _).neg | exact differentiableAt_const _
    intro i j k
    have num:=(((cur i j).mul (dx k)).sub ((cur j k).mul (dx i))).add ((cur k i).mul (dx j))
    have den:DifferentiableAt ℝ (fun _:SpaceModel=>(2:ℝ)⁻¹) x:=differentiableAt_const _
    apply (num.mul den).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _=>div_eq_mul_inv _ _)

#print axioms kn_actual_the_same_normal_spatial_h_and_original_shift_and_curvature_give_the_zero_Levi_Civita_value_on_any_pair_and_the_genuine_entire_first_jets_of_Gamma_and_horizontal_contorsion_without_a_constant_metric_germ
end
end EMClassification.Tod3.Recovery
