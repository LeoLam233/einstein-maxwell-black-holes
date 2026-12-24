import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
import integration_tod3.SpinActualSpatialJacobianPiola
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford Set Filter Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "E" => SpaceTimeModel

def knActualHorizontalBasisChange (e:Ix3→E→E) (C:Ix3→Ix3→E→ℝ) (j:Ix3) (z:E):E:=
  ∑a:Ix3,C a j z • e a z

theorem kn_actual_moving_horizontal_basis_change_derivative_reads_both_the_true_moving_frame_and_the_finite_change_matrix
    (e:Ix3→E→E) (C:Ix3→Ix3→E→ℝ) (x:E) (de:∀a,DifferentiableAt ℝ (e a) x)
    (dC:∀a j,DifferentiableAt ℝ (C a j) x) (j:Ix3) (W:E):
    fderiv ℝ (knActualHorizontalBasisChange e C j) x W=
      (∑b:Ix3,fderiv ℝ (C b j) x W • e b x)+(∑b:Ix3,C b j x • fderiv ℝ (e b) x W):=by
  have D:=HasFDerivAt.fun_sum (u:=(Finset.univ:Finset Ix3)) (fun b _=>((dC b j).hasFDerivAt.smul (de b).hasFDerivAt))
  change fderiv ℝ (fun z=>∑a:Ix3,(C a j • e a) z) x W=_
  rw [D.fderiv]
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,Finset.sum_add_distrib]
  abel

theorem kn_actual_true_commuting_changes_of_spatial_horizontal_coordinates_transform_the_original_vertical_curvature_by_both_jacobian_slots_and_generate_no_new_tangent_bracket
    (e:Ix3→E→E) (C:Ix3→Ix3→E→ℝ) (Ω:SpinRealMatrix) (x T:E)
    (de:∀a,DifferentiableAt ℝ (e a) x) (dC:∀a j,DifferentiableAt ℝ (C a j) x)
    (br:∀a b,chartTrueFieldBracket (e a) (e b) x=Ω a b • T)
    (mixed:∀i j b,fderiv ℝ (C b j) x (knActualHorizontalBasisChange e C i x)=
      fderiv ℝ (C b i) x (knActualHorizontalBasisChange e C j x)) (i j:Ix3):
    let W:=knActualHorizontalBasisChange e C
    let J:SpinRealMatrix:=fun a k=>C a k x
    chartTrueFieldBracket (W i) (W j) x=(J.transpose*Ω*J) i j • T:=by
  intro W J
  have first(k l:Ix3):fderiv ℝ (W l) x (W k x)=
      (∑b:Ix3,fderiv ℝ (C b l) x (W k x) • e b x)+
      ∑b:Ix3,∑a:Ix3,(C b l x*C a k x) • fderiv ℝ (e b) x (e a x):=by
    rw [kn_actual_moving_horizontal_basis_change_derivative_reads_both_the_true_moving_frame_and_the_finite_change_matrix e C x de dC]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    change C b l x • fderiv ℝ (e b) x (∑a:Ix3,C a k x • e a x)=_
    rw [map_sum,Finset.smul_sum]
    simp only [map_smul,smul_smul]
  have same:(∑b:Ix3,fderiv ℝ (C b j) x (W i x) • e b x)=∑b:Ix3,fderiv ℝ (C b i) x (W j x) • e b x:=
    Finset.sum_congr rfl (fun b _=>congrArg (fun r:ℝ=>r • e b x) (mixed i j b))
  unfold chartTrueFieldBracket
  rw [first i j,first j i,same,add_sub_add_left_eq_sub]
  rw [Finset.sum_comm (f:=fun b a:Ix3=>(C b j x*C a i x) • fderiv ℝ (e b) x (e a x))]
  rw [←Finset.sum_sub_distrib]
  have summand(a b:Ix3):
      (C b j x*C a i x) • fderiv ℝ (e b) x (e a x)-
        (C a i x*C b j x) • fderiv ℝ (e a) x (e b x)=(C a i x*Ω a b*C b j x) • T:=by
    rw [mul_comm (C b j x) (C a i x),←smul_sub,show fderiv ℝ (e b) x (e a x)-fderiv ℝ (e a) x (e b x)=Ω a b • T from br a b,smul_smul]
    congr 1
    ring
  have pair:(J.transpose*Ω*J) i j=∑a:Ix3,∑b:Ix3,C a i x*Ω a b*C b j x:=by
    change (∑b:Ix3,(∑a:Ix3,J a i*Ω a b)*J b j)=∑a:Ix3,∑b:Ix3,C a i x*Ω a b*C b j x
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [←Finset.sum_sub_distrib,summand]
  rw [pair]
  simp only [Finset.sum_smul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_true_commuting_changes_of_spatial_horizontal_coordinates_transform_the_original_vertical_curvature_by_both_jacobian_slots_and_generate_no_new_tangent_bracket
