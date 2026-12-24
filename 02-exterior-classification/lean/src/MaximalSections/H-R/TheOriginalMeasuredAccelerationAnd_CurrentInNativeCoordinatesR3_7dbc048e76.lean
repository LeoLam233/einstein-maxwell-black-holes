
import C30RTod5TheTrueContactCurrentFromOneNativeMaxwellLapseBookR4
import C30RSeatHorizontalSignedNorm

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

/-- The physical acceleration, being normal-orthogonal, is reconstructed
from its own three spatial components in the original native product.
The only discarded vector is exactly zero: it is in the real Killing
line and also orthogonal to the same future normal with nonzero lapse. -/
theorem c30rTod5_the_actual_acceleration_components_are_the_original_horizontal_tangent_coefficients
    (A : Cov2) (z n u : SpaceTimeModel) (e : Ix3→SpaceTimeModel)
    (h C : Matrix Ix3 Ix3 ℝ) (a N : ℝ) (a0 : a≠0) (N0 : N≠0)
    (clock : -chartB A z n (a • eAxis 0)=N)
    (uNormal : chartB A z n u=0)
    (eNormal : ∀ i,chartB A z n (e i)=0)
    (eAxes : ∀ i j,(e j) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j)
    (eGram : ∀ i j,chartB A z (e i) (e j)=h i j)
    (hS : h.transpose=h) (c0 : IsUnit C.det)
    (gram : C.transpose*h*C=1) :
    let original := fun i : Ix3=>u i.succ
    let raw := fun i : Ix3=>chartB A z u (∑ j,C j i • e j)
    C *ᵥ raw=original := by
  intro original raw
  let V := ∑ j,original j • e j
  have axes (i : Ix3) : V i.succ=u i.succ := by
    let P : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) i.succ
    calc
      V i.succ = ∑ j : Ix3,original j*(e j) i.succ := by
        change P (∑ j : Ix3,original j • e j)=_
        rw [map_sum]
        simp only [map_smul,smul_eq_mul]
        rfl
      _ = u i.succ := by
        simp only [eAxes,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
          Finset.sum_ite_eq',Finset.mem_univ,if_true]
        rfl
  have vNormal : chartB A z n V=0 := by
    simp only [V,map_sum,map_smul,smul_eq_mul,eNormal,mul_zero,Finset.sum_const_zero]
  let c := u 0-V 0
  have diff : u-V=c • eAxis 0 := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change u 0-V 0=c*1
      rw [mul_one]
    · change u j.succ-V j.succ=c*(if j.succ=0 then 1 else 0)
      rw [axes j,sub_self,if_neg j.succ_ne_zero,mul_zero]
  have nT : chartB A z n (eAxis 0)≠0 := by
    intro e
    rw [map_smul,smul_eq_mul,e,mul_zero,neg_zero] at clock
    exact N0 clock.symm
  have cc : c=0 := by
    have b := congrArg (fun u':SpaceTimeModel=>chartB A z n u') diff
    simp only [map_sub,map_smul,smul_eq_mul,uNormal,vNormal,sub_self] at b
    exact (mul_eq_zero.mp b.symm).resolve_right nT
  have uv : u=V := sub_eq_zero.mp (by rw [diff,cc,zero_smul])
  have row : raw=C.transpose *ᵥ (h *ᵥ original) := by
    funext i
    change chartB A z u (∑ j,C j i • e j)=(C.transpose *ᵥ (h *ᵥ original)) i
    rw [uv]
    simp only [V,map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,eGram,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have sym : h k j=h j k := congrArg (fun M : Matrix Ix3 Ix3 ℝ=>M j k) hS
    rw [sym]
    ring
  have Ci : C.transpose*h=C⁻¹ := by
    calc
      _ = (C.transpose*h)*(C*C⁻¹) := by rw [Matrix.mul_nonsing_inv C c0,Matrix.mul_one]
      _ = (C.transpose*h*C)*C⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,Matrix.one_mul]
  have fold : C.transpose *ᵥ (h *ᵥ original)=(C.transpose*h) *ᵥ original := by
    rw [Matrix.mulVec_mulVec]
  rw [row,fold,Ci,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv C c0,Matrix.one_mulVec]

/-- The inverse of a physical Gram in a normalized basis is the
product of its actual frame matrix and transpose. -/
theorem c30rTod5_true_normalized_frame_reads_the_same_inverse_Gram
    (h C : Matrix Ix3 Ix3 ℝ) (c0 : IsUnit C.det) (gram : C.transpose*h*C=1) :
    h⁻¹=C*C.transpose := by
  let J := C⁻¹
  have CS : C*J=1 := Matrix.mul_nonsing_inv C c0
  have hh : h=J.transpose*J := by
    calc
      _=(C*J).transpose*h*(C*J) := by rw [CS,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      _=J.transpose*(C.transpose*h*C)*J := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _=_ := by rw [gram,Matrix.mul_one]
  have jc : J*C=1 := Matrix.nonsing_inv_mul C c0
  have jc0 : IsUnit J.det := by
    rw [show J=C⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact c0.inv
  have ji : J⁻¹=C := by
    calc
      _=J⁻¹*(J*C) := by rw [jc,Matrix.mul_one]
      _=(J⁻¹*J)*C := by simp only [Matrix.mul_assoc]
      _=_ := by rw [Matrix.nonsing_inv_mul J jc0,Matrix.one_mul]
  have adj : (h)⁻¹=C*C.transpose := by
    have ti : (J.transpose)⁻¹=C.transpose := by
      calc
        _=(J⁻¹).transpose := (Matrix.transpose_nonsing_inv J).symm
        _=_ := congrArg Matrix.transpose ji
    rw [hh,Matrix.mul_inv_rev,ji,ti]
  exact adj

/-- Passing back from the physically normalized three-vector identity
to the coordinate flux uses the *actual inverse* of h and the same
horizontal two-form. No arbitrary drift vector is used. -/
theorem c30rTod5_the_same_oriented_gap_gradient_writes_the_exact_intrinsic_contact_current
    (h : SpatialCov2) (x : SpaceModel) (N q m : SpaceModel→ℝ)
    (C Ω : Matrix Ix3 Ix3 ℝ) (X V acc : V3) (c : V3)
    (c0 : IsUnit C.det) (gram : C.transpose*h x*C=1)
    (omega : C.transpose*Ω*C=horizontalCurvatureMatrix c)
    (Z : SpaceModel→V3) (zt : Z x=(h x)⁻¹ *ᵥ (Ω *ᵥ X))
    (Native : (2*N x)⁻¹ •
        (C.transpose *ᵥ (fun i=>fderiv ℝ q x (horizontalSpatialAxis i))+
          (2*q x) • cross3 (C⁻¹ *ᵥ X) c)=
      m x • (C⁻¹ *ᵥ V)-N x • (C⁻¹ *ᵥ acc)) :
    actualHorizontalContactIntrinsicCurrent h N q Z x=m x • V-N x • acc := by
  let J := C⁻¹
  let d := fun i=>fderiv ℝ q x (horizontalSpatialAxis i)
  have CS : C*J=1 := Matrix.mul_nonsing_inv C c0
  have adj : (h x)⁻¹=C*C.transpose :=
    c30rTod5_true_normalized_frame_reads_the_same_inverse_Gram (h x) C c0 gram
  have omv (v : V3) : horizontalCurvatureMatrix c *ᵥ v=cross3 v c := by
    funext i
    fin_cases i <;> simp [horizontalCurvatureMatrix,cross3,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have omegaX : C *ᵥ cross3 (J *ᵥ X) c=Z x := by
    rw [←omv,←omega,zt,adj]
    calc
      _=C *ᵥ (C.transpose *ᵥ (Ω *ᵥ (C *ᵥ (J *ᵥ X)))) := by
        simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _=C *ᵥ (C.transpose *ᵥ (Ω *ᵥ X)) := by
        rw [show C *ᵥ (J *ᵥ X)=X by rw [Matrix.mulVec_mulVec,CS,Matrix.one_mulVec]]
      _=_ := by rw [Matrix.mulVec_mulVec]
  have grad : C *ᵥ (C.transpose *ᵥ d)=(h x)⁻¹ *ᵥ d := by
    rw [Matrix.mulVec_mulVec,adj]
  have trans := congrArg (fun v : V3=>C *ᵥ v) Native
  change C *ᵥ ((2*N x)⁻¹ • (C.transpose *ᵥ d+(2*q x) • cross3 (J *ᵥ X) c))=
    C *ᵥ (m x • (J *ᵥ V)-N x • (J *ᵥ acc)) at trans
  rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,grad,omegaX,
      Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,CS,Matrix.one_mulVec,Matrix.one_mulVec] at trans
  funext i
  have p := congrFun trans i
  change (((h x)⁻¹ *ᵥ d) i+2*q x*Z x i)/(2*N x)=_
  change (2*N x)⁻¹*(((h x)⁻¹ *ᵥ d) i+2*q x*Z x i)=_ at p
  simpa only [div_eq_mul_inv,mul_comm] using p

#print axioms c30rTod5_the_actual_acceleration_components_are_the_original_horizontal_tangent_coefficients
#print axioms c30rTod5_the_same_oriented_gap_gradient_writes_the_exact_intrinsic_contact_current
end
end EMClassification.Tod4
