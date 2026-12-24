import _native_ldh_flux_15.C30RSeatFluxGaussNorm

/-!
The original shape correction and the two normal contractions are
covariant tensors in the same true spatial chart. This moves the
smoothness proof off the selected pointwise orthonormal frames and
uses the unmodified normal and fields instead. The curvature slots
are still those of the actual original oriented Maxwell book.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
  EMClassification.PairedFlux Recovery
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "GMat" => Matrix Ix3 Ix3 ℝ
set_option maxHeartbeats 0

def actualGaussCovariantShiftDyad (x z : V3) : GMat :=
  fun i j=>x i*z j+x j*z i

def actualGaussCorrectedCovariantShape (h K Ω : GMat) (X : V3) (N : ℝ) : GMat :=
  K-(2*N)⁻¹ • actualGaussCovariantShiftDyad (h.mulVec X) (Ω.mulVec X)

theorem actual_Gauss_symmetric_covariant_shift_dyad_reads_all_true_orthonormal_slots
    (L : GMat) (x z : V3) :
    L.transpose*actualGaussCovariantShiftDyad x z*L=
      actualGaussCovariantShiftDyad (L.transpose.mulVec x) (L.transpose.mulVec z) := by
  ext i j
  simp only [actualGaussCovariantShiftDyad,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem actual_Gauss_skew_curvature_applied_to_the_true_shift_reads_its_native_cross_product_without_changing_the_frame
    (h L Ω : GMat) (X : V3) (gram : L.transpose*h*L=1) (skew : Ω.transpose= -Ω) :
    let v := L⁻¹.mulVec X
    let Ω₀ := L.transpose*Ω*L
    let c := horizontalCurvatureDensityRead 1 Ω₀
    L.transpose.mulVec (h.mulVec X)=v ∧
      L.transpose.mulVec (Ω.mulVec X)=cross3 v c := by
  intro v Ω₀ c
  have lU : IsUnit L.det := by
    apply isUnit_iff_ne_zero.mpr
    intro z
    have e := congrArg Matrix.det gram
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,z,zero_mul,mul_zero] at e
    exact zero_ne_one e
  have hL : L.transpose*h=L⁻¹ := by
    calc
      _=(L.transpose*h)*(L*L⁻¹) := by rw [Matrix.mul_nonsing_inv _ lU,Matrix.mul_one]
      _=L⁻¹ := by rw [←Matrix.mul_assoc,gram,Matrix.one_mul]
  have sk : Ω₀.transpose= -Ω₀ := by
    unfold Ω₀
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,skew,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have read : horizontalCurvatureMatrix c=Ω₀ := by
    have alt (i j : Ix3) : Ω₀ i j= -Ω₀ j i := congrFun (congrFun sk j) i
    simpa only [c,one_smul] using horizontalCurvature_density_read_inverse 1 one_ne_zero Ω₀ alt
  have La : L.mulVec v=X := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lU,Matrix.one_mulVec]
  have cv : Ω₀.mulVec v=L.transpose.mulVec (Ω.mulVec X) := by
    change (L.transpose*Ω*L).mulVec v=_
    rw [←La]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  refine ⟨?_,?_⟩
  · rw [Matrix.mulVec_mulVec,hL]
  · rw [←cv,←read]
    ext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,horizontalCurvatureMatrix,cross3,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem actual_Gauss_corrected_shape_equals_its_covariant_slice_correction_in_the_original_measured_frame_even_before_zero_cost
    (h L K Ω : GMat) (X : V3) (N : ℝ)
    (gram : L.transpose*h*L=1) (skew : Ω.transpose= -Ω) :
    let v := L⁻¹.mulVec X
    let c := horizontalCurvatureDensityRead 1 (L.transpose*Ω*L)
    let z := cross3 v c
    L.transpose*actualGaussCorrectedCovariantShape h K Ω X N*L=
      L.transpose*K*L-(show GMat from fun i j=>(v i*z j+v j*z i)/(2*N)) := by
  intro v c z
  obtain ⟨vread,zread⟩ :=
    actual_Gauss_skew_curvature_applied_to_the_true_shift_reads_its_native_cross_product_without_changing_the_frame h L Ω X gram skew
  unfold actualGaussCorrectedCovariantShape
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    actual_Gauss_symmetric_covariant_shift_dyad_reads_all_true_orthonormal_slots,vread,zread]
  ext i j
  change _ = (L.transpose*K*L) i j - (v i*z j+v j*z i)/(2*N)
  simp only [v,z,c,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,actualGaussCovariantShiftDyad,div_eq_mul_inv]
  ring

def actualGaussCovariantNormalOneForm (F : FourMatrix) (ν : Ix4→ℝ) : V3 :=
  fun i=> -(∑ a : Ix4,ν a*F a i.succ)

theorem actual_Gauss_the_same_normal_contraction_is_the_intrinsic_covector_on_the_original_section
    (F J : FourMatrix) (ν : Ix4→ℝ) (normal : ∀ a,J a 0=ν a) (space : ∀ j : Ix3,J 0 j.succ=0) :
    sameNormalElectric (J.transpose*F*J)=
      (actualRecoveryNativeSpatialFrameBlock J).transpose.mulVec (actualGaussCovariantNormalOneForm F ν) := by
  funext i
  unfold sameNormalElectric actualRecoveryNativeSpatialFrameBlock actualGaussCovariantNormalOneForm
  simp only [Matrix.mul_apply,Matrix.transpose_apply,normal,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.sum_univ_zero,space,mul_zero,zero_add,add_zero]
  ring

#print axioms actual_Gauss_corrected_shape_equals_its_covariant_slice_correction_in_the_original_measured_frame_even_before_zero_cost
#print axioms actual_Gauss_the_same_normal_contraction_is_the_intrinsic_covector_on_the_original_section
end
end EMClassification.Tod3.SpinEnd
