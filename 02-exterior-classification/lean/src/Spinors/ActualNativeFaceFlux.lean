import integration_tod3.SpinActualNativeGammaSmooth

/-! The radial chart-divergence coefficient is the true boundary
flux without an unproved area conversion. On an upper coordinate
face the positive unit normal is h⁻¹ ds / |ds|_h and the induced
area is the square root of the actual tangential Gram determinant. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
noncomputable section

def nativeSpinFaceAxis : Tangent := fun i=>(1:SpinRealMatrix) i 2

def nativeSpinFaceMetricArea (h : SpinRealMatrix) : ℝ :=
  Real.sqrt (h 0 0*h 1 1-h 0 1*h 1 0)

def nativeSpinFaceNormal (h : SpinRealMatrix) : Tangent :=
  (Real.sqrt (h⁻¹ 2 2))⁻¹ • (h⁻¹).mulVec nativeSpinFaceAxis

def nativeSpinMetricPair (h : SpinRealMatrix) (v w : Tangent) : ℝ :=
  ∑ i,v i*(h.mulVec w) i

theorem actual_native_spin_face_Gram_cofactor
    (h : SpinRealMatrix) (sym : ∀ i j,h i j=h j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    0<h⁻¹ 2 2 ∧
      h 0 0*h 1 1-h 0 1*h 1 0=h.det*(h⁻¹ 2 2) := by
  obtain ⟨p,s,w,h00,h01,_,h11,_,_⟩ := actual_spin_cholesky_coefficients h sym pos
  have wp : 0<cholW h := Real.sqrt_pos.2 w
  have R : h⁻¹ 2 2=((cholW h)⁻¹)^2 := by
    rw [actual_native_spin_h_inverse_same_frame h sym pos,Matrix.mul_apply]
    norm_num [actualSpinFrame,Fin.sum_univ_succ,pow_two]
  have det : h.det=(cholP h*cholS h*cholW h)^2 := by
    have G := congrArg Matrix.det (actual_spin_coframe_gram_positive h sym pos).1
    rw [Matrix.det_mul,Matrix.det_transpose] at G
    rw [←G]
    norm_num [Matrix.det_fin_three,actualSpinCoframe,pow_two]
  refine ⟨by rw [R]; exact sq_pos_of_pos (inv_pos.2 wp),?_⟩
  rw [R,det,←sym 0 1,h00,h01,h11]
  field_simp [wp.ne']
  ring

theorem actual_native_spin_face_normal_dual
    (h : SpinRealMatrix) (sym : ∀ i j,h i j=h j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) (v : Tangent) :
    nativeSpinMetricPair h v (nativeSpinFaceNormal h)=
      (Real.sqrt (h⁻¹ 2 2))⁻¹*v 2 := by
  have H : h.mulVec (nativeSpinFaceNormal h)=
      (Real.sqrt (h⁻¹ 2 2))⁻¹ • nativeSpinFaceAxis := by
    rw [nativeSpinFaceNormal,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit h sym pos),Matrix.one_mulVec]
  unfold nativeSpinMetricPair
  rw [H]
  simp only [nativeSpinFaceAxis,Pi.smul_apply,smul_eq_mul,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem actual_native_spin_face_normal_unit
    (h : SpinRealMatrix) (sym : ∀ i j,h i j=h j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    nativeSpinMetricPair h (nativeSpinFaceNormal h) (nativeSpinFaceNormal h)=1 := by
  rw [actual_native_spin_face_normal_dual h sym pos]
  have E : ((h⁻¹).mulVec nativeSpinFaceAxis) 2=h⁻¹ 2 2 := by
    change (∑ i,h⁻¹ 2 i*(1:SpinRealMatrix) i 2)=_
    rw [←Matrix.mul_apply,Matrix.mul_one]
  have hp := (actual_native_spin_face_Gram_cofactor h sym pos).1
  have R := Real.sq_sqrt hp.le
  have rp := (Real.sqrt_pos.2 hp).ne'
  unfold nativeSpinFaceNormal
  simp only [Pi.smul_apply,smul_eq_mul,E]
  field_simp [rp]
  nlinarith only [R]

theorem actual_native_spin_face_flux
    (h : SpinRealMatrix) (sym : ∀ i j,h i j=h j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) (v : Tangent) :
    nativeSpinFaceMetricArea h*nativeSpinMetricPair h v (nativeSpinFaceNormal h)=
      Real.sqrt h.det*v 2 := by
  obtain ⟨hp,g⟩ := actual_native_spin_face_Gram_cofactor h sym pos
  obtain ⟨J,jp⟩ := actual_spin_coframe_gram_positive h sym pos
  have D : 0<h.det := by rw [←J,Matrix.det_mul,Matrix.det_transpose]; exact mul_pos jp jp
  have np := Real.sqrt_pos.2 hp
  rw [nativeSpinFaceMetricArea,g,Real.sqrt_mul D.le,actual_native_spin_face_normal_dual h sym pos,
    ←mul_assoc, mul_assoc (Real.sqrt h.det),mul_inv_cancel₀ np.ne',mul_one]

#print axioms actual_native_spin_face_Gram_cofactor
#print axioms actual_native_spin_face_normal_unit
#print axioms actual_native_spin_face_flux
end
end EMClassification.Tod3.SpinClifford
