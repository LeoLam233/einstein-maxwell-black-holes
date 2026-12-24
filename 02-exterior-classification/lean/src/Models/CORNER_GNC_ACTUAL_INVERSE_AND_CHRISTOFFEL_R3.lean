import integration_tod3.StationaryActualErnstPrimitiveBox
import Mathlib.Tactic

/-! C30R L2080 and L2111–2134, fixed true written GNC.
a0=r f, b0=r h₁, c0=r h₂. The entire radial row is constant,
so no derivative of a coordinate gauge is substituted. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev GIx := Fin 4
abbrev GMat := Matrix GIx GIx ℝ

def gncMetricMat (a0 b0 c0 h11 h12 h22:ℝ) : GMat :=
  !![a0,1,b0,c0; 1,0,0,0; b0,0,h11,h12; c0,0,h12,h22]

def gncScreenDet (h11 h12 h22:ℝ) : ℝ := h11*h22-h12^2

def gncInvMat (a0 b0 c0 h11 h12 h22:ℝ) : GMat :=
  let d := gncScreenDet h11 h12 h22
  let h₁ := (h12*c0-h22*b0)/d
  let h₂ := (h12*b0-h11*c0)/d
  let G := -a0-b0*h₁-c0*h₂
  !![0,1,0,0; 1,G,h₁,h₂; 0,h₁,h22/d,-h12/d; 0,h₂,-h12/d,h11/d]

theorem gnc_inverse_mat_product
    (a0 b0 c0 h11 h12 h22:ℝ) (d:gncScreenDet h11 h12 h22≠0) :
    gncMetricMat a0 b0 c0 h11 h12 h22*gncInvMat a0 b0 c0 h11 h12 h22=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gncMetricMat,gncInvMat,Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp [d] <;> unfold gncScreenDet <;> ring

theorem gnc_true_matrix_inverse
    (a0 b0 c0 h11 h12 h22:ℝ) (d:gncScreenDet h11 h12 h22≠0) :
    (gncMetricMat a0 b0 c0 h11 h12 h22)⁻¹=gncInvMat a0 b0 c0 h11 h12 h22 := by
  let M := gncMetricMat a0 b0 c0 h11 h12 h22
  let I := gncInvMat a0 b0 c0 h11 h12 h22
  have P : M*I=1 := gnc_inverse_mat_product a0 b0 c0 h11 h12 h22 d
  have Q := congrArg Matrix.det P
  rw [Matrix.det_mul,Matrix.det_one] at Q
  have U : IsUnit M.det := isUnit_iff_ne_zero.mpr fun z=>by simp [z] at Q
  have S : M.transpose=M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have T : I.transpose=I := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have L := congrArg Matrix.transpose P
  rw [Matrix.transpose_mul,Matrix.transpose_one,S,T] at L
  change M⁻¹=I
  calc
    _=1*M⁻¹ := (one_mul _).symm
    _=(I*M)*M⁻¹ := by rw [L]
    _=I*(M*M⁻¹) := mul_assoc _ _ _
    _=I := by rw [Matrix.mul_nonsing_inv M U,mul_one]

def gncWrittenMetric (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) : Cov2 :=
  fun x=>gncMetricMat (a0 x) (b0 x) (c0 x) (h11 x) (h12 x) (h22 x)

theorem gnc_written_radial_row_derivative_zero
    (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (i j:GIx) :
    chartPartial (fun z=>gncWrittenMetric a0 b0 c0 h11 h12 h22 z 1 j) x i=0 := by
  fin_cases j <;> simp [gncWrittenMetric,gncMetricMat,chartPartial]

theorem gnc_written_radial_column_derivative_zero
    (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (i j:GIx) :
    chartPartial (fun z=>gncWrittenMetric a0 b0 c0 h11 h12 h22 z j 1) x i=0 := by
  fin_cases j <;> simp [gncWrittenMetric,gncMetricMat,chartPartial]

theorem gnc_written_true_time_Christoffel
    (a0 b0 c0 h11 h12 h22:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (d:gncScreenDet (h11 x) (h12 x) (h22 x)≠0) (i j:GIx) :
    christoffel (gncWrittenMetric a0 b0 c0 h11 h12 h22) x 0 i j=
      -chartPartial (fun z=>gncWrittenMetric a0 b0 c0 h11 h12 h22 z i j) x 1/2 := by
  let g := gncWrittenMetric a0 b0 c0 h11 h12 h22
  have Inv : (g x)⁻¹=gncInvMat (a0 x) (b0 x) (c0 x) (h11 x) (h12 x) (h22 x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ d
  have R := gnc_written_radial_row_derivative_zero a0 b0 c0 h11 h12 h22 x
  change christoffel g x 0 i j=_
  unfold christoffel
  rw [Inv]
  simp [Fin.sum_univ_four,gncInvMat,g,R]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_inverse_mat_product
#print axioms EMClassification.WedgeEdge.gnc_true_matrix_inverse
#print axioms EMClassification.WedgeEdge.gnc_written_radial_row_derivative_zero
#print axioms EMClassification.WedgeEdge.gnc_written_radial_column_derivative_zero
#print axioms EMClassification.WedgeEdge.gnc_written_true_time_Christoffel
