import TOD4_SCHAUDER_ACTUAL_SPATIAL_NORMALIZATION_R2
import integration_tod3.SpinActualPositiveOrthonormalFrame

/-! The real affine normalization of the scalar principal
matrix in Appendix A. The same Cholesky square root gives the
actual chart and its inverse; no auxiliary positive metric. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_positive_cholesky_normalized_frame
    (A : Matrix Ix3 Ix3 ℝ) (sym : ∀ i j,A i j=A j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic A v) :
    let L := (actualSpinCoframe A).transpose
    let P := (actualSpinCoframe A)⁻¹
    L*P.transpose=1 ∧ P.transpose*L=1 ∧ P.transpose*A*P=1 := by
  intro L P
  obtain ⟨G,hG⟩ := actual_spin_coframe_gram_positive A sym pos
  let M := actualSpinCoframe A
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hG.ne'
  have l : M*P=1 := Matrix.mul_nonsing_inv M hM
  have r : P*M=1 := Matrix.nonsing_inv_mul M hM
  have L' : L=M.transpose := rfl
  have a : L*P.transpose=1 := by
    rw [L',←Matrix.transpose_mul,r,Matrix.transpose_one]
  have b : P.transpose*L=1 := by
    rw [L',←Matrix.transpose_mul,l,Matrix.transpose_one]
  refine ⟨a,b,?_⟩
  rw [←G,←L',←Matrix.mul_assoc,b,Matrix.one_mul,l]

def actualGraphMatrixCoordinateMap (L : Matrix Ix3 Ix3 ℝ) (y : SpaceModel) : SpaceModel :=
  WithLp.toLp 2 (L.mulVec (fun i=>y i))

theorem actualGraph_matrixCoordinate_comp
    (L K : Matrix Ix3 Ix3 ℝ) (y : SpaceModel) :
    actualGraphMatrixCoordinateMap L (actualGraphMatrixCoordinateMap K y)=
      actualGraphMatrixCoordinateMap (L*K) y := by
  apply PiLp.ext
  intro i
  change (L.mulVec (K.mulVec (fun j=>y j))) i=((L*K).mulVec (fun j=>y j)) i
  rw [Matrix.mulVec_mulVec]

def actualGraphMatrixCoordinateEquiv
    (L K : Matrix Ix3 Ix3 ℝ) (l : L*K=1) (r : K*L=1) :
    SpaceModel ≃L[ℝ] SpaceModel :=
  (show SpaceModel ≃ₗ[ℝ] SpaceModel from
    { toFun:=actualGraphMatrixCoordinateMap L
      invFun:=actualGraphMatrixCoordinateMap K
      left_inv:=fun y=>by
        rw [actualGraph_matrixCoordinate_comp,r]
        apply PiLp.ext
        intro i
        exact congrFun (Matrix.one_mulVec y) i
      right_inv:=fun y=>by
        rw [actualGraph_matrixCoordinate_comp,l]
        apply PiLp.ext
        intro i
        exact congrFun (Matrix.one_mulVec y) i
      map_add':=fun y z=>by
        apply PiLp.ext
        intro i
        change (∑ j,L i j*(y j+z j))=(∑ j,L i j*y j)+(∑ j,L i j*z j)
        simp only [mul_add,Finset.sum_add_distrib]
      map_smul':=fun a y=>by
        apply PiLp.ext
        intro i
        change (∑ j,L i j*(a*y j))=a*(∑ j,L i j*y j)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }).toContinuousLinearEquiv

theorem actualGraph_matrixCoordinateEquiv_axis
    (L K : Matrix Ix3 Ix3 ℝ) (l : L*K=1) (r : K*L=1) (i j : Ix3) :
    actualGraphMatrixCoordinateEquiv L K l r (endUnitAxis j) i=L i j := by
  change (∑ k,L i k*endUnitAxis j k)=L i j
  rw [Finset.sum_eq_single j]
  · simp [endUnitAxis]
  · intro k _ hk
    have h0 : endUnitAxis j k=0 := by simp [endUnitAxis,Ne.symm hk]
    simp [h0]
  · simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_positive_cholesky_normalized_frame
#print axioms EMClassification.Tod4.actualGraph_matrixCoordinate_comp
#print axioms EMClassification.Tod4.actualGraph_matrixCoordinateEquiv_axis
