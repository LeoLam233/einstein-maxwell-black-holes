import integration_tod3.SpinActualInfinitesimalRotationLift
import integration_tod3.SpinActualDiracDensity

/-! C30R L4835–48. A literal chart covariant derivative using the
lift of the physical orthonormal connection. The curvature theorem
differentiates this operator twice on the same smooth spinor. -/
namespace EMClassification.Tod3.SpinClifford
open SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

def actualSpinRotationBasis (k : Fin 3) : SpinMat :=
  if k=0 then spinMatOfCovector ![0,0,-(1/2:ℝ)]
  else if k=1 then spinMatOfCovector ![0,(1/2:ℝ),0]
  else spinMatOfCovector ![-(1/2:ℝ),0,0]

def actualSpinRotationMatrix (a : Tangent) : SpinMat :=
  fun i j=>∑ k,(a k:ℂ)*actualSpinRotationBasis k i j

theorem actual_spin_rotation_matrix_read (a : Tangent) (q : Spin) :
    spinMatrixApply (actualSpinRotationMatrix a) q=writtenSpinConnection a q := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [spinMatrixApply,actualSpinRotationMatrix,actualSpinRotationBasis,
      writtenSpinConnection,spinMatOfCovector,Fin.sum_univ_succ] <;> spin_components

theorem actual_spin_rotation_matrix_smooth (a : CubePoint→Tangent)
    (ha : ∀ k,ContDiff ℝ ∞ (fun x=>a x k)) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x=>actualSpinRotationMatrix (a x) i j) :=
  complex_sum_smooth Finset.univ _ (fun k _=>
    (Complex.ofRealCLM.contDiff.comp (ha k)).mul contDiff_const)

def actualRotationPartial (i : Fin 3) (a : CubePoint→Tangent) (x : CubePoint) : Tangent :=
  fun k=>chartDirectional (cubeCoordinate i) (fun y=>a y k) x

theorem actual_spin_rotation_matrix_partial (a : CubePoint→Tangent)
    (ha : ∀ k,ContDiff ℝ ∞ (fun x=>a x k)) (i : Fin 3) (x : CubePoint) :
    (fun p q=>complexDir i (fun y=>actualSpinRotationMatrix (a y) p q) x)=
      actualSpinRotationMatrix (actualRotationPartial i a x) := by
  funext p q
  unfold actualSpinRotationMatrix
  have hs (k : Fin 3) : ContDiff ℝ ∞
      (fun y=> (a y k:ℂ)*actualSpinRotationBasis k p q) :=
    (Complex.ofRealCLM.contDiff.comp (ha k)).mul contDiff_const
  rw [complexDir_sum Finset.univ _ (fun k _=>hs k)]
  exact Finset.sum_congr rfl (fun k _=>
    complexDir_real_scalar_fixed (fun y=>a y k) (ha k) (actualSpinRotationBasis k p q) i x)

def actualWrittenSpinCov (a : Fin 3→CubePoint→Tangent) (i : Fin 3)
    (z : CubePoint→Spin) (x : CubePoint) : Spin :=
  writtenSpinPartial i z x+writtenSpinConnection (a i x) (z x)

def actualWrittenRotationCurv (a : Fin 3→CubePoint→Tangent) (i j : Fin 3)
    (x : CubePoint) : Tangent :=
  actualRotationPartial i (a j) x-actualRotationPartial j (a i) x+
    actualRotationBracket (a i x) (a j x)

theorem actual_spin_cov_differentiated (a : Fin 3→CubePoint→Tangent)
    (ha : ∀ i k,ContDiff ℝ ∞ (fun x=>a i x k))
    (z : CubePoint→Spin) (hz : ∀ k,ContDiff ℝ ∞ (fun x=>z x k))
    (i j : Fin 3) (x : CubePoint) :
    actualWrittenSpinCov a i (actualWrittenSpinCov a j z) x =
      (writtenSpinPartial i (writtenSpinPartial j z) x+
        writtenSpinConnection (actualRotationPartial i (a j) x) (z x)+
        writtenSpinConnection (a j x) (writtenSpinPartial i z x))+
      (writtenSpinConnection (a i x) (writtenSpinPartial j z x)+
        writtenSpinConnection (a i x) (writtenSpinConnection (a j x) (z x))) := by
  let M : CubePoint→SpinMat := fun y=>actualSpinRotationMatrix (a j y)
  have H (y : CubePoint) : spinMatrixApply (M y) (z y)=writtenSpinConnection (a j y) (z y) :=
    actual_spin_rotation_matrix_read _ _
  have D := written_spin_partial_matrix_apply M z (actual_spin_rotation_matrix_smooth _ (ha j)) hz i x
  rw [show (fun p q=>complexDir i (fun y=>M y p q) x)=
    actualSpinRotationMatrix (actualRotationPartial i (a j) x) from
      actual_spin_rotation_matrix_partial _ (ha j) i x,
    actual_spin_rotation_matrix_read,show M x=actualSpinRotationMatrix (a j x) from rfl,
    actual_spin_rotation_matrix_read] at D
  have smoothConn (k : Fin 2) : ContDiff ℝ ∞
      (fun y=>writtenSpinConnection (a j y) (z y) k) := by
    simpa only [H] using spin_mat_smooth_apply M z (actual_spin_rotation_matrix_smooth _ (ha j)) hz k
  have P : writtenSpinPartial i (actualWrittenSpinCov a j z) x =
      writtenSpinPartial i (writtenSpinPartial j z) x+
        writtenSpinPartial i (fun y=>spinMatrixApply (M y) (z y)) x := by
    funext k
    change complexDir i (fun y=>writtenSpinPartial j z y k+writtenSpinConnection (a j y) (z y) k) x=_
    have hj : ContDiff ℝ ∞ (fun y=>writtenSpinPartial j z y k) :=
      complexDir_smooth _ (hz k) j
    rw [complexDir_add i hj (smoothConn k)]
    simp only [writtenSpinPartial,Pi.add_apply,H]
  unfold actualWrittenSpinCov at P ⊢
  rw [P,D,actual_lift_add_spin]
  abel

theorem actual_same_spin_cov_curvature (a : Fin 3→CubePoint→Tangent)
    (ha : ∀ i k,ContDiff ℝ ∞ (fun x=>a i x k))
    (z : CubePoint→Spin) (hz : ∀ k,ContDiff ℝ ∞ (fun x=>z x k))
    (i j : Fin 3) (x : CubePoint) :
    actualWrittenSpinCov a i (actualWrittenSpinCov a j z) x-
      actualWrittenSpinCov a j (actualWrittenSpinCov a i z) x =
      writtenSpinConnection (actualWrittenRotationCurv a i j x) (z x) := by
  have hm : writtenSpinPartial i (writtenSpinPartial j z) x=
      writtenSpinPartial j (writtenSpinPartial i z) x := by
    funext k
    exact written_spin_mixed_symm _ x ((hz k).contDiffAt.of_le (by simp)) i j
  rw [actual_spin_cov_differentiated a ha z hz i j,
    actual_spin_cov_differentiated a ha z hz j i,hm,actualWrittenRotationCurv,
    actual_lift_add_rotation,actual_lift_sub_rotation,←actual_lift_rotation_bracket]
  abel

#print axioms actual_spin_rotation_matrix_read
#print axioms actual_spin_rotation_matrix_partial
#print axioms actual_spin_cov_differentiated
#print axioms actual_same_spin_cov_curvature
end
end EMClassification.Tod3.SpinClifford
