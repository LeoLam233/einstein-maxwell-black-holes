import integration_tod3.SpinActualNativeRiemannReceipt
import integration_tod3.SpinActualNativeDiracSameCube
import integration_tod3.SpinActualPhysicalCubeSpinCoefficients

/-! Lift the same true Riemann curvature from the actual induced h
into the two-spinor local connection. Its 01,02,12 lift is read on
the same physical coordinate axes as the actual Dirac. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function SpinCompactness SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spin_skew_bracket_coefficients (A B : SpinRealMatrix)
    (a : A.transpose+A=0) (b : B.transpose+B=0) :
    actualSpinSkewCoefficients (A*B-B*A)=
      actualRotationBracket (actualSpinSkewCoefficients A) (actualSpinSkewCoefficients B) := by
  have anti (M : SpinRealMatrix) (hs : M.transpose+M=0) (i j : Ix3) : M i j= -M j i := by
    have S := congrArg (fun P : SpinRealMatrix=>P j i) hs
    change M i j+M j i=0 at S
    linarith only [S]
  have d (M : SpinRealMatrix) (hs : M.transpose+M=0) (i : Ix3) : M i i=0 := by
    linarith only [anti M hs i i]
  funext j
  fin_cases j <;> simp [actualSpinSkewCoefficients,actualRotationBracket,Matrix.mul_apply,
    Fin.sum_univ_succ,d A a,d B b,anti A a 0 1,anti A a 1 2,
    anti B b 0 1,anti B b 1 2] <;> ring

def actualPhysicalCubeSpinGamma (h : SpatialCov2) (i : Ix3) (y : CubePoint) : Tangent :=
  actualNativeSpinFrameGamma h (actualSpaceCubeCL.symm y) i

theorem actual_physical_cube_spin_curvature_reads_real_Riemann
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (i j : Ix3) (x : SpaceModel) :
    actualWrittenRotationCurv (actualPhysicalCubeSpinGamma h) i j (actualSpaceCubeCL x)=
      actualSpinSkewCoefficients (actualSpinCoframe (h x)*actualNativeOriginalRiemannMatrix h i j x*
        actualSpinFrame (h x)) := by
  have hC (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y a b) univ := (H a b).contDiffOn
  have hS (y : SpaceModel) (_ : y∈(univ : Set SpaceModel)) := sym y
  have hP (y : SpaceModel) (_ : y∈(univ : Set SpaceModel)) := pos y
  let A := actualNativeSpinConnection h
  have as (i : Ix3) : (A i x).transpose+A i x=0 :=
    (actual_native_same_h_produces_spin_connection univ isOpen_univ h x (mem_univ x) hC hS hP i).1
  have R := actual_native_spin_frameCurvature_original_Riemann univ isOpen_univ h x
    (mem_univ x) hC hS hP i j
  rw [←R]
  have D (k l : Ix3) : actualRotationPartial k (actualPhysicalCubeSpinGamma h l) (actualSpaceCubeCL x)=
      actualSpinSkewCoefficients (actualNativeSpinPartialMatrix (A l) k x) := by
    have S (a : Ix3) : DifferentiableAt ℝ (fun y=>actualNativeSpinFrameGamma h y l a) x := by
      have C : ContDiff ℝ ∞ (fun y=>actualNativeSpinFrameGamma h y l a) :=
        contDiffOn_univ.mp (actual_native_spin_coefficient_smooth univ isOpen_univ h hC hS hP l a)
      exact C.differentiable (by simp) x
    funext a
    change chartDirectional (cubeCoordinate k)
      (fun y=>actualNativeSpinFrameGamma h (actualSpaceCubeCL.symm y) l a) (actualSpaceCubeCL x)=_
    rw [actual_native_spin_scalar_partial_transport _ _ _ (S a)]
    fin_cases a <;> rfl
  have E (k : Ix3) : actualPhysicalCubeSpinGamma h k (actualSpaceCubeCL x)=
      actualSpinSkewCoefficients (A k x) := by
    unfold actualPhysicalCubeSpinGamma actualNativeSpinFrameGamma A
    rw [actualSpaceCubeCL.symm_apply_apply]
  unfold actualWrittenRotationCurv
  rw [D,D,E,E,←actual_spin_skew_bracket_coefficients (A i x) (A j x) (as i) (as j)]
  unfold actualNativeSpinMatrixCurvature
  funext a
  fin_cases a <;> rfl

theorem actual_physical_cube_spin_curvature_lift
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : CubePoint→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a))
    (i j : Ix3) (x : SpaceModel) :
    actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) i
        (actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) j z) (actualSpaceCubeCL x)-
      actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) j
        (actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) i z) (actualSpaceCubeCL x)=
      writtenSpinConnection (actualSpinSkewCoefficients
        (actualSpinCoframe (h x)*actualNativeOriginalRiemannMatrix h i j x*
        actualSpinFrame (h x))) (z (actualSpaceCubeCL x)) := by
  have hC (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y a b) univ := (H a b).contDiffOn
  have C (i k : Ix3) : ContDiff ℝ ∞ (fun y=>actualPhysicalCubeSpinGamma h i y k) :=
    (contDiffOn_univ.mp (actual_native_spin_coefficient_smooth univ isOpen_univ h hC
      (fun y _=>sym y) (fun y _=>pos y) i k)).comp actualSpaceCubeCL.symm.contDiff
  rw [actual_same_spin_cov_curvature _ C z hz,actual_physical_cube_spin_curvature_reads_real_Riemann h H sym pos]

#print axioms actual_spin_skew_bracket_coefficients
#print axioms actual_physical_cube_spin_curvature_lift
end
end EMClassification.Tod3.SpinClifford
