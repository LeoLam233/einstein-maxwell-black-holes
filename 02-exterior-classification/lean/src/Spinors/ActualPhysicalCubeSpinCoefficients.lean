import integration_tod3.SpinActualNativeDiracSameCube

/-! The coefficients of the existing four-real chart regularity
proof are produced from the very same smooth extended positive h:
invertible physical frame, actual lower spin connection and actual
volume density. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualPhysicalCubeSpinDensity (h : SpatialCov2) (y : CubePoint) : ℝ :=
  actualHorizontalChartDensity h (actualSpaceCubeCL.symm y)

theorem actual_native_spin_rows_linearly_independent
    (h : SpinRealMatrix) (sym : ∀ i j,h i j=h j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    LinearIndependent ℝ (fun i : Fin 3=>fun j=>actualSpinFrame h i j) := by
  let F := actualSpinFrame h
  let P := actualSpinCoframe h
  have inv := (actual_spin_coframe_dual_exact h sym pos).2
  have t : P.transpose*F.transpose=1 := by
    have H := congrArg Matrix.transpose inv
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using H
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have y : F.transpose.mulVec c=0 := by
    funext j
    have E := congrFun hc j
    change (∑ i,c i • F i) j=0 at E
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm,Pi.zero_apply] using E
  have k := congrArg (fun w=>P.transpose.mulVec w) y
  rw [Matrix.mulVec_mulVec,t,Matrix.one_mulVec,Matrix.mulVec_zero] at k
  intro i
  exact congrFun k i

theorem actual_physical_cube_spin_coefficients
    (h : SpatialCov2) (H : ∀ i j,ContDiff ℝ ∞ (fun y=>h y i j))
    (sym : ∀ y i j,h y i j=h y j i)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v) :
    (∀ i j,ContDiff ℝ ∞ (fun y=>actualPhysicalCubeSpinRows h i y j)) ∧
    (∀ a b,ContDiff ℝ ∞ (fun y=>actualPhysicalCubeSpinLower h y a b)) ∧
    (ContDiff ℝ ∞ (actualPhysicalCubeSpinDensity h)) ∧
    (∀ y,0<actualPhysicalCubeSpinDensity h y) ∧
    ∀ y,LinearIndependent ℝ (fun i=>actualPhysicalCubeSpinRows h i y) := by
  let L := actualSpaceCubeCL.symm
  have Hc (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) univ := (H i j).contDiffOn
  have s (y : SpaceModel) (_ : y∈(univ : Set SpaceModel)) := sym y
  have p (y : SpaceModel) (_ : y∈(univ : Set SpaceModel)) := pos y
  obtain ⟨_,Fr⟩ := actual_native_spin_frames_smooth univ h Hc s p
  have r (i j : Ix3) : ContDiff ℝ ∞ (fun y=>actualPhysicalCubeSpinRows h i y j) :=
    (contDiffOn_univ.mp (Fr i j)).comp L.contDiff
  have gc (i j : Ix3) :
      ContDiff ℝ ∞ (fun y=>actualNativeSpinFrameGamma h (L y) i j) :=
    (contDiffOn_univ.mp (actual_native_spin_coefficient_smooth univ isOpen_univ h Hc s p i j)).comp L.contDiff
  have d (y : SpaceModel) : 0<(h y).det := by
    obtain ⟨g,e⟩ := actual_spin_coframe_gram_positive (h y) (sym y) (pos y)
    rw [←g,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos e e
  have ρ : ContDiff ℝ ∞ (actualHorizontalChartDensity h) :=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ h Hc)).sqrt (fun y=>(d y).ne')
  refine ⟨r,?_,ρ.comp L.contDiff,(fun y=>Real.sqrt_pos.2 (d (L y))),?_⟩
  · intro a b
    simp only [actualPhysicalCubeSpinLower,actualSpinMatrixCompose,Finset.sum_apply]
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact (actualFrameDiracMatrix_smooth _ r i a j).mul
      (actual_spin_rotation_matrix_smooth (fun y=>actualNativeSpinFrameGamma h (L y) i) (gc i) j b)
  · intro y
    exact actual_native_spin_rows_linearly_independent (h (L y)) (sym (L y)) (pos (L y))

#print axioms actual_native_spin_rows_linearly_independent
#print axioms actual_physical_cube_spin_coefficients
end
end EMClassification.Tod3.SpinClifford
