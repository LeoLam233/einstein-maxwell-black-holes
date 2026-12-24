import integration_tod3.SpinActualCoordinateSpinCurvature
import integration_tod3.SpinActualNativeGreenSmooth

/-! The operator of the original physical Green argument is exactly
the four-real scalar-principal operator used in the compact chart
regularity proof. This sends the same lower frame-connection matrix
through the measure-preserving affine axis map. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinWeak SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

def actualPhysicalCubeSpinRows (h : SpatialCov2) (i : Ix3) (y : CubePoint) : Tangent :=
  actualNativeSpinFrameRow h (actualSpaceCubeCL.symm y) i

def actualSpinMatrixCompose (P Q : SpinMat) : SpinMat :=
  fun a b=>∑ k : Fin 2,P a k*Q k b

def actualPhysicalCubeSpinLower (h : SpatialCov2) (y : CubePoint) : SpinMat :=
  ∑ i : Ix3,actualSpinMatrixCompose (spinMatOfCovector (actualPhysicalCubeSpinRows h i y))
    (actualSpinRotationMatrix (actualNativeSpinFrameGamma h (actualSpaceCubeCL.symm y) i))

theorem actual_spinMatrixApply_compose (P Q : SpinMat) (z : Spin) :
    spinMatrixApply (actualSpinMatrixCompose P Q) z=spinMatrixApply P (spinMatrixApply Q z) := by
  funext a
  simp only [actualSpinMatrixCompose,spinMatrixApply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem actual_native_spin_partial_in_physical_cube
    (z : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    writtenSpinPartial i (fun y=>z (actualSpaceCubeCL.symm y)) (actualSpaceCubeCL x)=
      actualNativeSpinPartial i z x := by
  let L := actualSpaceCubeCL
  funext a
  have H : HasFDerivAt (fun y=>z y a) (fderiv ℝ (fun y=>z y a) x) (L.symm (L x)) := by
    simpa only [L.symm_apply_apply] using (hz a).hasFDerivAt
  have P := H.comp (L x) L.symm.hasFDerivAt
  change HasFDerivAt (fun y=>z (L.symm y) a)
    ((fderiv ℝ (fun y=>z y a) x).comp L.symm.toContinuousLinearMap) (L x) at P
  change fderiv ℝ (fun y=>z (L.symm y) a) (L x) (cubeCoordinate i)=_
  rw [P.fderiv,ContinuousLinearMap.comp_apply,←actual_native_axis_maps_to_spin_axis]
  change fderiv ℝ (fun y=>z y a) x (L.symm (L (endUnitAxis i)))=_
  rw [L.symm_apply_apply]
  rfl

theorem actual_native_Dirac_same_regularization_operator
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    writtenSpinDirac (actualFrameDiracMatrix (actualPhysicalCubeSpinRows h))
      (actualPhysicalCubeSpinLower h) (fun y=>z (actualSpaceCubeCL.symm y)) (actualSpaceCubeCL x)=
      actualNativeCovariantDirac h z x := by
  have V (i : Ix3) : actualPhysicalCubeSpinRows h i (actualSpaceCubeCL x)=
      actualNativeSpinFrameRow h x i := by unfold actualPhysicalCubeSpinRows; rw [actualSpaceCubeCL.symm_apply_apply]
  have D (i : Ix3) := actual_native_spin_partial_in_physical_cube z x i hz
  unfold writtenSpinDirac actualNativeCovariantDirac actualCovariantDiracJet
  simp only [D,actualFrameDiracMatrix,actualPhysicalCubeSpinLower,spinMatrix_sum_apply,
    spinMatOfCovector_read,V,actualSpaceCubeCL.symm_apply_apply]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let M : SpinMat := spinMatOfCovector (actualNativeSpinFrameRow h x i)
  let N : SpinMat := actualSpinRotationMatrix (actualNativeSpinFrameGamma h x i)
  let d := actualNativeSpinPartial i z x
  let a := actualNativeSpinFrameGamma h x i
  change clV (actualNativeSpinFrameRow h x i) d+spinMatrixApply (actualSpinMatrixCompose M N) (z x)=
    clV (actualNativeSpinFrameRow h x i) (d+writtenSpinConnection a (z x))
  have M₀ : spinMatrixApply M d=clV (actualNativeSpinFrameRow h x i) d :=
    spinMatOfCovector_read _ _
  have M₁ : spinMatrixApply M (d+writtenSpinConnection a (z x))=
      clV (actualNativeSpinFrameRow h x i) (d+writtenSpinConnection a (z x)) :=
    spinMatOfCovector_read _ _
  have N₀ : spinMatrixApply N (z x)=writtenSpinConnection a (z x) :=
    actual_spin_rotation_matrix_read _ _
  rw [←M₀,←M₁,actual_spinMatrixApply_compose M N,N₀,spinMatrixApply_add]

#print axioms actual_native_spin_partial_in_physical_cube
#print axioms actual_native_Dirac_same_regularization_operator
end
end EMClassification.Tod3.SpinClifford
