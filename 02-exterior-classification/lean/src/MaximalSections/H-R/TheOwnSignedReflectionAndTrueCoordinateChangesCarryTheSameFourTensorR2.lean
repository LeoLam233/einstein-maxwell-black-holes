import C30RTod5TheTrueSignedReflectionInTheRepackedPhysicalFillingWritesItsOwnDerivativeR2
import C30RTod5GenuineSameFillingOnClosedParametersR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {B I J : Type*} [TopologicalSpace B] {d : B→ℝ}
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel}
variable {η : ActualFillingDouble d→ActualFillingDouble d}

theorem c30rTod5_true_transfer_of_a_composite
    (A D : SpaceModel→L[ℝ]SpaceModel) :
    actualSpatialTransferMatrix (A.comp D)=actualSpatialTransferMatrix A*actualSpatialTransferMatrix D := by
  ext i j
  rw [actual_spatial_transfer_axis,ContinuousLinearMap.comp_apply,Matrix.mul_apply]
  simpa only [Matrix.mulVec,dotProduct,actual_spatial_transfer_axis] using
    (congrFun (actual_spatial_transfer_vector A (D (endUnitAxis j))) i).symm

theorem c30rTod5_true_transfer_identity :
    actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=(1 : Matrix Ix3 Ix3 ℝ) := by
  ext i j
  rw [actual_spatial_transfer_axis,ContinuousLinearMap.id_apply]
  change (if j=i then (1:ℝ) else 0)=_
  simp [Matrix.one_apply,eq_comm]

theorem c30rTod5_actual_frame_transfer_has_nonzero_determinant (L : SpaceModel≃L[ℝ]SpaceModel) :
    (actualSpatialTransferMatrix L.toContinuousLinearMap).det≠0 := by
  have id : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
      ContinuousLinearMap.id ℝ SpaceModel := by
    apply ContinuousLinearMap.ext
    intro y
    exact L.symm_apply_apply y
  have A := congrArg actualSpatialTransferMatrix id
  rw [c30rTod5_true_transfer_of_a_composite,c30rTod5_true_transfer_identity] at A
  have D := congrArg Matrix.det A
  rw [Matrix.det_mul,Matrix.det_one] at D
  intro zero
  rw [zero,mul_zero] at D
  exact zero_ne_one D

namespace C30RTod5NativeReflectionReads

def physicalBlock (R : C30RTod5NativeReflectionReads C η) (i : I) : Matrix Ix4 Ix4 ℝ :=
  actualFillingStationaryBlock (actualSpatialTransferMatrix (R.frame i).toContinuousLinearMap)

/-- The same reflected physical event read in two charts gives one
actual differential square, with the time column fixed. Thus a
tensor congruence can be certified in the room in which the raw,
switch, or cap tensor was constructed. -/
theorem true_reflected_transition_square
    (R : C30RTod5NativeReflectionReads C η) (i j : I) (x : ActualFillingDouble d)
    (X : x∈(C.chart i).source) (Y : x∈(C.chart j).source) :
    let A := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) (C.chart i x))
    let B := actualFillingStationaryBlock
      (actualSpatialJacobian (C.trueTransition (R.other i) (R.other j)) (C.chart (R.other i) (η x)))
    B*R.physicalBlock i=R.physicalBlock j*A := by
  intro A B
  let T := C.trueTransition i j
  let V := C.trueTransition (R.other i) (R.other j)
  let p := C.chart i x
  obtain ⟨Tdom,Tx⟩ := C.true_transition_reads_the_same_point i j x X Y
  obtain ⟨iη,ix⟩ := R.reader i x X
  obtain ⟨jη,_⟩ := R.reader j x Y
  obtain ⟨Vdom,_⟩ := C.true_transition_reads_the_same_point (R.other i) (R.other j) (η x) iη jη
  have Td : DifferentiableAt ℝ T p :=
    ((C.true_transition_smooth i j).contDiffAt ((C.true_transition_domain_open i j).mem_nhds Tdom)).differentiableAt (by simp)
  have Vd : DifferentiableAt ℝ V (R.frame i p) := by
    rw [←ix]
    exact ((C.true_transition_smooth (R.other i) (R.other j)).contDiffAt
      ((C.true_transition_domain_open (R.other i) (R.other j)).mem_nhds Vdom)).differentiableAt (by simp)
  have same : V∘(R.frame i)=ᶠ[𝓝 p] (R.frame j)∘T := by
    filter_upwards [(C.true_transition_domain_open i j).mem_nhds Tdom] with y U
    have K : y∈(C.chart i).target ∧ (C.chart i).symm y∈(C.chart j).source := U
    let z := (C.chart i).symm y
    have Q : z∈(C.chart i).source := (C.chart i).map_target K.1
    have J : z∈(C.chart j).source := K.2
    obtain ⟨zi,eqi⟩ := R.reader i z Q
    have yEq : C.chart i z=y := (C.chart i).right_inv K.1
    change V (R.frame i y)=R.frame j (C.chart j z)
    rw [←yEq,←eqi]
    change C.chart (R.other j) ((C.chart (R.other i)).symm (C.chart (R.other i) (η z)))=
      R.frame j (C.chart j z)
    rw [(C.chart (R.other i)).left_inv zi]
    exact (R.reader j z J).2
  have L := (Vd.hasFDerivAt.comp p (R.frame i).toContinuousLinearMap.hasFDerivAt).fderiv
  have R' := ((R.frame j).toContinuousLinearMap.hasFDerivAt.comp p Td.hasFDerivAt).fderiv
  have E := L.symm.trans (same.fderiv_eq.trans R')
  rw [←ix] at E
  have D := congrArg actualSpatialTransferMatrix E
  simp only [c30rTod5_true_transfer_of_a_composite] at D
  change (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ V (C.chart (R.other i) (η x))))) *
      R.physicalBlock i=R.physicalBlock j*(actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ T p)))
  unfold physicalBlock
  rw [actualFilling_stationary_block_product,actualFilling_stationary_block_product,D]

/-- It suffices that at a given point one actual chart (for example a
piece's own physical home) verifies the full reflection of the
metric at that point. This is then the same original tensor in every
other native chart of the same double, including all selected
centered charts. -/
theorem physical_reflection_congruence_on_every_chart
    {S : Set ℝ} (R : C30RTod5NativeReflectionReads C η)
    (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (s : ℝ) (hs : s∈S) (x : ActualFillingDouble d)
    (one : ∃ j,x∈(C.chart j).source ∧
      W.actualTensor s j (C.chart j x)=
        (R.physicalBlock j).transpose*W.actualTensor s (R.other j) (C.chart (R.other j) (η x))*R.physicalBlock j)
    (i : I) (X : x∈(C.chart i).source) :
    W.actualTensor s i (C.chart i x)=
      (R.physicalBlock i).transpose*W.actualTensor s (R.other i) (C.chart (R.other i) (η x))*R.physicalBlock i := by
  obtain ⟨j,J,E⟩ := one
  let A := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) (C.chart i x))
  let B := actualFillingStationaryBlock
    (actualSpatialJacobian (C.trueTransition (R.other i) (R.other j)) (C.chart (R.other i) (η x)))
  let G := W.actualTensor s (R.other j) (C.chart (R.other j) (η x))
  have Xη := (R.reader i x X).1
  have Jη := (R.reader j x J).1
  have a : W.actualTensor s i (C.chart i x)=A.transpose*W.actualTensor s j (C.chart j x)*A :=
    W.glued_covariance hs i j x ⟨X,J⟩
  have b : W.actualTensor s (R.other i) (C.chart (R.other i) (η x))=B.transpose*G*B :=
    W.glued_covariance hs (R.other i) (R.other j) (η x) ⟨Xη,Jη⟩
  have Q : B*R.physicalBlock i=R.physicalBlock j*A := R.true_reflected_transition_square i j x X J
  rw [a,E,b]
  change A.transpose*((R.physicalBlock j).transpose*G*R.physicalBlock j)*A=
    (R.physicalBlock i).transpose*(B.transpose*G*B)*R.physicalBlock i
  calc
    _ = (R.physicalBlock j*A).transpose*G*(R.physicalBlock j*A) := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = (B*R.physicalBlock i).transpose*G*(B*R.physicalBlock i) := by rw [Q]
    _ = _ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]

end C30RTod5NativeReflectionReads

#print axioms C30RTod5NativeReflectionReads.true_reflected_transition_square
#print axioms C30RTod5NativeReflectionReads.physical_reflection_congruence_on_every_chart
end
end EMClassification.Tod4
