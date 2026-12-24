import C30RTod5SameDoubleNativeLorentzR2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix ContinuousLinearMap
open Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section

variable {B I : Type*} [TopologicalSpace B] {d : B→ℝ}

def ActualPhysicalDoubleChartCover.trueTransition (C : ActualPhysicalDoubleChartCover d I SpaceModel)
    (i j : I) : SpaceModel→SpaceModel := C.chart j ∘ (C.chart i).symm

def ActualPhysicalDoubleChartCover.trueTransitionDomain (C : ActualPhysicalDoubleChartCover d I SpaceModel)
    (i j : I) : Set SpaceModel := ((C.chart i).symm.trans (C.chart j)).source

theorem ActualPhysicalDoubleChartCover.true_transition_domain_open
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i j : I) :
    IsOpen (C.trueTransitionDomain i j) := ((C.chart i).symm.trans (C.chart j)).open_source

theorem ActualPhysicalDoubleChartCover.true_transition_smooth
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i j : I) :
    ContDiffOn ℝ ∞ (C.trueTransition i j) (C.trueTransitionDomain i j) :=
  C.transition i j

theorem ActualPhysicalDoubleChartCover.true_transition_reads_the_same_point
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i j : I)
    (p : ActualFillingDouble d) (pi : p∈(C.chart i).source) (pj : p∈(C.chart j).source) :
    C.chart i p∈C.trueTransitionDomain i j ∧
      C.trueTransition i j (C.chart i p)=C.chart j p := by
  refine ⟨?_,?_⟩
  · change C.chart i p∈((C.chart i).symm.trans (C.chart j)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(C.chart i).map_source pi,?_⟩
    change (C.chart i).symm (C.chart i p)∈(C.chart j).source
    rwa [(C.chart i).left_inv pi]
  · change C.chart j ((C.chart i).symm (C.chart i p))=C.chart j p
    rw [(C.chart i).left_inv pi]

theorem ActualPhysicalDoubleChartCover.true_transition_derivative_composition
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i j k : I)
    (p : ActualFillingDouble d) (pi : p∈(C.chart i).source)
    (pj : p∈(C.chart j).source) (pk : p∈(C.chart k).source) :
    fderiv ℝ (C.trueTransition i k) (C.chart i p)=
      (fderiv ℝ (C.trueTransition j k) (C.chart j p)).comp
        (fderiv ℝ (C.trueTransition i j) (C.chart i p)) := by
  obtain ⟨sij,eij⟩ := C.true_transition_reads_the_same_point i j p pi pj
  obtain ⟨sjk,_⟩ := C.true_transition_reads_the_same_point j k p pj pk
  let x := C.chart i p
  have ij := ((C.true_transition_smooth i j).contDiffAt
    ((C.true_transition_domain_open i j).mem_nhds sij)).differentiableAt (by simp)
  have jk := ((C.true_transition_smooth j k).contDiffAt
    ((C.true_transition_domain_open j k).mem_nhds sjk)).differentiableAt (by simp)
  have jk' : DifferentiableAt ℝ (C.trueTransition j k) (C.trueTransition i j x) := by
    change DifferentiableAt ℝ (C.trueTransition j k) (C.trueTransition i j (C.chart i p))
    rwa [eij]
  have h : C.trueTransition i k=ᶠ[𝓝 x] (C.trueTransition j k)∘(C.trueTransition i j) := by
    filter_upwards [(C.true_transition_domain_open i j).mem_nhds sij] with y Y
    have Y' : y∈(C.chart i).target ∧ (C.chart i).symm y∈(C.chart j).source := Y
    change C.chart k ((C.chart i).symm y)=
      C.chart k ((C.chart j).symm (C.chart j ((C.chart i).symm y)))
    rw [(C.chart j).left_inv Y'.2]
  rw [h.fderiv_eq,(jk'.hasFDerivAt.comp x ij.hasFDerivAt).fderiv,eij]

theorem ActualPhysicalDoubleChartCover.true_transition_derivative_identity
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i : I)
    (p : ActualFillingDouble d) (pi : p∈(C.chart i).source) :
    fderiv ℝ (C.trueTransition i i) (C.chart i p)=ContinuousLinearMap.id ℝ SpaceModel := by
  have e : C.trueTransition i i=ᶠ[𝓝 (C.chart i p)] id := by
    filter_upwards [(C.chart i).open_target.mem_nhds ((C.chart i).map_source pi)] with y Y
    exact (C.chart i).right_inv Y
  rw [e.fderiv_eq,(hasFDerivAt_id _).fderiv]

private theorem c30rTod5_exact_native_transfer_matrix_composition (A B : SpaceModel→L[ℝ]SpaceModel) :
    actualSpatialTransferMatrix (A.comp B)=actualSpatialTransferMatrix A*actualSpatialTransferMatrix B := by
  ext i j
  rw [actual_spatial_transfer_axis,ContinuousLinearMap.comp_apply,Matrix.mul_apply]
  simpa only [Matrix.mulVec,dotProduct,actual_spatial_transfer_axis] using
    (congrFun (actual_spatial_transfer_vector A (B (endUnitAxis j))) i).symm

private theorem c30rTod5_exact_native_transfer_matrix_identity :
    actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
  ext i j
  rw [actual_spatial_transfer_axis,ContinuousLinearMap.id_apply]
  change (if j=i then (1:ℝ) else 0)=_
  simp [Matrix.one_apply,eq_comm]

/-- The original signed smooth double automatically pays the exact
physical stationary four-column cocycle and inverse in each overlap.
These are the Jacobians of the actual open charts; no atlas gluing map
or arbitrarily invertible matrix is supplied by the consumer. -/
theorem ActualPhysicalDoubleChartCover.true_stationary_overlap_blocks
    (C : ActualPhysicalDoubleChartCover d I SpaceModel) (i j k : I)
    (p : ActualFillingDouble d) (pi : p∈(C.chart i).source)
    (pj : p∈(C.chart j).source) (pk : p∈(C.chart k).source) :
    let A (i j : I) := actualFillingStationaryBlock
      (actualSpatialJacobian (C.trueTransition i j) (C.chart i p))
    (A i k=A j k*A i j) ∧
      A j i*A i j=1 ∧ A i j*A j i=1 ∧ IsUnit (A i j).det := by
  intro A
  have compose (i j k : I) (pi : p∈(C.chart i).source)
      (pj : p∈(C.chart j).source) (pk : p∈(C.chart k).source) :
      A i k=A j k*A i j := by
    simp only [A,actualFilling_stationary_block_product,actualSpatialJacobian,
      C.true_transition_derivative_composition i j k p pi pj pk,c30rTod5_exact_native_transfer_matrix_composition]
  have identity (i : I) (pi : p∈(C.chart i).source) : A i i=1 := by
    simp only [A,actualSpatialJacobian,C.true_transition_derivative_identity i p pi,
      c30rTod5_exact_native_transfer_matrix_identity,actualFilling_stationary_block_one]
  have left : A j i*A i j=1 := (compose i j i pi pj pi).symm.trans (identity i pi)
  have right : A i j*A j i=1 := (compose j i j pj pi pj).symm.trans (identity j pj)
  have detL := congrArg Matrix.det left
  rw [Matrix.det_mul,Matrix.det_one] at detL
  exact ⟨compose i j k pi pj pk,left,right,isUnit_iff_ne_zero.mpr (by
    intro f; rw [f,mul_zero] at detL; exact zero_ne_one detL)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualPhysicalDoubleChartCover.true_stationary_overlap_blocks
