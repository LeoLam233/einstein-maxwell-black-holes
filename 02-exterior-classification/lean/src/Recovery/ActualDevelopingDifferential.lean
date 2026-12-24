import integration_tod3.RecoveryActualParallelCoframeClosed
import integration_tod3.SpinActualSpatialVolumeOverlap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Assemble three genuine scalar primitives of the physical coframe
into one actual Euclidean map. Its Frechet derivative is an exact
local isometry for the same metric. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeDevelopingVector {E : Type*} (f : Ix3→E→ℝ) (x : E) : SpaceModel :=
  ∑ a : Ix3,f a x • endUnitAxis a
 
def actualNativeCoframeVector (B : SpinRealMatrix) : SpaceModel→L[ℝ]SpaceModel :=
  ∑ a : Ix3,(actualNativeSpatialRow B a).smulRight (endUnitAxis a)

theorem actual_native_developing_vector_component {E : Type*} (f : Ix3→E→ℝ) (x : E) (a : Ix3) :
    actualNativeDevelopingVector f x a=f a x := by
  let w : SpaceModel := WithLp.toLp 2 (fun a : Ix3=>f a x)
  change (∑ i : Ix3,w i • endUnitAxis i) a=w a
  rw [sum_smul_endUnitAxis]
 
theorem actual_native_coframe_vector_component (B : SpinRealMatrix) (v : SpaceModel) (a : Ix3) :
    actualNativeCoframeVector B v a=actualNativeSpatialRow B a v := by
  change actualNativeDevelopingVector (fun i : Ix3=>actualNativeSpatialRow B i) v a=_
  exact actual_native_developing_vector_component _ _ _

theorem actual_native_coframe_vector_writes_matrix (B : SpinRealMatrix) :
    actualSpatialTransferMatrix (actualNativeCoframeVector B)=B := by
  ext i j
  rw [actual_spatial_transfer_axis,actual_native_coframe_vector_component,actual_native_spatial_row_axis]

theorem actual_native_developing_map_has_exact_derivative (f : Ix3→SpaceModel→ℝ)
    (x : SpaceModel) (B : SpinRealMatrix)
    (H : ∀ a,HasFDerivAt (f a) (actualNativeSpatialRow B a) x) :
    HasFDerivAt (actualNativeDevelopingVector f) (actualNativeCoframeVector B) x :=
  HasFDerivAt.fun_sum (fun a (_ : a∈Finset.univ)=>(H a).smul_const (endUnitAxis a))

theorem actual_native_developing_coframe_local_isometry (B h : SpinRealMatrix)
    (G : B.transpose*B=h) (v w : SpaceModel) :
    endMatrixPair (1:SpinRealMatrix) (actualNativeCoframeVector B v) (actualNativeCoframeVector B w)=
      endMatrixPair h v w := by
  let L := actualNativeCoframeVector B
  have E (q : SpaceModel) (j : Ix3) :
      L q j=(B.mulVec (fun i=>q i)) j := by
    have W := congrFun (actual_spatial_transfer_vector L q) j
    rw [actual_native_coframe_vector_writes_matrix] at W
    exact W.symm
  have V : (fun i=>L v i)=B.mulVec (fun i=>v i) := funext (E v)
  have W : (fun i=>L w i)=B.mulVec (fun i=>w i) := funext (E w)
  have read (g : SpinRealMatrix) (v w : SpaceModel) :
      endMatrixPair g v w=dotProduct (fun i=>v i) (g.mulVec (fun i=>w i)) := by
    unfold endMatrixPair Matrix.mulVec
    simp only [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _=>by ring)
  rw [read,read,Matrix.one_mulVec]
  change dotProduct (fun i=>L v i) (fun i=>L w i)=_
  rw [V,W,←G,←Matrix.mulVec_mulVec]
  let Z := B.mulVec (fun i=>w i)
  change dotProduct (B.mulVec (fun i=>v i)) Z=dotProduct (fun i=>v i) (B.transpose.mulVec Z)
  simp only [dotProduct,Matrix.mulVec,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_native_developing_coframe_bijective (B : SpinRealMatrix)
    (U : IsUnit B.det) : Function.Bijective (actualNativeCoframeVector B) := by
  let L := actualNativeCoframeVector B
  have H : Function.Injective L := by
    intro v w e
    have s (q : SpaceModel) : B.mulVec (fun i=>q i)=fun i=>L q i := by
      rw [←actual_native_coframe_vector_writes_matrix B]
      exact actual_spatial_transfer_vector L q
    have X : B.mulVec (fun i=>v i)=B.mulVec (fun i=>w i) := by rw [s v,s w,e]
    have Y := congrArg (fun q=>B⁻¹.mulVec q) X
    simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ U,Matrix.one_mulVec] at Y
    exact PiLp.ext (fun i=>congrFun Y i)
  exact ⟨H,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=L.toLinearMap) rfl).mp H⟩

theorem actual_native_developing_local_inverse
    (F : SpaceModel→SpaceModel) (x : SpaceModel) (B : SpinRealMatrix)
    (H : HasFDerivAt F (actualNativeCoframeVector B) x) (C : ContDiffAt ℝ ∞ F x)
    (U : IsUnit B.det) :
    ∃ K : OpenPartialHomeomorph SpaceModel SpaceModel,
      x ∈ K.source ∧ F x ∈ K.target ∧ (K : SpaceModel→SpaceModel)=F ∧
        ContDiffAt ℝ ∞ K.symm (F x) := by
  let L : SpaceModel≃L[ℝ]SpaceModel :=
    (LinearEquiv.ofBijective (actualNativeCoframeVector B).toLinearMap
      (actual_native_developing_coframe_bijective B U)).toContinuousLinearEquiv
  have D : HasFDerivAt F L.toContinuousLinearMap x := H
  exact ⟨C.toOpenPartialHomeomorph F D (by simp),C.mem_toOpenPartialHomeomorph_source D (by simp),
    C.image_mem_toOpenPartialHomeomorph_target D (by simp),rfl,C.to_localInverse D (by simp)⟩

#print axioms actual_native_coframe_vector_writes_matrix
#print axioms actual_native_developing_map_has_exact_derivative
#print axioms actual_native_developing_coframe_local_isometry
#print axioms actual_native_developing_local_inverse
end
end EMClassification.Tod3.SpinClifford
