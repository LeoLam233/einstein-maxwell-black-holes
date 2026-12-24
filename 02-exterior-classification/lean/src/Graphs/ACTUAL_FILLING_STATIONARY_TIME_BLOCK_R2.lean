import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_PRESSURE_TRANSPORT_R3

/-! Time-preserving stationary rechart: the original spatial
cotangent slope and raised flux all come from the same full
four-dimensional Jacobian. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped BigOperators
noncomputable section

def actualFillingStationaryBlock (J : Matrix Ix3 Ix3 ℝ) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>Fin.cases (Fin.cases 1 (fun _=>0) j) (fun k=>Fin.cases 0 (J k) j) i

theorem actualFilling_stationary_block_determinant (J : Matrix Ix3 Ix3 ℝ) :
    (actualFillingStationaryBlock J).det=J.det := by
  let A := actualFillingStationaryBlock J
  change A.det=J.det
  have Z (j : Ix3) : A 0 j.succ=0 := rfl
  have W : A 0 0=1 := rfl
  have S : A.submatrix Fin.succ Fin.succ=J := rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [Z,W,S]

theorem actualFilling_stationary_block_same_spatial_raise
    (J : Matrix Ix3 Ix3 ℝ) (a : Ix4→ℝ) (i : Ix3) :
    (actualFillingStationaryBlock J).mulVec a i.succ=J.mulVec (fun j=>a j.succ) i := by
  change (∑ j : Ix4,actualFillingStationaryBlock J i.succ j*a j)=∑ j : Ix3,J i j*a j.succ
  rw [Fin.sum_univ_succ]
  simp [actualFillingStationaryBlock]

theorem actualFilling_stationary_block_conormal_pull_same
    (J : Matrix Ix3 Ix3 ℝ) (p : Ix3→ℝ) :
    (actualFillingStationaryBlock J).transpose.mulVec (actualFillingTimeGraphConormal p)=
      actualFillingTimeGraphConormal (J.transpose.mulVec p) := by
  funext i
  refine Fin.cases ?_ (fun k=>?_) i
  · change (∑ j : Ix4,actualFillingStationaryBlock J j 0*actualFillingTimeGraphConormal p j)=1
    rw [Fin.sum_univ_succ]
    simp [actualFillingStationaryBlock,actualFillingTimeGraphConormal]
  · change (∑ j : Ix4,actualFillingStationaryBlock J j k.succ*actualFillingTimeGraphConormal p j)=
      -(∑ j : Ix3,J j k*p j)
    rw [Fin.sum_univ_succ]
    simp [actualFillingStationaryBlock,actualFillingTimeGraphConormal,Finset.sum_neg_distrib]

theorem actualFilling_stationary_block_product
    (J K : Matrix Ix3 Ix3 ℝ) :
    actualFillingStationaryBlock J*actualFillingStationaryBlock K=actualFillingStationaryBlock (J*K) := by
  ext i j
  change (∑ l : Ix4,actualFillingStationaryBlock J i l*actualFillingStationaryBlock K l j)=
    actualFillingStationaryBlock (J*K) i j
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [actualFillingStationaryBlock,Matrix.mul_apply]

theorem actualFilling_stationary_block_one :
    actualFillingStationaryBlock (1 : Matrix Ix3 Ix3 ℝ)=1 := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [actualFillingStationaryBlock,Matrix.one_apply]
  exact (Fin.succ_ne_zero b).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_stationary_block_determinant
#print axioms EMClassification.Tod4.actualFilling_stationary_block_same_spatial_raise
#print axioms EMClassification.Tod4.actualFilling_stationary_block_conormal_pull_same
#print axioms EMClassification.Tod4.actualFilling_stationary_block_product
#print axioms EMClassification.Tod4.actualFilling_stationary_block_one
