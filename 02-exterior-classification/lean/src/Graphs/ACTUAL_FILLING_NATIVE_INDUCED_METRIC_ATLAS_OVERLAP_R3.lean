import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_ACTUAL_ATLAS_METRIC_R3
import TOD4_GRAPH_ACTUAL_FILLING_TRUE_SHEAR_SYMBOL_SLOTS_R2

/-! The real induced h of the stationary graph transforms by
the spatial Jacobian of the same base atlas. Its height shear
is the transpose of the ADM shift shear, so no separate
geometric identification is required. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def actualFillingHeightShear (p : Ix3→ℝ) : Matrix Ix4 Ix4 ℝ :=
  actualRankA actualFillingGraphTimeDirection (actualFillingGraphSlopeCovector p) 1

theorem actualFilling_height_shear_is_transpose_of_ADM (p : Ix3→ℝ) :
    actualFillingHeightShear p=(actualFillingADMShear p 1).transpose := by
  ext i j
  have z (i : Ix4) : actualFillingGraphTimeDirection i=actualFillingADMTimeCovector i := by
    refine Fin.cases ?_ (fun k=>?_) i
    · simp [actualFillingGraphTimeDirection,actualFillingADMTimeCovector]
    · simp [actualFillingGraphTimeDirection,actualFillingADMTimeCovector]
  have pR (j : Ix4) : actualFillingGraphSlopeCovector p j=actualFillingADMSpatialShift p j := rfl
  simp only [actualFillingHeightShear,actualFillingADMShear,actualRankA,Matrix.transpose_apply,
    Matrix.add_apply,rankTerm_slot,div_one,one_mul,z,pR]
  rw [show (1:Matrix Ix4 Ix4 ℝ) i j=(1:Matrix Ix4 Ix4 ℝ) j i from
    congrArg (fun q : Matrix Ix4 Ix4 ℝ=>q i j) Matrix.transpose_one.symm]
  ring

theorem actualFilling_stationary_block_transpose_read (J : Matrix Ix3 Ix3 ℝ) :
    (actualFillingStationaryBlock J).transpose=actualFillingStationaryBlock J.transpose := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;> rfl

theorem actualFilling_true_height_shear_overlap
    (J : Matrix Ix3 Ix3 ℝ) (G H : Matrix Ix4 Ix4 ℝ) (p q : Ix3→ℝ)
    (gR : G=(actualFillingStationaryBlock J).transpose*H*actualFillingStationaryBlock J)
    (pR : p=J.transpose.mulVec q) :
    actualFillingGraphShearedMetric G p=(actualFillingStationaryBlock J).transpose*
      actualFillingGraphShearedMetric H q*actualFillingStationaryBlock J := by
  let C := actualFillingStationaryBlock J
  let L := actualFillingHeightShear p
  let R := actualFillingHeightShear q
  have t := congrArg Matrix.transpose (actualFilling_ADM_shear_same_time_column J.transpose q (1:ℝ))
  rw [Matrix.transpose_mul,Matrix.transpose_mul,←pR,←actualFilling_stationary_block_transpose_read J,
    Matrix.transpose_transpose,←actualFilling_height_shear_is_transpose_of_ADM,
    ←actualFilling_height_shear_is_transpose_of_ADM] at t
  have E : C*L=R*C := t.symm
  change 1 • (L.transpose*G*L)=C.transpose*(1 • (R.transpose*H*R))*C
  change G=C.transpose*H*C at gR
  rw [one_smul,one_smul,gR]
  calc
    _=(C*L).transpose*H*(C*L) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _=(R*C).transpose*H*(R*C) := by rw [E]
    _=_ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]

theorem actualFilling_true_spatial_block_overlap
    (J : Matrix Ix3 Ix3 ℝ) (G : Matrix Ix4 Ix4 ℝ) :
    actualFillingAdaptedSpatialMetric ((actualFillingStationaryBlock J).transpose*G*actualFillingStationaryBlock J)=
      J.transpose*actualFillingAdaptedSpatialMetric G*J := by
  let C := actualFillingStationaryBlock J
  ext i j
  have R (j : Ix3) (k : Ix4) : ((C.transpose*G) k j.succ)=
      if k=0 then G 0 j.succ else ∑ l : Ix3,C l.succ k*G l.succ j.succ := by
    refine Fin.cases ?_ (fun l=>?_) k <;> rw [Matrix.mul_apply,Fin.sum_univ_succ] <;>
      simp [C,actualFillingStationaryBlock,Matrix.transpose_apply,Fin.succ_ne_zero]
  have S (k : Ix3) : ((C.transpose*G) i.succ k.succ)=
      (J.transpose*actualFillingAdaptedSpatialMetric G) i k := by
    rw [R k i.succ,ite_eq_right (Fin.succ_ne_zero _),Matrix.mul_apply]
    rfl
  change ((C.transpose*G)*C) i.succ j.succ=_
  rw [Matrix.mul_apply,Fin.sum_univ_succ,show C 0 j.succ=0 from rfl,mul_zero,zero_add,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [S]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_height_shear_overlap
#print axioms EMClassification.Tod4.actualFilling_true_spatial_block_overlap
