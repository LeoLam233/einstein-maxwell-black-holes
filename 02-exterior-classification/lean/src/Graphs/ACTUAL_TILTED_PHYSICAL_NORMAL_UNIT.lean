import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! Lower the actual physical graph normal in the very same
metric. The normalized one-form is the original dτ-du;
this is useful after changing to a timelike tilt of the
written chart even if T is tangent to the limit graph. -/
namespace EMClassification.Tod4
open Set Function Matrix
open scoped BigOperators
noncomputable section

theorem actualGraph_written_same_physical_normal_lowering
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (S : (G x).transpose=G x) (D : IsUnit (G x).det) (v : SpaceTimeModel) :
    let a := actualFillingTimeGraphConormal (p x)
    let N := stationaryGraphNormalCoord G p x
    chartB G x N v= -(∑ j : Ix4,a j*v j)/Real.sqrt (stationaryGraphPressure G p x) := by
  intro a N
  let s := -(Real.sqrt (stationaryGraphPressure G p x))⁻¹
  let Q := (G x)⁻¹
  have B : (fun i=>N i)=s • Q.mulVec a := by
    funext i
    rw [actualFilling_true_normal_same_full_conormal_raised]
    change -(Q.mulVec a i)/Real.sqrt (stationaryGraphPressure G p x)=s*(Q.mulVec a i)
    unfold s
    ring
  have Dv : (G x).mulVec (fun i=>N i)=s • a := by
    rw [B,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    change s • (((G x)*(G x)⁻¹).mulVec a)=_
    rw [Matrix.mul_nonsing_inv _ D,Matrix.one_mulVec]
  have read (i j : Ix4) : G x i j=G x j i :=
    (congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) S).symm
  have E : chartB G x N v=∑ j : Ix4,((G x).mulVec (fun i=>N i)) j*v j := by
    rw [chartB_eval,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [read i j]
    ring
  rw [E,Dv]
  change (∑ j : Ix4,s*a j*v j)=_
  simp_rw [mul_assoc s]
  rw [←Finset.mul_sum]
  unfold s
  ring

theorem actualGraph_written_same_physical_normal_is_unit
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (S : (G x).transpose=G x) (D : IsUnit (G x).det)
    (Q : ((G x)⁻¹).transpose=(G x)⁻¹)
    (h : 0<stationaryGraphPressure G p x) :
    chartB G x (stationaryGraphNormalCoord G p x) (stationaryGraphNormalCoord G p x)= -1 := by
  let a := actualFillingTimeGraphConormal (p x)
  let P := stationaryGraphPressure G p x
  let r := Real.sqrt P
  let N := stationaryGraphNormalCoord G p x
  have r₀ : r≠0 := (Real.sqrt_pos.mpr h).ne'
  have rr : r^2=P := Real.sq_sqrt h.le
  change chartB G x N N=_
  rw [actualGraph_written_same_physical_normal_lowering G p x S D N]
  change -(∑ j : Ix4,a j*N j)/r=_
  have R : (∑ j : Ix4,a j*N j)= P/r := by
    have Z : (∑ j : Ix4,a j*N j)= -(a ⬝ᵥ ((G x)⁻¹).mulVec a)/r := by
      rw [dotProduct,←Finset.sum_neg_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [actualFilling_true_normal_same_full_conormal_raised]
      change a j*(-(((G x)⁻¹).mulVec a j)/r)= -(a j*(((G x)⁻¹).mulVec a j))/r
      ring
    exact Z.trans (congrArg (fun y : ℝ=>y/r)
      (actualFilling_true_pressure_same_full_conormal_quadratic G p x Q).symm)
  rw [R,←rr]
  field_simp [r₀]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_written_same_physical_normal_lowering
#print axioms EMClassification.Tod4.actualGraph_written_same_physical_normal_is_unit
