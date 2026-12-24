import TOD4_GRAPH_MEAN_CURVATURE_R8

/-! The original stationary graph pressure and normal/flux are
the same actual raised conormal. This form is used to compare
coordinate density, pressure and spatial flux in different
true stationary charts without losing a time slot. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped BigOperators
noncomputable section

def actualFillingTimeGraphConormal (p : Ix3→ℝ) : Ix4→ℝ :=
  Fin.cases 1 (fun i=>-p i)

theorem actualFilling_true_pressure_same_full_conormal_quadratic
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (sym : ((G x)⁻¹).transpose=(G x)⁻¹) :
    let a := actualFillingTimeGraphConormal (p x)
    stationaryGraphPressure G p x= -(a ⬝ᵥ ((G x)⁻¹).mulVec a) := by
  intro a
  let Q := (G x)⁻¹
  have S (k : Ix3) : Q k.succ 0=Q 0 k.succ :=
    congrArg (fun H : Matrix Ix4 Ix4 ℝ=>H 0 k.succ) sym
  change 0-Q 0 0+2*(∑ i : Ix3,Q 0 i.succ*p x i)-
    (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p x i*p x j)= -(a ⬝ᵥ Q.mulVec a)
  have row (i : Ix4) : Q.mulVec a i=Q i 0-(∑ j : Ix3,Q i j.succ*p x j) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    simp only [a,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,mul_one,
      mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  have R : (∑ i : Ix3,a i.succ*Q.mulVec a i.succ)=
      -(∑ i : Ix3,Q 0 i.succ*p x i)+(∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p x i*p x j) := by
    rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [row,S]
    simp only [a,actualFillingTimeGraphConormal,Fin.cases_succ]
    have M : p x i*(∑ j : Ix3,Q i.succ j.succ*p x j)=
        ∑ j : Ix3,Q i.succ j.succ*p x i*p x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [←M]
    ring
  have split : (a ⬝ᵥ Q.mulVec a)=a 0*Q.mulVec a 0+∑ i : Ix3,a i.succ*Q.mulVec a i.succ := by
    change (∑ i : Ix4,a i*Q.mulVec a i)=_
    rw [Fin.sum_univ_succ]
  rw [split,R,row]
  simp only [a,actualFillingTimeGraphConormal,Fin.cases_zero,one_mul]
  ring

theorem actualFilling_true_normal_same_full_conormal_raised
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel) (i : Ix4) :
    let a := actualFillingTimeGraphConormal (p x)
    stationaryGraphNormalCoord G p x i=
      -(((G x)⁻¹).mulVec a i)/Real.sqrt (stationaryGraphPressure G p x) := by
  intro a
  change ((∑ j : Ix3,(G x)⁻¹ i j.succ*p x j)-(G x)⁻¹ i 0)/
    Real.sqrt (stationaryGraphPressure G p x)=_
  have E : ((G x)⁻¹).mulVec a i=
      ((G x)⁻¹) i 0-(∑ j : Ix3,((G x)⁻¹) i j.succ*p x j) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    simp only [a,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,mul_one,mul_neg,
      Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [E]
  congr 1
  ring

theorem actualFilling_true_spatial_flux_same_full_conormal_raised
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel) (i : Ix3) :
    let a := actualFillingTimeGraphConormal (p x)
    stationaryGraphSpatialFlux G p x i=
      -(chartVolumeDensity G x * (((G x)⁻¹).mulVec a i.succ))/
        Real.sqrt (stationaryGraphPressure G p x) := by
  intro a
  rw [stationaryGraphSpatialFlux,actualFilling_true_normal_same_full_conormal_raised]
  change chartVolumeDensity G x*(-(((G x)⁻¹).mulVec a i.succ)/
    Real.sqrt (stationaryGraphPressure G p x))=_
  rw [←mul_div_assoc,mul_neg]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_pressure_same_full_conormal_quadratic
#print axioms EMClassification.Tod4.actualFilling_true_normal_same_full_conormal_raised
#print axioms EMClassification.Tod4.actualFilling_true_spatial_flux_same_full_conormal_raised