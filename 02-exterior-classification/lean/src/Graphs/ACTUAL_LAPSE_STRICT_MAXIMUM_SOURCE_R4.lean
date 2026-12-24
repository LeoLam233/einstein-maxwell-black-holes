import TOD4_HORIZONTAL_CONTACT_ACTUAL_PHYSICAL_WEAK_PRODUCER_R3

/-! The actual spatial Laplacian of the original lapse and of
1−N use the same intrinsic metric and the same density. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

def actualHorizontalIntrinsicLaplacian (h : SpatialCov2) (f : SpaceModel→ℝ)
    (x : SpaceModel) : ℝ :=
  actualHorizontalIntrinsicDivergence h (contactCoordinateRaised (actualHorizontalInverseMetric h) f) x

theorem actualHorizontal_intrinsic_divergence_neg
    (h : SpatialCov2) (Z : SpaceModel→Ix3→ℝ) (x : SpaceModel) :
    actualHorizontalIntrinsicDivergence h (fun y i=>-Z y i) x=
      -actualHorizontalIntrinsicDivergence h Z x := by
  unfold actualHorizontalIntrinsicDivergence normCutSpatialPartial
  simp only [fderiv_fun_neg,mul_neg,Finset.sum_neg_distrib]
  conv_rhs => rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -(fderiv ℝ (fun y=>Z y i) x (endUnitAxis i))+
    -(∑ j : Ix3,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) i*Z x j)=_
  ring

theorem actualHorizontal_intrinsic_current_one_sub
    (h : SpatialCov2) (N : SpaceModel→ℝ) :
    actualHorizontalContactIntrinsicCurrent h (fun _=>(1/2:ℝ)) (fun x=>1-N x) (fun _ _=>0)=
      (fun y i=>-contactCoordinateRaised (actualHorizontalInverseMetric h) N y i) := by
  funext x i
  unfold actualHorizontalContactIntrinsicCurrent contactCoordinateRaised
  simp only [fderiv_const_sub,mul_zero,add_zero,show (2:ℝ)*(1/2)=1 by norm_num,div_one]
  conv_rhs => rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change actualHorizontalInverseMetric h x i j * -(fderiv ℝ N x (horizontalSpatialAxis j))=_
  ring

theorem actualHorizontal_intrinsic_lapse_one_sub_source
    (h : SpatialCov2) (N : SpaceModel→ℝ) (x : SpaceModel)
    (hL : 0≤actualHorizontalIntrinsicLaplacian h N x) :
    actualHorizontalIntrinsicDivergence h
      (actualHorizontalContactIntrinsicCurrent h (fun _=>(1/2:ℝ)) (fun y=>1-N y) (fun _ _=>0)) x≤0 := by
  rw [actualHorizontal_intrinsic_current_one_sub,actualHorizontal_intrinsic_divergence_neg]
  exact neg_nonpos.mpr hL

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_intrinsic_divergence_neg
#print axioms EMClassification.Tod4.actualHorizontal_intrinsic_current_one_sub
#print axioms EMClassification.Tod4.actualHorizontal_intrinsic_lapse_one_sub_source