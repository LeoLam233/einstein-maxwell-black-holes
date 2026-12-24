import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

abbrev ConnectionSlot := SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] SpaceTimeModel

/-- Actual Einstein-Maxwell coordinate connection, bilinear in
the two lower slots with the same sign as the input christoffel. -/
def chartGamma (G : Cov2) (x : SpaceTimeModel) : ConnectionSlot :=
  ∑ a, ∑ i, ∑ j, christoffel G x a i j •
    (axisRead i).smulRight ((axisRead j).smulRight (eAxis a))

theorem chartGamma_coord (G : Cov2) (x u v : SpaceTimeModel) (a : Ix4) :
    chartGamma G x u v a = ∑ i, ∑ j, christoffel G x a i j * u i * v j := by
  change axisRead a (chartGamma G x u v) = _
  have he (b : Ix4) : axisRead a (eAxis b) = if a=b then 1 else 0 := rfl
  have hu (b : Ix4) : axisRead b u = u b := rfl
  have hv (b : Ix4) : axisRead b v = v b := rfl
  simp only [chartGamma,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_sum,map_smul,he,hu,hv,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single a]
  · simp [← mul_assoc]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem chartGamma_geodesic (G : Cov2) (x v : SpaceTimeModel) :
    (geodesicField G (x,v)).2 = -chartGamma G x v v := by
  ext a
  change -(∑ i, ∑ j, christoffel G x a i j * v i * v j) = -chartGamma G x v v a
  rw [chartGamma_coord]

theorem chartGamma_symm (G : Cov2) (x u v : SpaceTimeModel)
    (hs : ∀ i j k, chartPartial (fun y => G y i j) x k =
      chartPartial (fun y => G y j i) x k) :
    chartGamma G x u v = chartGamma G x v u := by
  have h (a i j : Ix4) : christoffel G x a i j = christoffel G x a j i := by
    unfold christoffel
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [hs i j b]
    ring
  ext a
  rw [chartGamma_coord,chartGamma_coord,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h a j i]
  ring

end
end EMClassification
#print axioms EMClassification.chartGamma_coord
#print axioms EMClassification.chartGamma_geodesic
#print axioms EMClassification.chartGamma_symm
