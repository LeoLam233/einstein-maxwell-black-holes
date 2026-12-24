import TOD2_NORM_ACTUAL_CURVATURE_SYMMETRIES_R3

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphLowerCurvatureLinearThird (G : Cov2) (x a b d : SpaceTimeModel) :
    SpaceTimeModel→L[ℝ]ℝ :=
  ((chartB G x).flip d).comp
    (fderiv ℝ (chartGamma G) x a b-fderiv ℝ (chartGamma G) x b a+
      (chartGamma G x a).comp (chartGamma G x b)-
      (chartGamma G x b).comp (chartGamma G x a))

theorem actualGraph_lower_curvature_third_linear_reads
    (G : Cov2) (x a b d u : SpaceTimeModel) :
    actualGraphLowerCurvatureLinearThird G x a b d u=normLowerCurvature G x a b u d := by
  simp only [actualGraphLowerCurvatureLinearThird,normLowerCurvature,normChartCurvature,
    ContinuousLinearMap.comp_apply,flip_apply,add_apply,sub_apply]

theorem actualGraph_lower_curvature_third_decompose
    (G : Cov2) (x a b d v t : SpaceTimeModel) (e : Ix3→SpaceTimeModel)
    (l : ℝ) (c : Ix3→ℝ) (V : v=l • t+∑ j : Ix3,c j • e j) :
    normLowerCurvature G x a b v d=l*normLowerCurvature G x a b t d+
      ∑ j : Ix3,c j*normLowerCurvature G x a b (e j) d := by
  simp only [←actualGraph_lower_curvature_third_linear_reads G x a b d]
  let L := actualGraphLowerCurvatureLinearThird G x a b d
  change L v=l*L t+∑ j : Ix3,c j*L (e j)
  rw [V,map_add,map_sum,map_smul]
  simp only [map_smul,smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_lower_curvature_third_linear_reads
#print axioms EMClassification.Tod4.actualGraph_lower_curvature_third_decompose
