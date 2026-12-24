import TOD2_NORM_KILLING_TRANSPORT_R2
import TOD2_NORM_ACTUAL_CURVATURE_SYMMETRIES_R3

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
private theorem killing_diagonal_scalar_cancel (u a b c : ℝ)
    (h : 2*u=a-b+c) (a0 : a= -a) (cb : c= -b) : u= -b := by
  linarith only [h,a0,cb]

theorem actualGraph_Killing_diagonal_ambient_hessian
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (x A n : SpaceTimeModel)
    (M : MetricConnectionAt G x) (S : ContDiffAt ℝ (1+1) T x) (K : normKillingNear G T x) :
    chartB G x n (normChartNablaTwo G T x A A)=
      -normLowerCurvature G x A n (T x) A := by
  have E := norm_actual_killing_transport M S K A A n
  have Z := norm_actual_curvature_antisymm_first G x A A (T x) n
  have X := norm_actual_curvature_antisymm_first G x n A (T x) A
  rw [M.symm n (normChartNablaTwo G T x A A)]
  exact killing_diagonal_scalar_cancel _ _ _ _ E Z X

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_diagonal_ambient_hessian