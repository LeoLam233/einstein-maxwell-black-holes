import C30RSeatEndsTheLiteralPhysicalPullbackThroughThePositiveLogQuadrantHasTheFourActualNullAndAngularColumnsOnItsOriginalSpacetimeMapR4
import TOD2_CORNER_GNC_ACTUAL_ADAPTED_NULL_SCREEN_FRAME
open Set Filter Function Topology Matrix
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0

/-- The null cross term is 1/2 in the actual A,B convention. -/
def physicalABMetric (B f h₂ h₃ p q s:ℝ):Matrix Ix4 Ix4 ℝ:=
  !![B^2*f/4,1/2,B*h₂/2,B*h₃/2;
     1/2,0,0,0; B*h₂/2,0,p,q; B*h₃/2,0,q,s]
def physicalSixFaraday (e x₂ x₃ j₂ j₃ m:ℝ):Matrix Ix4 Ix4 ℝ:=
  !![0,e,x₂,x₃; -e,0,j₂,j₃; -x₂,-j₂,0,m; -x₃,-j₃,-m,0]

/-- X_A is the *A*-factor of the already smooth, completed component
F_{va}. Its use avoids asking for the time jets of a singular quotient
F_{va}/r on the material half. -/
def physicalABFaraday (κ A B e j₂ j₃ x₂ x₃ m:ℝ):Matrix Ix4 Ix4 ℝ:=
  physicalSixFaraday (e/2) (x₂/κ+κ*B*j₂/2) (x₃/κ+κ*B*j₃/2) (κ*A*j₂/2) (κ*A*j₃/2) m

theorem the_original_skew_Faraday_matrix_is_exactly_its_own_six_slots
    (F:Matrix Ix4 Ix4 ℝ)(sk:∀i j,F j i= -F i j):
    F=physicalSixFaraday (F 0 1) (F 0 2) (F 0 3) (F 1 2) (F 1 3) (F 2 3):=by
  have d(i:Ix4):F i i=0:=by linarith only [sk i i]
  ext i j;fin_cases i <;> fin_cases j <;> first | exact d _ | rfl | exact sk _ _

theorem the_actual_corner_metric_and_Faraday_slots_are_the_two_original_bilinears_in_the_derivative_of_the_log_chart
    (κ:ℝ)(k:κ≠0)(z:SpaceTimeModel)(az:0<axisRead 0 z)
    (g F:Cov2)(y:SpaceTimeModel)(f h₂ h₃ p q s e j₂ j₃ x₂ x₃ m:ℝ)
    (i j:Ix4):
    let A:=axisRead 0 z;let B:=axisRead 1 z;let r:=κ*A*B/2
    g y=gncMetricMat (r*(-2*κ+r*f)) (r*h₂) (r*h₃) p q s →
    F y=physicalSixFaraday e (A*x₂) (A*x₃) j₂ j₃ m →
    chartB g y (actualWrittenABVelocity κ z (eAxis i)) (actualWrittenABVelocity κ z (eAxis j))=
       physicalABMetric B f h₂ h₃ p q s i j ∧
    chartB F y (actualWrittenABVelocity κ z (eAxis i)) (actualWrittenABVelocity κ z (eAxis j))=
       physicalABFaraday κ A B e j₂ j₃ x₂ x₃ m i j:=by
  intro A B r gp fp
  have w₀:actualWrittenABVelocity κ z (eAxis 0)=(1/(κ*A)) • eAxis 0+(κ*B/2) • eAxis 1:=by
    unfold actualWrittenABVelocity
    ext l;fin_cases l <;> simp [A,B,axisRead,eAxis] <;> ring
  have w₁:actualWrittenABVelocity κ z (eAxis 1)=(κ*A/2) • eAxis 1:=by
    unfold actualWrittenABVelocity
    ext l;fin_cases l <;> simp [A,B,axisRead,eAxis] <;> ring
  have w₂:actualWrittenABVelocity κ z (eAxis 2)=eAxis 2:=by simp [actualWrittenABVelocity,axisRead,eAxis]
  have w₃:actualWrittenABVelocity κ z (eAxis 3)=eAxis 3:=by simp [actualWrittenABVelocity,axisRead,eAxis]
  have ka:A≠0:=az.ne'
  have four : ∀u:Ix4, u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by decide
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> constructor <;>
    simp only [w₀,w₁,w₂,w₃,map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,chartB_axes,gp,fp] <;>
    norm_num [physicalABMetric,physicalABFaraday,physicalSixFaraday,gncMetricMat,r] <;>
    (first | field_simp [k,ka] | skip) <;> ring

theorem the_determinant_of_the_actual_completed_metric_is_the_same_screen_determinant_with_its_true_null_normalization
    (B f h₂ h₃ p q s:ℝ):
    (physicalABMetric B f h₂ h₃ p q s).det= -gncScreenDet p q s/4:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [physicalABMetric,gncScreenDet,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_corner_metric_and_Faraday_slots_are_the_two_original_bilinears_in_the_derivative_of_the_log_chart
#print axioms EMClassification.C30RSeatEnds.the_determinant_of_the_actual_completed_metric_is_the_same_screen_determinant_with_its_true_null_normalization
