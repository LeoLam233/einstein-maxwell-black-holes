import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_NONSTATIC_ELECTROVAC_GAUSS_SCALAR_IN_ITS_OWN_NONLINEAR_NORMAL_CHART_IS_PAID_BY_ITS_TRUE_GRAM_SHIFT_CURVATU_H4C3380403B_M105
import TOD2_FORWARD_KN_ACTUAL_IN_ANY_ELECTROVAC_REPRESENTATIVE_MATCHED_TO_THE_SAME_TRUE_SECTION_AT_ONE_EVENT_ITS_FULL_CORRECTED_HORIZONTAL_SECOND_FOR_HCCFF5E64C4_M105
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2
import TOD2_FORWARD_KN_ACTUAL_A_TRUE_SPATIAL_CHANGE_OF_HORIZONTAL_BASIS_IN_THE_ORIGINAL_FOUR_DIMENSIONAL_CHART_HAS_ONLY_THE_RECHARTED_VERTICAL_BRACKET_WHEN_ITS_OWN_JACOBIAN_MIXED_ROWS_COMMUTE_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRicci ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_normal_shape_of_a_smooth_moving_horizontal_frame_transforms_as_one_true_bilinear_tensor_on_the_same_original_slice_because_the_derivatives_of_the_rechart_are_orthogonal_to_the_same_normal
    (G:Cov2) (e:Ix3→E→E) (C:Ix3→Ix3→E→ℝ) (n:E→E) (x:E)
    (de:∀i,DifferentiableAt ℝ (e i) x) (dC:∀a i,DifferentiableAt ℝ (C a i) x)
    (per:∀a,chartB G x (n x) (e a x)=0):
    let W:=knActualHorizontalBasisChange e C
    let J:SpinRealMatrix:=fun a i=>C a i x
    let A:SpinRealMatrix:=fun a b=>knActualNonlinearAmbientNormalShapeRow G e n a b x
    let B:SpinRealMatrix:=fun a b=>knActualNonlinearAmbientNormalShapeRow G W n a b x
    let S:SpinRealMatrix:=fun a b=>(A a b+A b a)/2
    let S':SpinRealMatrix:=fun a b=>(B a b+B b a)/2
    B=J.transpose*A*J ∧ S'=J.transpose*S*J:=by
  intro W J A B S S'
  let ℓ:E→L[ℝ]ℝ:=chartB G x (n x)
  have kill(a:Ix3):ℓ (e a x)=0:=per a
  have r(j:Ix3)(v:E):ℓ (normChartNabla G (W j) x v)=∑b:Ix3,C b j x*ℓ (normChartNabla G (e b) x v):=by
    change ℓ (fderiv ℝ (knActualHorizontalBasisChange e C j) x v+chartGamma G x v (∑a:Ix3,C a j x • e a x))=_
    rw [kn_actual_moving_horizontal_basis_change_derivative_reads_both_the_true_moving_frame_and_the_finite_change_matrix e C x de dC j v]
    simp [normChartNabla,map_sum,kill,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  have l(i b:Ix3):ℓ (normChartNabla G (e b) x (W i x))=∑a:Ix3,C a i x*ℓ (normChartNabla G (e b) x (e a x)):=by
    change ℓ (normChartNablaAsLinear G (e b) x (∑a:Ix3,C a i x • e a x))=_
    simp only [map_sum,map_smul,smul_eq_mul,norm_chartNabla_asLinear_apply]
  have mulRead (P:SpinRealMatrix) (i j:Ix3):(J.transpose*P*J) i j=∑b:Ix3,(∑a:Ix3,J a i*P a b)*J b j:=rfl
  have eq:B=J.transpose*A*J:=by
    ext i j
    change -ℓ (normChartNabla G (W j) x (W i x))=(J.transpose*A*J) i j
    rw [mulRead]
    rw [r]
    simp_rw [l]
    simp only [J,A,knActualNonlinearAmbientNormalShapeRow,Fin.sum_univ_succ,ℓ]
    ring
  refine ⟨eq,?_⟩
  ext i j
  change (B i j+B j i)/2=(J.transpose*S*J) i j
  rw [eq,mulRead,mulRead,mulRead]
  simp only [S,Fin.sum_univ_succ]
  ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_normal_shape_of_a_smooth_moving_horizontal_frame_transforms_as_one_true_bilinear_tensor_on_the_same_original_slice_because_the_derivatives_of_the_rechart_are_orthogonal_to_the_same_normal
