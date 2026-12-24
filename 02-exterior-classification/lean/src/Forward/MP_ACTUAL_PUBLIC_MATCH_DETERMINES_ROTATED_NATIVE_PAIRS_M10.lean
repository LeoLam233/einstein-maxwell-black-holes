import TOD2_FORWARD_MP_ACTUAL_CANONICAL_DUAL_ROTATES_SIGNED_CARTESIAN_PENCIL_M9
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9

/-! Read a forward MP identification in its genuine rotated
Cartesian two-form pencil, on the exact original labeled region. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology Tod4 ConverseGlue
open scoped BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_marked_matrix_pair_is_chartB (A:Cov2) (z u v:E) :
    matrixBilinear (A z) u v=chartB A z u v := by
  rw [chartB_eval]
  unfold matrixBilinear
  simp only [mul_assoc]

theorem mp_actual_marked_pencil_read_pair (P:MPCenters k) (z u v:E) (a b:ℝ) :
    let G:=P.actualMPFullNativeMetric
    let F:=P.actualMPFullNativeFaraday
    let S:Cov2:=fun x=>physicalPointDual (G x) (F x) 1
    chartB (P.actualMPMarkedPencil a b) z u v=a*chartB F z u v+b*chartB S z u v := by
  intro G F S
  simp only [chartB_eval,actualMPMarkedPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  dsimp only [F,G,S]
  ring

theorem mp_actual_marked_public_model_on_same_original_region (P:MPCenters k)
    {z:E} (Z:z∈MPregion P) (u v:E) (a b:ℝ) :
    matrixBilinear (MPmatrix P false z) u v=chartB P.actualMPFullNativeMetric z u v∧
    a*matrixBilinear (MPmatrix P true z) u v+b*matrixBilinear (hodgeTwo (MPmatrix P false) (MPmatrix P true) z) u v=
      chartB (P.actualMPMarkedPencil a b) z u v := by
  have e:z∈P.actualMPExteriorOpen:=by
    change z∈(P.actualMPExteriorOpen:Set E)
    rw [←mp_actual_published_region_is_same_native_Cartesian_exterior P]
    exact Z
  obtain ⟨g,f⟩:=P.mp_actual_published_Cartesian_both_tensors_are_the_same_exact_native_tensors ⟨z,e⟩
  change MPmatrix P false z=P.actualMPFullNativeMetric z at g
  change MPmatrix P true z=P.actualMPFullNativeFaraday z at f
  let s:Cov2:=fun w=>physicalPointDual (P.actualMPFullNativeMetric w) (P.actualMPFullNativeFaraday w) 1
  have sq:hodgeTwo (MPmatrix P false) (MPmatrix P true) z=s z:=by
    ext i j
    have eq:=physicalPointDual_eq_coord (MPmatrix P false) (MPmatrix P true) z 1 i j
    rw [one_mul,g,f] at eq
    exact eq.symm
  refine ⟨(congrArg (fun m:FourMatrix=>matrixBilinear m u v) g).trans (mp_actual_marked_matrix_pair_is_chartB _ _ _ _),?_⟩
  rw [f,sq,mp_actual_marked_matrix_pair_is_chartB P.actualMPFullNativeFaraday,
    mp_actual_marked_matrix_pair_is_chartB s,mp_actual_marked_pencil_read_pair]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_marked_matrix_pair_is_chartB
#print axioms EMClassification.MPCenters.mp_actual_marked_pencil_read_pair
#print axioms EMClassification.MPCenters.mp_actual_marked_public_model_on_same_original_region
