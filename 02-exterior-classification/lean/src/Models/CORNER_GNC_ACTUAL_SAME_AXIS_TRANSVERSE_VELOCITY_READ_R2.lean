import TOD2_CORNER_GNC_ACTUAL_COMPLETED_AXIS_BILINEAR_READ
import TOD2_CORNER_GNC_ACTUAL_EXP_TRANSITION_SAME_SCREEN_FORMULA_R4

/-! The old completed matrix and the exact W(A,y) produce the same
unique normalized null transverse vector when both are read in
the real four written axes. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 2→ℝ)

def gncActualCornerWriteVelocity (v:GNCVector Y) : E :=
  v.1.1 • eAxis 0+v.1.2 • eAxis 1+v.2 0 • eAxis 2+v.2 1 • eAxis 3

theorem gnc_actual_corner_axis_tuple_is_the_exact_velocity_equivalence :
    LeftInverse gncActualCornerWriteVelocity gncActualCornerReadVelocity∧
    RightInverse gncActualCornerWriteVelocity gncActualCornerReadVelocity := by
  constructor
  · intro u
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [gncActualCornerWriteVelocity,gncActualCornerReadVelocity,eAxis]
  · intro u
    apply Prod.ext
    · exact Prod.ext (by simp [gncActualCornerReadVelocity,gncActualCornerWriteVelocity,eAxis])
        (by simp [gncActualCornerReadVelocity,gncActualCornerWriteVelocity,eAxis])
    · funext i
      fin_cases i <;> simp [gncActualCornerReadVelocity,gncActualCornerWriteVelocity,eAxis]

theorem gnc_actual_completed_transition_W_reads_normalized_axis_formula
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ) (x:E) :
    let G:=gncActualAxisAngularBilinear (fun i j=>g i j x)
    gncActualCornerReadVelocity (gncActualVertexTransitionW c d g x)=
      gncCommonAxisActualRescaledTransverse G (axisRead 0 x/c x) (c x) (fun i=>d i x) := by
  intro G
  apply Prod.ext
  · apply Prod.ext
    · simp [gncActualCornerReadVelocity,gncActualVertexTransitionW,gncCommonAxisActualRescaledTransverse,
        gnc_actual_axis_angular_bilinear_all_slots,eAxis,G,mul_assoc]
    · simp [gncActualCornerReadVelocity,gncActualVertexTransitionW,gncCommonAxisActualRescaledTransverse,eAxis]
  · funext i
    fin_cases i <;>
      simp [gncActualCornerReadVelocity,gncActualVertexTransitionW,gncCommonAxisActualRescaledTransverse,
        eAxis,Pi.smul_apply,smul_eq_mul]

theorem gnc_actual_completed_axis_W_is_specific_true_null_transverse
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ) (A x:E)
    (B0:axisRead 1 A=0) (C:0<c x)
    (same:∀i j,g i j x=gncActualCompletedCornerCoefficient κ P (γ i j) A)
    (dc:Y→L[ℝ]ℝ)
    (grad:∀z,gncActualAxisAngularBilinear (fun i j=>g i j x) (fun i=>d i x) z=dc z)
    (pos:∀z:Y,z≠0→0<gncActualAxisAngularBilinear (fun i j=>g i j x) z z)
    (W:E)
    (cross:chartB (gncActualCompletedMetricMatrix κ P f h γ) A W
      (gncActualCornerWriteVelocity (gncCommonAxisScaledGenerator (c x)))=1/2)
    (ortho:∀z:Y,chartB (gncActualCompletedMetricMatrix κ P f h γ) A W
      (gncActualCornerWriteVelocity (gncCommonAxisScaleTangent (axisRead 0 x/c x) (c x) dc z))=0)
    (nul:chartB (gncActualCompletedMetricMatrix κ P f h γ) A W W=0) :
    W=gncActualVertexTransitionW c d g x := by
  let Γ:=fun i j=>g i j x
  let Γ₀:=fun i j=>gncActualCompletedCornerCoefficient κ P (γ i j) A
  have E₀:Γ=Γ₀:=funext (fun i=>funext (same i))
  have R (u v:E) : chartB (gncActualCompletedMetricMatrix κ P f h γ) A u v=
      gncCommonAxisMetric (gncActualAxisAngularBilinear Γ)
        (gncActualCornerReadVelocity u) (gncActualCornerReadVelocity v) := by
    rw [E₀]
    exact gnc_actual_completed_axis_reads_same_marked_angular_metric κ P f h γ A u v B0
  have I:=gnc_actual_corner_axis_tuple_is_the_exact_velocity_equivalence.2
  have X : gncCommonAxisMetric (gncActualAxisAngularBilinear Γ) (gncActualCornerReadVelocity W)
      (gncCommonAxisScaledGenerator (c x))=1/2 := by
    have V:=R W (gncActualCornerWriteVelocity (gncCommonAxisScaledGenerator (c x)))
    rw [I] at V
    exact V.symm.trans cross
  have Y₀ (z:Y) : gncCommonAxisMetric (gncActualAxisAngularBilinear Γ) (gncActualCornerReadVelocity W)
      (gncCommonAxisScaleTangent (axisRead 0 x/c x) (c x) dc z)=0 := by
    have V:=R W (gncActualCornerWriteVelocity (gncCommonAxisScaleTangent (axisRead 0 x/c x) (c x) dc z))
    rw [I] at V
    exact V.symm.trans (ortho z)
  have Z : gncCommonAxisMetric (gncActualAxisAngularBilinear Γ)
      (gncActualCornerReadVelocity W) (gncActualCornerReadVelocity W)=0 := (R W W).symm.trans nul
  have H := gnc_actual_common_axis_scaled_transverse_unique (gncActualAxisAngularBilinear Γ)
    (axisRead 0 x/c x) (c x) C dc (fun i=>d i x) grad pos (gncActualCornerReadVelocity W) X Y₀ Z
  apply gnc_actual_corner_axis_tuple_is_the_exact_velocity_equivalence.1.injective
  exact H.trans (gnc_actual_completed_transition_W_reads_normalized_axis_formula c d g x).symm

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_corner_axis_tuple_is_the_exact_velocity_equivalence
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_transition_W_reads_normalized_axis_formula
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_axis_W_is_specific_true_null_transverse
