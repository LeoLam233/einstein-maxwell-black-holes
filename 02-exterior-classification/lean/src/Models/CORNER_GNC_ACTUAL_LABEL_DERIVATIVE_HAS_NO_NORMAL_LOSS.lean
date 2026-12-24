import TOD2_CORNER_GNC_ACTUAL_SAME_EXP_RADIAL_STAYS_OPEN_R4

/-! A genuine smooth function of the original two labels has no
spurious derivative in either normal direction. This identifies the
actual available Fréchet derivative used in the overlap W. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (Fin 2→ℝ)

def gncActualLinearCutLabel : E→L[ℝ]E :=
  (axisRead 2).smulRight (eAxis 2)+(axisRead 3).smulRight (eAxis 3)

def gncActualLinearScreen : Y→L[ℝ]E :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℝ) 0).smulRight (eAxis 2)+
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℝ) 1).smulRight (eAxis 3)

theorem gnc_actual_label_only_written_value_reads_true_linear_label
    (x:E) :
    gncActualLinearCutLabel x=gncActualCutLabel x ∧
    gncActualLinearCutLabel (eAxis 0)=0 ∧ gncActualLinearCutLabel (eAxis 1)=0 := by
  refine ⟨rfl,?_,?_⟩ <;> simp [gncActualLinearCutLabel,eAxis,axisRead]

theorem gnc_actual_label_only_true_derivative_is_a_pure_screen_differential
    (c:E→ℝ) (x:E) (C:DifferentiableAt ℝ c (gncActualCutLabel x)) :
    let φ:=c∘gncActualCutLabel
    let d:=fderiv ℝ φ x
    let δ:Y→L[ℝ]ℝ:=d.comp gncActualLinearScreen
    DifferentiableAt ℝ φ x∧d (eAxis 0)=0∧d (eAxis 1)=0∧
      (∀z:Y,d (gncActualLinearScreen z)=δ z) := by
  intro φ d δ
  have D : HasFDerivAt φ ((fderiv ℝ c (gncActualCutLabel x)).comp gncActualLinearCutLabel) x :=
    C.hasFDerivAt.comp x gncActualLinearCutLabel.hasFDerivAt
  have P : d=(fderiv ℝ c (gncActualCutLabel x)).comp gncActualLinearCutLabel := D.fderiv
  have H:=gnc_actual_label_only_written_value_reads_true_linear_label x
  refine ⟨D.differentiableAt,?_,?_,fun _=>rfl⟩
  · rw [P,ContinuousLinearMap.comp_apply,H.2.1,map_zero]
  · rw [P,ContinuousLinearMap.comp_apply,H.2.2,map_zero]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_label_only_written_value_reads_true_linear_label
#print axioms EMClassification.WedgeEdge.gnc_actual_label_only_true_derivative_is_a_pure_screen_differential
