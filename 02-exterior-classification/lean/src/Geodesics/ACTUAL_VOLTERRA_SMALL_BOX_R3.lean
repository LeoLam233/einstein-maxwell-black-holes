import GEODESIC_ACTUAL_PATH_OPERATORS_R4

namespace EMClassification.GeodesicPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fix the genuine linearized spray at a seed phase point before choosing
the time interval. Its pointwise path-space action is bounded by the
same point norm on every box, so the actual time primitive can be made
small without a circular uniform bound on varying path spaces. -/
theorem actualVolterra_small_box (A : E →L[ℝ] E) :
    ∃ T : ℝ, ∃ hT : 0 < T,
      ‖(pathPrimitiveCLM (E:=E) T hT.le).comp
        (pointwiseAction (ContinuousMap.const (TimeBox T) A))‖ < 1 := by
  let T := 1 / (‖A‖+1)
  have hD : 0 < ‖A‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hT : 0 < T := div_pos zero_lt_one hD
  let c : C(TimeBox T,E →L[ℝ] E) := ContinuousMap.const _ A
  have hc : ‖c‖ ≤ ‖A‖ := (c.norm_le (norm_nonneg A)).mpr fun _ => le_rfl
  have hA : ‖pointwiseAction c‖ ≤ ‖A‖ := (pointwiseAction_norm_le c).trans hc
  refine ⟨T,hT,?_⟩
  calc
    _ ≤ ‖pathPrimitiveCLM (E:=E) T hT.le‖ * ‖pointwiseAction c‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ T * ‖A‖ := mul_le_mul (pathPrimitiveCLM_norm_le T hT.le) hA (show 0 ≤ ‖pointwiseAction c‖ from ContinuousLinearMap.opNorm_nonneg (pointwiseAction c)) hT.le
    _ < 1 := by
      change (1 / (‖A‖+1))*‖A‖ < 1
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_lt_one hD).mpr (lt_add_of_pos_right _ zero_lt_one)

end EMClassification.GeodesicPath

#print axioms EMClassification.GeodesicPath.actualVolterra_small_box
