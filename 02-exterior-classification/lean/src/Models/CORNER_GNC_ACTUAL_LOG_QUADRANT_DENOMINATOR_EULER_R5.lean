import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_FOUR_COORDINATES_R5

/-! Each honest ordinary outer derivative commutes with the logarithmic
GNC chart up to only one explicit normal-axis loss. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualLogQuadrantWithAxisPowers (κ:ℝ) (p q:ℕ)
    (h:SpaceTimeModel→ℝ) (z:SpaceTimeModel) : ℝ :=
  h (gncActualLogQuadrant κ z)/(axisRead 0 z^p*axisRead 1 z^q)

def gncActualLogQuadrantNumerator (κ:ℝ) (p q:ℕ) (i:Ix4)
    (h:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ :=
  if i=0 then κ⁻¹*chartPartial h x 0+axisRead 1 x*chartPartial h x 1-(p:ℝ)*h x
  else if i=1 then axisRead 1 x*chartPartial h x 1-(q:ℝ)*h x
  else chartPartial h x i

theorem gnc_actual_axis_line_tangent_at_zero (z:SpaceTimeModel) (i:Ix4) :
    HasDerivAt (fun t:ℝ=>z+t • eAxis i) (eAxis i) 0 := by
  simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (eAxis i)).const_add z

theorem gnc_actual_chart_partial_reads_line_hasDerivAt
    (h:SpaceTimeModel→ℝ) (z:SpaceTimeModel) (i:Ix4) (D:DifferentiableAt ℝ h z) :
    HasDerivAt (fun t:ℝ=>h (z+t • eAxis i)) (chartPartial h z i) 0 := by
  exact D.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (gnc_actual_axis_line_tangent_at_zero z i) (by simp)

theorem gnc_actual_normal_axis_powers_read_same_derivative
    (p q:ℕ) (z:SpaceTimeModel) (i:Ix4) :
    HasDerivAt (fun t:ℝ=>axisRead 0 (z+t • eAxis i)^p*axisRead 1 (z+t • eAxis i)^q)
      (((p:ℝ)*axisRead 0 z^(p-1)*axisRead 0 (eAxis i))*axisRead 1 z^q+
        axisRead 0 z^p*((q:ℝ)*axisRead 1 z^(q-1)*axisRead 1 (eAxis i))) 0 := by
  have A (j:Ix4) : HasDerivAt (fun t:ℝ=>axisRead j (z+t • eAxis i)) (axisRead j (eAxis i)) 0 := by
    have K := (axisRead j).hasFDerivAt (x:=z)
    have z0 : z+(0:ℝ) • eAxis i=z := by simp
    exact K.comp_hasDerivAt_of_eq (0:ℝ) (gnc_actual_axis_line_tangent_at_zero z i) z0.symm
  have D := ((A 0).pow p).mul ((A 1).pow q)
  apply (D.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [] with t
    rfl
  · simp only [Pi.pow_apply,zero_smul,add_zero]

theorem gnc_actual_normal_power_euler_arithmetic (A:ℝ) (p:ℕ) :
    A*((p:ℝ)*A^(p-1))=(p:ℝ)*A^p := by
  cases p with
  | zero => simp
  | succ p =>
      rw [Nat.succ_sub_one,pow_succ]
      ring

theorem gnc_actual_log_quadrant_denominator_partial
    (p q:ℕ) (z:SpaceTimeModel) (i:Ix4)
    (A:axisRead 0 z≠0) (B:axisRead 1 z≠0) :
    let D:=fun x:SpaceTimeModel=>axisRead 0 x^p*axisRead 1 x^q
    chartPartial D z i=D z*((p:ℝ)*axisRead 0 (eAxis i)/axisRead 0 z+
      (q:ℝ)*axisRead 1 (eAxis i)/axisRead 1 z) := by
  intro D
  have DD : DifferentiableAt ℝ D z := ((axisRead 0).differentiableAt.pow p).mul
    ((axisRead 1).differentiableAt.pow q)
  have E := (gnc_actual_chart_partial_reads_line_hasDerivAt D z i DD).unique
    (gnc_actual_normal_axis_powers_read_same_derivative p q z i)
  rw [E]
  have A' := gnc_actual_normal_power_euler_arithmetic (axisRead 0 z) p
  have B' := gnc_actual_normal_power_euler_arithmetic (axisRead 1 z) q
  unfold D
  field_simp [A,B]
  linear_combination
    axisRead 0 (eAxis i)*axisRead 1 z^(q+1)*A'+
    axisRead 1 (eAxis i)*axisRead 0 z^(p+1)*B'

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_normal_axis_powers_read_same_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_denominator_partial
