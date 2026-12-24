import TOD2_CORNER_GNC_ACTUAL_FARADAY_CLOSURE_ROWS
import TOD2_CORNER_GNC_ACTUAL_MAXWELL_RAW_Y_TRANSPORT_R3

/-! The radial dot transport consumes the same complex closed
Faraday form, not a new real transport system. Its real and imaginary
slots are obtained by genuine bounded real-linear readouts. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryTransform
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem gnc_actual_real_read_of_complex_chart_derivative
    (L:ℂ→L[ℝ]ℝ) (F:SpaceTimeModel→ℂ) (x:SpaceTimeModel)
    (D:DifferentiableAt ℝ F x) (i:Ix) :
    chartPartial (fun z=>L (F z)) x i=L (dSlot F x i) := by
  unfold chartPartial dSlot
  have H := L.hasFDerivAt.comp x D.hasFDerivAt
  change HasFDerivAt (fun z=>L (F z)) _ x at H
  rw [H.fderiv,ContinuousLinearMap.comp_apply]

theorem gnc_actual_original_Faraday_real_radial_X
    (L:ℂ→L[ℝ]ℝ) (F:SpaceTimeModel→Two) (x:SpaceTimeModel) (a:Ix)
    (A:∀ᶠ y in 𝓝 x,skew (F y)) (D:∀ i j,DifferentiableAt ℝ (fun y=>F y i j) x)
    (C:dTwo (dChartTwo F x)=0) :
    chartPartial (fun y=>L (F y 0 a)) x 1=
      gncActualTimePartial (fun y=>L (F y 1 a)) x+chartPartial (fun y=>L (F y 0 1)) x a := by
  unfold gncActualTimePartial
  rw [gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 0 a),
    gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 1 a),
    gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 0 1),←map_add]
  exact congrArg L (gnc_original_closed_Faraday_radial_X F x A D C a)

theorem gnc_actual_original_Faraday_real_radial_B
    (L:ℂ→L[ℝ]ℝ) (F:SpaceTimeModel→Two) (x:SpaceTimeModel) (a b:Ix)
    (A:∀ᶠ y in 𝓝 x,skew (F y)) (D:∀ i j,DifferentiableAt ℝ (fun y=>F y i j) x)
    (C:dTwo (dChartTwo F x)=0) :
    chartPartial (fun y=>L (F y a b)) x 1=
      chartPartial (fun y=>L (F y 1 b)) x a-chartPartial (fun y=>L (F y 1 a)) x b := by
  rw [gnc_actual_real_read_of_complex_chart_derivative L _ _ (D a b),
    gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 1 b),
    gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 1 a),←map_sub]
  exact congrArg L (gnc_original_closed_Faraday_radial_B F x A D C a b)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_Faraday_real_radial_X
#print axioms EMClassification.WedgeEdge.gnc_actual_original_Faraday_real_radial_B
