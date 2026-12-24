import TOD4_DEGENERATE_END_ACTUAL_NH_TANGENTIAL_CONNECTION_ROWS

/-! The full true first metric jet on r=0. The derivative
of the cross row in the radial direction is h, the time
row's r² factor contributes no first jet, and only the real
screen metric derivatives remain. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHHorizonMetricFirstJet
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (k : Ix4) : Matrix Ix4 Ix4 ℝ :=
  let r := if k=1 then (1:ℝ) else 0
  !![0,0,r*h₁ x,r*h₂ x;0,0,0,0;
    r*h₁ x,0,chartPartial a x k,chartPartial b x k;
    r*h₂ x,0,chartPartial b x k,chartPartial c x k]

set_option maxHeartbeats 1700000 in
theorem actualNH_same_horizon_metric_all_first_slots
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0)
    (D₀ : DifferentiableAt ℝ ellV x) (D₁ : DifferentiableAt ℝ h₁ x) (D₂ : DifferentiableAt ℝ h₂ x)
    (k i j : Ix4) :
    chartPartial (fun z=>actualNHTailMetric ellV h₁ h₂ a b c z i j) x k=
      actualNHHorizonMetricFirstJet h₁ h₂ a b c x k i j := by
  have d₀ := actualNH_same_written_radial_square_partial ellV x k D₀
  have d₁ := actualNH_same_written_radial_factor_partial h₁ x k D₁
  have d₂ := actualNH_same_written_radial_factor_partial h₂ x k D₂
  simp only [r,mul_zero,zero_mul,pow_succ,pow_zero,add_zero] at d₀ d₁ d₂
  fin_cases i <;> fin_cases j <;>
    first | exact d₀ | exact d₁ | exact d₂ | rfl |
      simp [actualNHTailMetric,gncWrittenMetric,gncMetricMat,chartPartial,actualNHHorizonMetricFirstJet]

theorem actualNH_same_horizon_inverse_removes_radial_mixed_screen_slots
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0) (d : gncScreenDet (a x) (b x) (c x)≠0) :
    (actualNHTailMetric ellV h₁ h₂ a b c x)⁻¹=gncInvMat 0 0 0 (a x) (b x) (c x) := by
  have I : (actualNHTailMetric ellV h₁ h₂ a b c x)⁻¹=
      gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x)) (axisRead 1 x*h₁ x)
        (axisRead 1 x*h₂ x) (a x) (b x) (c x) := gnc_true_matrix_inverse _ _ _ _ _ _ d
  simpa only [r,zero_mul] using I

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_horizon_metric_all_first_slots
#print axioms EMClassification.Tod4.actualNH_same_horizon_inverse_removes_radial_mixed_screen_slots