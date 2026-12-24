import integration_tod3.StationaryMaxwellActualChart

/-! Exterior differentiation in the same actual chart. An exact
two-form built from the physical one-form jet is closed because
the actual second component derivatives commute. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform
open scoped ContDiff
noncomputable section
set_option autoImplicit false

theorem actual_written_exterior_of_actual_one_is_closed
    (A : SpaceTimeModel→One) (x : SpaceTimeModel)
    (C : ∀k:Ix,ContDiffAt ℝ 2 (fun y=>A y k) x) :
    dTwo (dChartTwo (fun y=>dOne (dChartOne A y)) x)=0 := by
  have h (i j k:Ix) :
      dSlot (fun y=>dSlot (fun z=>A z k) y j) x i =
      dSlot (fun y=>dSlot (fun z=>A z k) y i) x j := by
    have E := congrArg (fun B:Two=>B i j) (dChart_actual_potential_closed (fun y=>A y k) x (C k))
    exact sub_eq_zero.mp E
  have g (i j k:Ix) :
      dChartTwo (fun y=>dOne (dChartOne A y)) x i j k=
      dSlot (fun y=>dSlot (fun z=>A z k) y j) x i-
      dSlot (fun y=>dSlot (fun z=>A z j) y k) x i := by
    unfold dChartTwo dOne dChartOne
    exact dSlot_sub i
      (chartPotentialOne_differentiable (fun y=>A y k) x (C k) j)
      (chartPotentialOne_differentiable (fun y=>A y j) x (C j) k)
  funext i j k
  change dTwo (dChartTwo (fun y=>dOne (dChartOne A y)) x) i j k=(0:ℂ)
  unfold dTwo
  rw [g,g,g,h i j k,h i k j,h j k i]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.actual_written_exterior_of_actual_one_is_closed
