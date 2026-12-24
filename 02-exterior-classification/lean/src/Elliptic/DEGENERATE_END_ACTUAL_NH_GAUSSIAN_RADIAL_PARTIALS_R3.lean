import TOD2_CORNER_GNC_ACTUAL_LEADING_RICCI_CONNECTION_ROWS_R3
import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_FOUR_COORDINATES_R5

/-! Written retained GNC coefficients in the actual degenerate
near-horizon field. The original ellV, h and screen entries do
not depend on the radial or stationary coordinates. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHTailMetric
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) : Cov2 :=
  gncWrittenMetric (fun x=>axisRead 1 x*(axisRead 1 x*ellV x))
    (fun x=>axisRead 1 x*h₁ x) (fun x=>axisRead 1 x*h₂ x) a b c

theorem actualNH_same_written_radial_factor_partial
    (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i : Ix4)
    (d : DifferentiableAt ℝ f x) :
    chartPartial (fun z=>axisRead 1 z*f z) x i=
      (if i=1 then 1 else 0)*f x+axisRead 1 x*chartPartial f x i := by
  let q := axisRead 1
  have E := (q.hasFDerivAt.mul d.hasFDerivAt).fderiv
  change fderiv ℝ (fun z=>q z*f z) x=_ at E
  change fderiv ℝ (fun z=>q z*f z) x (eAxis i)=_
  rw [E]
  have R : q (eAxis i)=(if i=1 then 1 else 0) := by
    simp [q,axisRead,eAxis,eq_comm]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,R]
  change q x*chartPartial f x i+f x*(if i=1 then 1 else 0)=(if i=1 then 1 else 0)*f x+q x*chartPartial f x i
  ring

theorem actualNH_same_written_radial_square_partial
    (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i : Ix4)
    (d : DifferentiableAt ℝ f x) :
    chartPartial (fun z=>axisRead 1 z*(axisRead 1 z*f z)) x i=
      2*axisRead 1 x*(if i=1 then 1 else 0)*f x+
        (axisRead 1 x)^2*chartPartial f x i := by
  have D : DifferentiableAt ℝ (fun z=>axisRead 1 z*f z) x := (axisRead 1).differentiableAt.mul d
  rw [actualNH_same_written_radial_factor_partial (fun z=>axisRead 1 z*f z) x i D,
    actualNH_same_written_radial_factor_partial f x i d]
  ring

theorem actualNH_actual_Gaussian_radial_derivative_rows
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (dellV : DifferentiableAt ℝ ellV x) (d₁ : DifferentiableAt ℝ h₁ x) (d₂ : DifferentiableAt ℝ h₂ x)
    (tellV : chartPartial ellV x 1=0) (t₁ : chartPartial h₁ x 1=0) (t₂ : chartPartial h₂ x 1=0) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    chartPartial (fun z=>g z 0 0) x 1=2*axisRead 1 x*ellV x ∧
    chartPartial (fun z=>g z 0 2) x 1=h₁ x ∧
    chartPartial (fun z=>g z 0 3) x 1=h₂ x := by
  intro g
  change chartPartial (fun z=>axisRead 1 z*(axisRead 1 z*ellV z)) x 1=2*axisRead 1 x*ellV x ∧
    chartPartial (fun z=>axisRead 1 z*h₁ z) x 1=h₁ x ∧
    chartPartial (fun z=>axisRead 1 z*h₂ z) x 1=h₂ x
  rw [actualNH_same_written_radial_square_partial ellV x 1 dellV,
    actualNH_same_written_radial_factor_partial h₁ x 1 d₁,
    actualNH_same_written_radial_factor_partial h₂ x 1 d₂,tellV,t₁,t₂]
  simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_written_radial_factor_partial
#print axioms EMClassification.Tod4.actualNH_same_written_radial_square_partial
#print axioms EMClassification.Tod4.actualNH_actual_Gaussian_radial_derivative_rows
