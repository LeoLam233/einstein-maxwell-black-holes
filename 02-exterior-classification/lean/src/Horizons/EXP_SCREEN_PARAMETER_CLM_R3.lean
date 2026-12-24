import TOD6_HORIZON_TRUE_EXP_IMMERSION_AT_CENTER_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Exact three-parameter map into one original written null screen.
The first coordinate is the longitudinal direction. -/
def horizonScreenParameterCLM (K U V : SpaceTimeModel) :
    SpaceModel →L[ℝ] SpaceTimeModel :=
  let R := PiLp.proj 2 (fun _ : Fin 3 => ℝ)
  (R 0).smulRight K + (R 1).smulRight U + (R 2).smulRight V

theorem horizonScreenParameterCLM_read (K U V : SpaceTimeModel) (x : SpaceModel) :
    horizonScreenParameterCLM K U V x = x 0 • K + x 1 • U + x 2 • V := rfl

/-- The exact written differential of the physical exponential with
respect to its three affine null/screen parameters. -/
theorem horizon_actual_exp_parameter_derivative
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP G O z) (w : SpaceTimeModel)
    (K U V : SpaceTimeModel) (x : SpaceModel)
    (hDom : (w,horizonScreenParameterCLM K U V x) ∈ A.domain) :
    let P := horizonScreenParameterCLM K U V
    ∀ a, fderiv ℝ (fun y : SpaceModel => A.exp (w,P y)) x a =
      fderiv ℝ A.exp (w,P x) (0,P a) := by
  dsimp only
  let P := horizonScreenParameterCLM K U V
  let I := fun y : SpaceModel => ((w,P y) : GeodesicState)
  let R := (0 : SpaceModel →L[ℝ] SpaceTimeModel).prod P
  have hU : HasFDerivAt I R x := (hasFDerivAt_const _ _).prodMk P.hasFDerivAt
  have hA := ((A.joint_regular hDom).snd.differentiableAt (by decide)).hasFDerivAt
  have h := hA.comp x hU
  intro a
  change fderiv ℝ ((fun y : GeodesicState => (A.joint y).2) ∘ I) x a = _
  rw [h.fderiv]
  rfl

end
end EMClassification
#print axioms EMClassification.horizonScreenParameterCLM_read
#print axioms EMClassification.horizon_actual_exp_parameter_derivative

