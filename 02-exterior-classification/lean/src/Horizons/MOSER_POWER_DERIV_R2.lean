import TOD6_HORIZON_MOSER_POSPART_DERIV_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiated power test with the true cutoff and positive part.
At a kink where the positive part is differentiable its derivative
vanishes, so the formula introduces no hidden interface term. -/
theorem horizon_moser_weighted_power_fderiv
    {η z : E → ℝ} {x : E} (t : ℝ)
    (hη : DifferentiableAt ℝ η x) (hz : ContinuousAt z x)
    (hPos : DifferentiableAt ℝ (fun y => max 0 (z y)) x) :
    let W := fun y => 1+max 0 (z y)
    fderiv ℝ (fun y => η y * (W y)^t) x =
      η x • ((t * (W x)^(t-1)) •
        (if 0 < z x then fderiv ℝ z x else 0)) +
      ((W x)^t) • fderiv ℝ η x := by
  let W := fun y => 1+max 0 (z y)
  have hWp : 0 < W x := by dsimp [W]; linarith only [le_max_left 0 (z x)]
  have hD : HasFDerivAt W (fderiv ℝ (fun y => max 0 (z y)) x) x :=
    hPos.hasFDerivAt.const_add 1
  have hP := (Real.hasDerivAt_rpow_const (x:=W x) (p:=t) (Or.inl hWp.ne')).comp_hasFDerivAt x hD
  have h := hη.hasFDerivAt.mul hP
  change fderiv ℝ (η * ((fun y : ℝ => y^t) ∘ W)) x = _
  rw [h.fderiv,horizon_moser_pospart_fderiv hz hPos]
  rfl

end
end EMClassification
#print axioms EMClassification.horizon_moser_weighted_power_fderiv

