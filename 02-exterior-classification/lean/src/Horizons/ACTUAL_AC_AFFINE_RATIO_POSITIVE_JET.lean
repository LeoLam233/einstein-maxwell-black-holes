import TOD6_HORIZON_ACTUAL_AUX_AFFINE_SPEED_EXACT
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Filter Function
namespace EMClassification
noncomputable section

/-- Derivative of the actual affine ray coordinate read by the
fixed covector. Positivity is inherited from the same radial
jet; no independent monotonicity hypothesis on the clock. -/
theorem horizon_actual_AC_affine_ratio_positive_jet
    (u : ℝ → SpaceTimeModel) (L : SpaceTimeModel →L[ℝ] ℝ)
    (s t d : ℝ) (hd : 0 < d)
    (hs : 0 < L (u s)) (ht : 0 < L (u t))
    (h : HasDerivAt u (d • u t) t) :
    let ρ := fun e => L (u e) / L (u s)
    HasDerivAt ρ (d * ρ t) t ∧ 0 < d * ρ t := by
  dsimp only
  have hD : HasDerivAt (fun e => L (u e)) (L (d • u t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t h
  have hd' := hD.div_const (L (u s))
  refine ⟨?_,mul_pos hd (div_pos ht hs)⟩
  simpa only [map_smul,smul_eq_mul,mul_div_assoc] using hd'

end
end EMClassification
#print axioms EMClassification.horizon_actual_AC_affine_ratio_positive_jet
