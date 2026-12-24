import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_FULL_JET_HESSIAN_R3
import TOD2_WEDGE_TRUE_ONE_SIDE_JET_HAS_LOCAL_SMOOTH_EXTENSION_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

abbrev OriginalCornerVerticalDomain := SpaceModel × ℝ
abbrev OriginalCornerVerticalJet := ℝ × (OriginalCornerVerticalDomain →L[ℝ] ℝ)
abbrev OriginalCornerVerticalHessian :=
  OriginalCornerVerticalDomain →L[ℝ] OriginalCornerVerticalDomain →L[ℝ] ℝ

/-- A single linear map writes the actual spatial point on the
physical vertical fiber. Retaining an extra redundant transverse
direction is harmless for the slope extension: restriction to
the real transverse plane is done only when reading the corner. -/
def originalCornerVerticalAffine (axis : SpaceModel) :
    OriginalCornerVerticalDomain →L[ℝ] SpaceModel :=
  ContinuousLinearMap.fst ℝ SpaceModel ℝ +
    (ContinuousLinearMap.snd ℝ SpaceModel ℝ).smulRight axis

def originalCornerVerticalSlopeRead
    (J : OriginalCornerVerticalDomain →L[ℝ] ℝ) : SpaceModel →L[ℝ] ℝ :=
  J.comp (ContinuousLinearMap.inl ℝ SpaceModel ℝ)

theorem original_corner_vertical_affine_reads_actual_point
    (axis y : SpaceModel) (t : ℝ) :
    originalCornerVerticalAffine axis (y,t) = t • axis+y := by
  change y+t • axis = t • axis+y
  exact add_comm _ _

/-- The new vertical Hessian coefficients are the same physical
coefficients with fixed readouts, evaluated on the true pullback jet. -/
def originalCornerVerticalFirstJetHessian
    (Γ : SpaceTimeModel → ConnectionSlot) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (axis : SpaceModel) (J : OriginalCornerVerticalDomain × OriginalCornerVerticalJet) :
    OriginalCornerVerticalHessian :=
  let A := originalCornerVerticalAffine axis
  let j : OriginalCornerFirstJet := (A J.1,J.2.1,originalCornerVerticalSlopeRead J.2.2)
  ∑ i : Ix3, ∑ k : Ix3,
    originalCornerGammaJetEntry Γ L i k j •
      ((originalCornerAxisRead i).comp A).smulRight ((originalCornerAxisRead k).comp A)

theorem original_corner_vertical_true_slope_recovery
    (axis : SpaceModel) (b : SpaceModel → ℝ) (x : OriginalCornerVerticalDomain)
    (hb : DifferentiableAt ℝ b (originalCornerVerticalAffine axis x)) :
    originalCornerVerticalSlopeRead (fderiv ℝ (b ∘ originalCornerVerticalAffine axis) x) =
      fderiv ℝ b (originalCornerVerticalAffine axis x) := by
  let A := originalCornerVerticalAffine axis
  have h := hb.hasFDerivAt.comp x A.hasFDerivAt
  change originalCornerVerticalSlopeRead (fderiv ℝ (b ∘ A) x) = _
  rw [h.fderiv]
  ext y
  change fderiv ℝ b (A x) (A (y,0)) = fderiv ℝ b (A x) y
  have hy : A (y,0) = y := by
    exact (original_corner_vertical_affine_reads_actual_point axis y 0).trans (by rw [zero_smul,zero_add])
  rw [hy]

end
end EMClassification
#print axioms EMClassification.original_corner_vertical_affine_reads_actual_point
#print axioms EMClassification.original_corner_vertical_true_slope_recovery
