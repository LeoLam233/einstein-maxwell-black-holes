import C30RTod5TheNormalizedDensityTimeAndLogDepthHaveOneTrueScaledGaussianLinearFrameAndItsExactDiagonalModelR3
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_R3
import C30RTod5TheActualNormalizedDensityClockHasItsExactNegativeInverseSquareInTheOriginalGaussianSlotsR2

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap WedgeEdge
noncomputable section
set_option autoImplicit false
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
local notation "Z" => actualNHSpacetimePhase E

/-- The normalized clock frame changes by the literal original
near-horizon dilation, with no derivative of a new angle chart.
It keeps the α=dΓ shear when the physical radial parameter shrinks. -/
theorem c30rTod5_the_original_dilation_of_the_same_density_clock_columns_is_exactly_the_frame_at_the_physical_normalized_radius
    (Γ x σ ε:ℝ)(xp:0<x)(ep:0<ε)(D:E→L[ℝ]ℝ)(W:E)(u:Z) :
    let v:=c30rTod5ActualDensityClockGaussianFrame Γ x σ D W u
    c30rTod5ActualDensityClockGaussianFrame Γ (ε*x) σ D W u=
      (ε⁻¹*v.1,ε*v.2.1,v.2.2):=by
  intro v
  rw [c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns]
  have e:v=_:=c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns Γ x σ D W u
  rw [e]
  change ((σ*u.1+u.2.1)/(ε*x),Γ*(ε*x)*u.2.1+(ε*x)*D (u.2.2-(σ*u.1+u.2.1) • W),_)=_
  refine Prod.ext (by field_simp [xp.ne',ep.ne'] <;> ring) (Prod.ext (by ring) rfl)

theorem c30rTod5_the_same_native_dilation_pulls_the_literal_physical_density_clock_covector_at_its_actual_positive_radius
    (ε r Γ α β:ℝ)(εp:0<ε)(rp:0<r) :
    actualNHDilationWeights ε * c30rTod5PhysicalDensityClockCovector Γ (ε*r) α β =
      ε⁻¹ • c30rTod5PhysicalDensityClockCovector Γ r α β := by
  ext i
  fin_cases i <;>
    simp [actualNHDilationWeights,c30rTod5PhysicalDensityClockCovector,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  all_goals field_simp [εp.ne',rp.ne'] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_dilation_of_the_same_density_clock_columns_is_exactly_the_frame_at_the_physical_normalized_radius
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_dilation_pulls_the_literal_physical_density_clock_covector_at_its_actual_positive_radius
