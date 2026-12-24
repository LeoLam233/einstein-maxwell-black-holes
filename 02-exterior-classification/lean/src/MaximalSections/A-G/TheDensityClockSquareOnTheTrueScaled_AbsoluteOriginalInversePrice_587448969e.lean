import C30RTod5TheSameNormalizedDensityFrameCommutesWithTheOriginalAnisotropicGaussianDilation
import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Matrix WedgeEdge
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- The exact physical clock covector at radius εr uses the same Γ
and its same angular derivatives on the actual positive dilation.
The scaled matrix pays the real negative inverse clock margin. -/
theorem c30rTod5_the_original_gaussian_dilation_controls_the_literal_density_clock_inverse_square_not_an_auxiliary_time
    (g:Cov2)(z:SpaceTimeModel)(ε r Γ α β η:ℝ)(ep:0<ε)(rp:0<r)(ηp:0<η) :
    let G:=actualCoordinatePull (actualNHDilation ε) g z
    G.det<0 →
    c30rTod5ActualClockDualSquare G (c30rTod5PhysicalDensityClockCovector Γ r α β)≤ -η →
    let old:=g (actualNHDilation ε z)
    IsUnit old.det ∧
    ε^2*c30rTod5ActualClockDualSquare old (c30rTod5PhysicalDensityClockCovector Γ (ε*r) α β)≤ -η ∧
    c30rTod5ActualClockDualSquare old (c30rTod5PhysicalDensityClockCovector Γ (ε*r) α β)<0 := by
  intro G Gneg price old
  let J:=actualChartJacobian (actualNHDilation ε) z
  have detJ:J.det=1:=actualNH_same_native_dilation_orientation ε ep.ne' z
  have gram:G=J.transpose*old*J:=rfl
  have detG:G.det=old.det:=by rw [gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,detJ,one_mul,mul_one]
  have gn:old.det<0:=detG ▸ Gneg
  have gu:IsUnit old.det:=isUnit_iff_ne_zero.mpr gn.ne
  have Gu:IsUnit G.det:=isUnit_iff_ne_zero.mpr Gneg.ne
  have Ju:IsUnit J.det:=detJ.symm ▸ isUnit_one
  let c:=c30rTod5PhysicalDensityClockCovector Γ (ε*r) α β
  let c₀:=c30rTod5PhysicalDensityClockCovector Γ r α β
  have rows:J.transpose *ᵥ c=actualNHDilationWeights ε * c:=by
    rw [show J=Matrix.diagonal (actualNHDilationWeights ε) from actualNH_same_native_dilation_jacobian ε z,
      Matrix.diagonal_transpose]
    ext i
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal,ite_mul]
  rw [show actualNHDilationWeights ε*c=ε⁻¹ • c₀ from
    c30rTod5_the_same_native_dilation_pulls_the_literal_physical_density_clock_covector_at_its_actual_positive_radius ε r Γ α β ep rp] at rows
  have cov:ε • (J.transpose *ᵥ c)=c₀:=by rw [rows,smul_smul,mul_inv_cancel₀ ep.ne',one_smul]
  have Q:=c30rTod5_the_true_physical_scaled_clock_keeps_its_inverse_square_price_without_losing_any_angular_rows
     old G J c ε gu Gu Ju gram
  rw [cov] at Q
  have n:ε^2*c30rTod5ActualClockDualSquare old c≤ -η:=Q.trans_le price
  exact ⟨gu,n,neg_of_mul_neg_right (n.trans_lt (neg_lt_zero.mpr ηp)) (sq_nonneg ε)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_gaussian_dilation_controls_the_literal_density_clock_inverse_square_not_an_auxiliary_time
