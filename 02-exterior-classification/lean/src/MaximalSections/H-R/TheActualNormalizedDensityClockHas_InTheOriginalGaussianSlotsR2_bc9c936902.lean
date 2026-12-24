import C30RTod5TheOriginalDegenerateGaussianTubeHasAnAbsoluteTemporalClockWithoutAnAuxiliaryAngularDensity

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- Literal local covector of the one normalized physical clock
v+Γ(y)/r. The last two entries are the derivatives of that very Γ. -/
def c30rTod5PhysicalDensityClockCovector (Γ r α β : ℝ) : Ix4→ℝ :=
  ![1,-Γ/r^2,α/r,β/r]

def c30rTod5WrittenPositiveScreenDualNormSq (p q s u v : ℝ) : ℝ :=
  (s*u^2-2*q*u*v+p*v^2)/gncScreenDet p q s

/-- Rescaling the real radial coordinate cancels all apparent poles.
The square involving Γh+dΓ is taken with the very same angular Gram. -/
theorem c30rTod5_the_true_density_corrected_gaussian_clock_and_its_own_angular_differential_have_this_exact_inverse_square
    (r f h k p q s Γ α β:ℝ)(rp:0<r)(δ:gncScreenDet p q s≠0) :
    r^2*c30rTod5ActualClockDualSquare (gncMetricMat (r^2*f) (r*h) (r*k) p q s)
      (c30rTod5PhysicalDensityClockCovector Γ r α β) =
      -2*Γ-Γ^2*f+c30rTod5WrittenPositiveScreenDualNormSq p q s (Γ*h+α) (Γ*k+β) := by
  unfold c30rTod5ActualClockDualSquare frameTwoEval
  rw [gnc_true_matrix_inverse _ _ _ _ _ _ δ]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,c30rTod5PhysicalDensityClockCovector,
    c30rTod5WrittenPositiveScreenDualNormSq,gncInvMat]
  field_simp [rp.ne',δ] <;> ring

/-- The original local balance A₀=-1 gives the strict price -Γ.
No positivity of the stationary coordinate vector is used. -/
theorem c30rTod5_the_original_minus_one_screen_balance_pays_the_exact_negative_density_clock_square_in_its_actual_limit
    (r f h k p q s Γ α β:ℝ)(rp:0<r)(δ:gncScreenDet p q s≠0)(gp:0<Γ)
    (balance:Γ*f-c30rTod5WrittenPositiveScreenDualNormSq p q s (Γ*h+α) (Γ*k+β)/Γ= -1) :
    r^2*c30rTod5ActualClockDualSquare (gncMetricMat (r^2*f) (r*h) (r*k) p q s)
      (c30rTod5PhysicalDensityClockCovector Γ r α β)= -Γ := by
  rw [c30rTod5_the_true_density_corrected_gaussian_clock_and_its_own_angular_differential_have_this_exact_inverse_square
    r f h k p q s Γ α β rp δ]
  let x:=c30rTod5WrittenPositiveScreenDualNormSq p q s (Γ*h+α) (Γ*k+β)
  change Γ*f-x/Γ= -1 at balance
  have H':Γ^2*f-x= -Γ:=by
    calc
      Γ^2*f-x=Γ*(Γ*f-x/Γ):=by field_simp [gp.ne'] <;> ring
      _= -Γ:=by rw [balance]; ring
  change -2*Γ-Γ^2*f+x= -Γ
  linarith only [H']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_density_corrected_gaussian_clock_and_its_own_angular_differential_have_this_exact_inverse_square
#print axioms EMClassification.Tod4.c30rTod5_the_original_minus_one_screen_balance_pays_the_exact_negative_density_clock_square_in_its_actual_limit
