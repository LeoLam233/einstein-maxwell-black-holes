import TOD2_CORNER_GNC_ACTUAL_INVERSE_RADIAL_LEADING_FACTORS_R2
import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- The literal covector of v+a/r in the original Gaussian chart. Its
sign is reversed as a whole if the physical material time is reversed. -/
def c30rTod5GaussianPowerClockCovector (a r : ℝ) : Ix4→ℝ :=
  fun i=>if i=0 then 1 else if i=1 then -a/r^2 else 0

/-- An exact inverse row computation in the unmodified physical metric.
No auxiliary positive density or normal form of the angular drift is
used. The extra factor r² accounts for the genuine original coordinate. -/
theorem c30rTod5_the_original_gaussian_inverse_reads_the_same_power_clock_exactly
    (r f h₂ h₃ p q s a : ℝ) (hr : 0<r) (den : gncScreenDet p q s≠0) :
    let G := gncMetricMat (r^2*f) (r*h₂) (r*h₃) p q s
    r^2*c30rTod5ActualClockDualSquare G (c30rTod5GaussianPowerClockCovector a r)
      = -2*a+a^2*gncActualRadialQuadratic f h₂ h₃ p q s := by
  intro G
  unfold c30rTod5ActualClockDualSquare frameTwoEval
  rw [show G⁻¹=gncInvMat (r^2*f) (r*h₂) (r*h₃) p q s from
    gnc_true_matrix_inverse _ _ _ _ _ _ den]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,c30rTod5GaussianPowerClockCovector,
    gncInvMat,gncActualRadialQuadratic,gncActualShift2,gncActualShift3]
  field_simp [ne_of_gt hr,den] <;> ring

/-- One small constant, chosen once for the original strictly positive
Gaussian tail, makes its original time plus a/r uniformly temporal in
inverse-square scale. This is the temporal estimate required for the
clock matching even when the later positive density is not yet chosen. -/
theorem c30rTod5_the_original_zero_gravity_gaussian_inverse_has_a_uniform_negative_clock_square_before_normalizing_the_near_horizon_screen
    {X : Type*} (r f h₂ h₃ p q s : X→ℝ) (L : ℝ)
    (pos : ∀ x,0<r x) (screen : ∀ x,0<gncScreenDet (p x) (q x) (s x))
    (bound : ∀ x,gncActualRadialQuadratic (f x) (h₂ x) (h₃ x) (p x) (q x) (s x)≤L) :
    ∃ a>0, a≤1 ∧ ∀ x,
      let G := gncMetricMat ((r x)^2*f x) (r x*h₂ x) (r x*h₃ x) (p x) (q x) (s x)
      r x^2*c30rTod5ActualClockDualSquare G (c30rTod5GaussianPowerClockCovector a (r x))≤-a := by
  let B := max L 0
  have B₀ : 0≤B := le_max_right _ _
  let a := (1:ℝ)/(1+B)
  have aa : 0<1+B := by positivity
  have ap : 0<a := div_pos zero_lt_one aa
  have a1 : a≤1 := (div_le_iff₀ aa).2 (by linarith only [B₀])
  have aB : a*B≤1 := by
    dsimp only [a]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ aa).2 (by linarith only)
  refine ⟨a,ap,a1,?_⟩
  intro x G
  rw [c30rTod5_the_original_gaussian_inverse_reads_the_same_power_clock_exactly
    (r x) (f x) (h₂ x) (h₃ x) (p x) (q x) (s x) a (pos x) (screen x).ne']
  have h := mul_le_mul_of_nonneg_left ((bound x).trans (le_max_left L 0)) (sq_nonneg a)
  have l := mul_le_mul_of_nonneg_left aB ap.le
  nlinarith only [h,l]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_gaussian_inverse_reads_the_same_power_clock_exactly
#print axioms EMClassification.Tod4.c30rTod5_the_original_zero_gravity_gaussian_inverse_has_a_uniform_negative_clock_square_before_normalizing_the_near_horizon_screen