import C30RSeatEndsTheSameOriginalCountedZeroGravityExponentialHasItsRealNormalizedDensityRadialEndModelOnEveryTimeRadiusAndAngularTangentPairR2
import C30RTod5TheNormalizedDensityTimeAndLogDepthHaveOneTrueScaledGaussianLinearFrameAndItsExactDiagonalModelR3
import C30RTod5TheActualNormalizedDensityClockHasItsExactNegativeInverseSquareInTheOriginalGaussianSlotsR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap WedgeEdge C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase E
local notation "X" => SpaceTimeModel

private theorem c30rTod5_a_true_native_angular_linear_form_is_its_own_two_coordinate_evaluations
    (F:E→L[ℝ]ℝ)(w:E):F w=w.1*F (1,0)+w.2*F (0,1):=by
  have eq:w=w.1 • ((1,0):E)+w.2 • ((0,1):E):=by ext <;> simp
  calc
    F w=F (w.1 • ((1,0):E)+w.2 • ((0,1):E)):=congrArg F eq
    _=_:=by simp only [map_add,map_smul,smul_eq_mul]

/-- The squared norm used in the true electrovac balance is the same
dual inverse of precisely the two measured angular momentum slots. -/
theorem c30rTod5_the_actual_density_drift_norm_is_the_same_written_positive_screen_dual_norm_in_its_own_two_gaussian_angles
    {U:Set X}(A:ActualSmoothNHWrittenData U)(Γ:E→ℝ)(y:E) :
    let z:=chargedGaussianAngleInjection y
    let q:=fderiv ℝ Γ y
    chargedNativePhysicalDriftNorm A Γ y=c30rTod5WrittenPositiveScreenDualNormSq (A.a z) (A.b z) (A.c z)
      (Γ y*A.h₁ z+q (1,0)) (Γ y*A.h₂ z+q (0,1)) := by
  intro z q
  let h:=chargedNativePhysicalDriftOneForm A Γ y
  let d:=gncScreenDet (A.a z) (A.b z) (A.c z)
  have h₁:h (1,0)=Γ y*A.h₁ z+q (1,0):=by
    change (q+Γ y • chargedPhysicalDrift A z) (1,0)=_
    simp [chargedPhysicalDrift,chargedPhysicalPlaneForm,add_comm]
  have h₂:h (0,1)=Γ y*A.h₂ z+q (0,1):=by
    change (q+Γ y • chargedPhysicalDrift A z) (0,1)=_
    simp [chargedPhysicalDrift,chargedPhysicalPlaneForm,add_comm]
  let W:=chargedNativePhysicalDriftVector A Γ y
  have E₀:W=(((A.c z)*h (1,0)-(A.b z)*h (0,1))/d,
       ((A.a z)*h (0,1)-(A.b z)*h (1,0))/d):=rfl
  change h W=_
  rw [c30rTod5_a_true_native_angular_linear_form_is_its_own_two_coordinate_evaluations h W,E₀,←h₁,←h₂]
  dsimp only [c30rTod5WrittenPositiveScreenDualNormSq,d,Prod.fst,Prod.snd,div_eq_mul_inv]
  ring

theorem c30rTod5_the_same_eight_original_angular_fields_pay_the_exact_negative_normalized_density_price_at_every_time_in_the_chosen_limit
    {U:Set X}(A:ActualSmoothNHWrittenData U)(Γ:E→ℝ)(y:E)(r v:ℝ)(rp:0<r)(gp:0<Γ y)
    (angular:originalHorizonDataDependOnTheSameActualAngularPlane A)
    (balance:actualNativeHorizonWrittenBalance A Γ y= -1)
    (screen:0<gncScreenDet (A.a (chargedGaussianAngleInjection y)) (A.b (chargedGaussianAngleInjection y)) (A.c (chargedGaussianAngleInjection y))) :
    let z:=originalChargedNativePhaseVector (v,r,y)
    let cov:=c30rTod5PhysicalDensityClockCovector (Γ y) r (fderiv ℝ Γ y (1,0)) (fderiv ℝ Γ y (0,1))
    (A.metric z).det<0 ∧ r^2*c30rTod5ActualClockDualSquare (A.metric z) cov= -Γ y := by
  intro z cov
  let w:=chargedGaussianAngleInjection y
  have yread:chargedGaussianAngleProjection z=y:=by
    ext <;> simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
  have rr:axisRead 1 z=r:=by simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
  obtain ⟨f,h,k,p,q,s,_⟩:=angular z
  rw [yread] at f h k p q s
  have raw:A.metric z=gncMetricMat (r^2*A.ellV w) (r*A.h₁ w) (r*A.h₂ w) (A.a w) (A.b w) (A.c w):=by
    ext i j
    fin_cases i <;>fin_cases j <;>
      simp [ActualSmoothNHWrittenData.metric,actualNHTailMetric,gncWrittenMetric,gncMetricMat,rr,f,h,k,p,q,s,pow_two,mul_assoc,w]
  have B:Γ y*A.ellV w-c30rTod5WrittenPositiveScreenDualNormSq (A.a w) (A.b w) (A.c w)
      (Γ y*A.h₁ w+fderiv ℝ Γ y (1,0)) (Γ y*A.h₂ w+fderiv ℝ Γ y (0,1))/Γ y= -1:=by
    unfold actualNativeHorizonWrittenBalance at balance
    rw [c30rTod5_the_actual_density_drift_norm_is_the_same_written_positive_screen_dual_norm_in_its_own_two_gaussian_angles] at balance
    exact balance
  rw [raw]
  have det:(gncMetricMat (r^2*A.ellV w) (r*A.h₁ w) (r*A.h₂ w) (A.a w) (A.b w) (A.c w)).det=
      -(gncScreenDet (A.a w) (A.b w) (A.c w)):=gnc_actual_written_null_screen_metric_det _ _ _ _ _ _
  refine ⟨det.symm ▸ neg_lt_zero.mpr screen,?_⟩
  exact c30rTod5_the_original_minus_one_screen_balance_pays_the_exact_negative_density_clock_square_in_its_actual_limit
    r (A.ellV w) (A.h₁ w) (A.h₂ w) (A.a w) (A.b w) (A.c w) (Γ y)
      (fderiv ℝ Γ y (1,0)) (fderiv ℝ Γ y (0,1)) rp screen.ne' gp B

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_density_drift_norm_is_the_same_written_positive_screen_dual_norm_in_its_own_two_gaussian_angles
#print axioms EMClassification.Tod4.c30rTod5_the_same_eight_original_angular_fields_pay_the_exact_negative_normalized_density_price_at_every_time_in_the_chosen_limit
