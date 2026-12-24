import TOD4_SCHAUDER_NEWTON_ACTUAL_POLAR_POLE_R7
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_R3

/-! The weak unit point source holds for every C¹ compact test.
The actual gradient is locally integrable and the actual
derivative test has compact support, with no arbitrary cutoff
constants carried as assumptions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_gradient_pair_integrable
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ) :
    Integrable (graphNewtonGradientPair φ) volume := by
  have T (i : Ix3) : Integrable (fun x=>graphNewtonGradient x i * fderiv ℝ φ x (endUnitAxis i))
      (volume : Measure SpaceModel) := by
    have c : Continuous (fun x=>fderiv ℝ φ x (endUnitAxis i)) :=
      ((hφ.fderiv_right (m:=0) (by simp)).continuous).clm_apply continuous_const
    have s : HasCompactSupport (fun x=>fderiv ℝ φ x (endUnitAxis i)) :=
      hC.fderiv_apply ℝ _
    simpa only [smul_eq_mul] using LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (actualNewton_gradient_locally_integrable i) c s
  exact integrable_finsetSum _ (fun i _=>T i)

theorem actualNewton_weak_unit_pole
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ 1 φ) (hC : HasCompactSupport φ) :
    -(∫ x,graphNewtonGradientPair φ x)=φ 0 :=
  actualNewton_weak_unit_pole_of_integrable φ hφ hC (actualNewton_gradient_pair_integrable φ hφ hC)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_gradient_pair_integrable
#print axioms EMClassification.Tod4.actualNewton_weak_unit_pole
