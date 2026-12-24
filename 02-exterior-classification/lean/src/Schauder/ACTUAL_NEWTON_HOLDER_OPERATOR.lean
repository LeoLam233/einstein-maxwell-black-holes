import TOD4_SCHAUDER_NEWTON_ACTUAL_COMPENSATED_SUP_R6
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_HOLDER_STRONG_L2_R2
/-! Uniform norm for the compensated Newton Hessian on a fixed
true support. The estimate is an actual same-source implication
for bounded C^α scalar data and all nine matrix outputs. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def actualNewtonScalarHolderBound (α C : ℝ) (u : SpaceModel→ℝ) : Prop :=
  (∀ x,|u x|≤C) ∧ ∀ x y,|u x-u y|≤C*‖x-y‖^α

theorem actualNewton_scalarHolder_continuous
    (u : SpaceModel→ℝ) (α C : ℝ) (hα : 0<α)
    (H : ∀ x y,|u x-u y|≤C*‖x-y‖^α) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have N : ContinuousAt (fun y : SpaceModel=>‖y-x‖) x := (continuous_id.sub continuous_const).norm.continuousAt
  have J : Tendsto (fun y : SpaceModel=>C*‖y-x‖^α) (𝓝 x) (𝓝 0) := by
    have E := (N.rpow_const (Or.inr hα.le)).tendsto.const_mul C
    simpa only [sub_self,norm_zero,Real.zero_rpow hα.ne',mul_zero] using E
  filter_upwards [J (Iio_mem_nhds hε)] with y hy
  rw [Real.dist_eq]
  exact (H y x).trans_lt hy

theorem actualNewton_fixed_support_bounded_Holder_matrix
    (S α : ℝ) (hα : 0<α) (hα₁ : α<1) :
    ∃ D≥0,∀ (u : SpaceModel→ℝ) (C : ℝ),0≤C →
      actualNewtonScalarHolderBound α C u → tsupport u⊆closedBall (0:SpaceModel) S →
      actualNewtonHolderMatrixBound α (D*C) (actualNewtonCompensatedHessian u) := by
  let V := ((volume : Measure SpaceModel) (closedBall (0:SpaceModel) S)).toReal
  let D₀ := 4*((2:ℝ)^α/α)+4*graphNewtonScale*V+1/3
  let D₁ := actualNewtonHolderSeminormConstant α+32*graphNewtonScale*(4*Real.pi)
  let D := max D₀ D₁
  have κ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have h₀ : 0≤D₀ := by dsimp [D₀,V]; positivity
  refine ⟨D,h₀.trans (le_max_left _ _),?_⟩
  intro u C hC H supp
  have hu := actualNewton_scalarHolder_continuous u α C hα H.2
  have hc : HasCompactSupport u := (isCompact_closedBall (0:SpaceModel) S).of_isClosed_subset isClosed_closure supp
  have m := actualNewton_L1_source_on_fixed_support u hu S C hC H.1 supp
  constructor
  · intro x i j
    have W := actualNewton_compensated_Hessian_supremum u hu hc α C C hα hC H.1 hC H.2 x i j
    refine W.trans ((add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left m (by positivity))) le_rfl).trans ?_)
    have q : 4*C*((2:ℝ)^α/α)+4*graphNewtonScale*(C*V)+C/3=D₀*C := by unfold D₀; ring
    rw [q]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hC
  · intro x y i j
    have W := actualNewton_compensated_Hessian_holder u hu S α C C hα hα₁ hC H.1 hC H.2 supp x (y-x) i j
    rw [show x+(y-x)=y by abel] at W
    have E : (actualNewtonHolderSeminormConstant α*C+32*graphNewtonScale*(4*Real.pi)*C)=D₁*C := by
      unfold D₁
      ring
    rw [E,show y-x= -(x-y) by abel,norm_neg] at W
    exact W.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)
      (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_scalarHolder_continuous
#print axioms EMClassification.Tod4.actualNewton_fixed_support_bounded_Holder_matrix
