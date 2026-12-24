import C30RTod5TheActualOriginalStationarySectionPaysTheSpacelikeMeridianSquareInItsOwnRealRegularFiniteWriterR4

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

/-- A coordinate reserve controls the true operator norm in the
genuine four Euclidean writing directions. The constant accounts
for the whole actual axis frame, not just its two normal columns. -/
private theorem c30rTod5_four_native_axis_prices_control_the_whole_operator_norm
    {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (L:E→L[ℝ]F)(P:ℝ)(P0:0≤P)(price:∀i:Ix4,‖L (eAxis i)‖≤P):
    ‖L‖≤(∑i:Ix4,‖axisRead i‖)*P:=by
  apply ContinuousLinearMap.opNorm_le_bound L (mul_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg _)) P0)
  intro v
  have va:L v=∑i:Ix4,v i • L (eAxis i):=by
    conv_lhs => rw [←sum_smul_eAxis v]
    simp only [map_sum,map_smul]
  rw [va]
  calc
    _≤∑i:Ix4,‖v i • L (eAxis i)‖:=norm_sum_le _ _
    _≤∑i:Ix4,(‖axisRead i‖*‖v‖)*P:=by
      refine Finset.sum_le_sum (fun i _=>?_ )
      rw [norm_smul]
      exact mul_le_mul ((axisRead i).le_opNorm v) (price i) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=∑i:Ix4,(‖axisRead i‖*P)*‖v‖:=Finset.sum_congr rfl (fun i _=>by ring)
    _=(∑i:Ix4,‖axisRead i‖)*P*‖v‖:=by
      simp only [Finset.sum_mul]

/-- The genuine ordered native first and second words of one physical
coefficient provide the norm bounds of its own first and second
Fréchet derivatives, without a smoothness assumption in an extra
parameter such as the positive blowup scale. -/
theorem c30rTod5_the_same_true_four_axis_words_pay_the_entire_first_and_second_operator_derivative_norms
    (f:E→ℝ)(x:E)(fs:ContDiffAt ℝ ∞ f x)(P:ℝ)(P0:0≤P)
    (first:∀i:Ix4,|chartPartial f x i|≤P)
    (second:∀i j:Ix4,|chartPartial (fun u=>chartPartial f u j) x i|≤P):
    let A:=∑i:Ix4,‖axisRead i‖
    ‖fderiv ℝ f x‖≤A*P ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖≤A*(A*P):=by
  intro A
  have Ap:0≤A:=Finset.sum_nonneg (fun i _=>norm_nonneg _)
  have d:ContDiffAt ℝ (1:ℕ∞ω) (fderiv ℝ f) x:=
    (fs.of_le (show (1:ℕ∞ω)+1≤∞ by simp)).fderiv_right (m:=1) (by norm_num)
  let D:=fderiv ℝ (fderiv ℝ f) x
  have expand (i j:Ix4):D (eAxis i) (eAxis j)=chartPartial (fun u=>chartPartial f u j) x i:=by
    let L:=ContinuousLinearMap.apply ℝ ℝ (eAxis j)
    have h:HasFDerivAt (fun u=>chartPartial f u j) (L.comp D) x:=
      L.hasFDerivAt.comp x (d.differentiableAt one_ne_zero).hasFDerivAt
    unfold chartPartial
    exact (congrArg (fun T:E→L[ℝ]ℝ=>T (eAxis i)) h.fderiv).symm
  refine ⟨c30rTod5_four_native_axis_prices_control_the_whole_operator_norm (fderiv ℝ f x) P P0 ?_,?_⟩
  · intro i
    rw [Real.norm_eq_abs]
    change |chartPartial f x i|≤P
    exact first i
  · apply c30rTod5_four_native_axis_prices_control_the_whole_operator_norm D (A*P) (mul_nonneg Ap P0)
    intro i
    apply c30rTod5_four_native_axis_prices_control_the_whole_operator_norm (D (eAxis i)) P P0
    intro j
    rw [expand,Real.norm_eq_abs]
    exact second i j

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_four_axis_words_pay_the_entire_first_and_second_operator_derivative_norms
