import C30RTod5TheVerySamePhysicalHarmonicMetricHasOneJointTrueCartesianCtwoErrorOnEveryLateCenteredBuffer
import C30RTod5TheSameSixteenPhysicalScalarJetPricesGiveFullCartesianMatrixDerivativeAndItsLipschitzRateR3
import Mathlib.Analysis.Normed.Operator.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => (Ix4→Ix4→ℝ)
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- This is the genuine uncut harmonic ADM tensor in the same
Cartesian affine rescaling as the old graph. Both its full
matrix derivative and the Lipschitz price of that derivative
are linear in the original cofinal inverse radius. -/
theorem c30rTod5_the_old_ADM_harmonic_tensor_on_each_actual_centered_buffer_controls_its_full_native_matrix_and_first_derivative_by_the_same_linear_tail_price
    (N:RestActualOriginalPhysicalEndReceipt H τ):
    ∃R≥1,∃A≥0,∀q:V,R<‖q‖→
      let e:=‖q‖/128
      let B:V→Mat:=fun x:V=>N.A.toPhysicalChart.metric
        (restTimeWrittenSlice τ (actualGraphOuterDilation q e x))
      let U:=ball (0:V) 64
      ContDiffOn ℝ ∞ B U ∧
      (∀x∈U,‖q‖/2<‖actualGraphOuterDilation q e x‖ ∧
        Matrix.transpose (B x)=B x ∧
        ‖B x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤A/‖q‖ ∧
        ‖fderiv ℝ B x‖≤A/‖q‖) ∧
      ∀x∈U,∀y∈U,‖B x-B y‖≤(A/‖q‖)*‖x-y‖ ∧
        ‖fderiv ℝ B x-fderiv ℝ B y‖≤(A/‖q‖)*‖x-y‖:=by
  obtain ⟨R,Rp,A,A0,price⟩:=
    c30rTod5_the_same_true_ADM_receipt_pays_one_joint_Ctwo_metric_error_before_any_logarithmic_or_graph_rechart H τ N
  refine ⟨R,Rp,9*A,by positivity,?_⟩
  intro q Q e B U
  let f:V→Mat:=c30rTod5ActualOldHarmonicFarSlotError H τ N q
  let a:=A/‖q‖
  have rp:0<‖q‖:=zero_lt_one.trans_le (Rp.trans Q.le)
  have ep:0<e:=div_pos rp (by norm_num)
  have a0:0≤a:=div_nonneg A0 rp.le
  have RF:∀x,B x=f x+(fun i j:Ix4=>originalRestFlatMetric i j):=by
    intro x
    funext i j
    let z:=restTimeWrittenSlice τ (actualGraphOuterDilation q e x)
    let t:=N.A.toPhysicalChart.metric z i j
    let F:=originalRestFlatMetric i j
    change t=(t-F)+F
    exact (sub_add_cancel t F).symm
  obtain ⟨_,fs,all⟩:=price q Q
  obtain ⟨F,F₁,F₂,F₃⟩:=
    c30rTod5_the_original_full_matrix_jet_pays_both_uniform_operator_norms_and_true_lipschitz_prices_from_its_own_scalar_slots
      f U isOpen_ball (convex_ball _ _) fs a a a0 a0
      (fun x X i j k=>(all x X i j).2.1 k) (fun x X i j k l=>(all x X i j).2.2 k l)
  have eqB:B=(fun x=>f x+(fun i j:Ix4=>originalRestFlatMetric i j)):=funext RF
  have BS:ContDiffOn ℝ ∞ B U:=eqB.symm ▸ (F.add contDiffOn_const)
  have DB(x:V)(X:x∈U):fderiv ℝ B x=fderiv ℝ f x:=by
    rw [eqB]
    exact (((F.contDiffAt (isOpen_ball.mem_nhds X)).differentiableAt (by simp)).hasFDerivAt.add_const
      (fun i j:Ix4=>originalRestFlatMetric i j)).fderiv
  have bnd(x:V)(X:x∈U):‖B x-(fun i j:Ix4=>originalRestFlatMetric i j)‖≤a:=by
    rw [RF x,add_sub_cancel_right]
    change ‖(fun i:Ix4=>fun j:Ix4=>f x i j)‖≤a
    refine (pi_norm_le_iff_of_nonneg a0).mpr (fun i=>(pi_norm_le_iff_of_nonneg a0).mpr ?_)
    intro j
    simpa only [Real.norm_eq_abs] using (all x X i j).1
  have R₃:3*a≤9*A/‖q‖:=by dsimp [a];rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by linarith) rp.le
  have R₉:9*a=9*A/‖q‖:=by dsimp [a];rw [mul_div_assoc]
  have near(x:V)(X:x∈U):‖q‖/2<‖actualGraphOuterDilation q e x‖:=by
    have hX:‖x‖<64:=by simpa only [U,mem_ball,dist_zero_right] using X
    have Eq:actualGraphOuterDilation q e x-e • x=q:=add_sub_cancel_right q _
    have L:‖q‖≤‖actualGraphOuterDilation q e x‖+e*‖x‖:=by
      conv_lhs=>rw [←Eq]
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos ep] using norm_sub_le (actualGraphOuterDilation q e x) (e • x)
    have s:e*‖x‖<‖q‖/2:=(mul_lt_mul_of_pos_left hX ep).trans_eq (by dsimp [e];ring)
    linarith only [L,s]
  refine ⟨BS,fun x X=>⟨near x X,N.A.toPhysicalChart.symmetric _,
    (bnd x X).trans ((by linarith only [a0]:a≤3*a).trans R₃),?_⟩,?_⟩
  · rw [DB x X]
    exact (F₁ x X).trans R₃
  · intro x X y Y
    rw [DB x X,DB y Y,RF x,RF y,add_sub_add_right_eq_sub,←R₉]
    exact ⟨(F₂ x X y Y).trans
      (mul_le_mul_of_nonneg_right (by linarith only [a0]) (norm_nonneg _)),F₃ x X y Y⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_ADM_harmonic_tensor_on_each_actual_centered_buffer_controls_its_full_native_matrix_and_first_derivative_by_the_same_linear_tail_price
