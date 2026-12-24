import C30RTod5TheTruePositiveGravityLogFrameHasItsOwnBoundedOriginalPhysicalGramAndExactSpacelikeThreeBlockR3
import C30RTod5AnyActualEndWriterWithItsOwnClockAdaptedLinearColumnsPaysTheOriginalMatchingConeAndDepthTogether
import C30RTod5TheOriginalTimelikeClockCovectorChoosesItsFutureSignFromOneActualNullGeneratorR2
import C30RSeatEndsOneActuallyCountedPositiveGravityEndOwnsItsFullOriginalStationaryLogarithmicTimeAndItsUniformlyFutureTemporalSharpPhysicalDualOverAllAnglesR2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix WedgeEdge C30RSeatEnds
open Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance Tod3.StationaryPrimitive
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "N" => C30RTod5GaussianChartModel

/-- At one genuine positive-gravity physical event the same actual log
clock already has its absolute inverse price. Its exact radial
coframe and the common angular spatial reserve pay the two relative
clock prices of the global matched time in that very same metric.
No coordinate Jacobian is bounded relative to an unrelated chart. -/
theorem c30rTod5_the_actual_positive_gravity_log_room_pays_its_same_affine_future_covector_and_both_relative_cone_prices
    (H:ClassificationInput (M:=M) (S:=S)) (I:SpaceTimeModel≃L[ℝ]N)
    (Y:SpaceTimeModel→M) (z:SpaceTimeModel) (t ℓ:M→ℝ)
    (κ σ ρ f h k p q s A d:ℝ) (kp:0<κ) (rp:0<ρ) (small:ρ≤1) (sig:σ^2=1)
    (A₀:0≤A) (dp:0<d) (rad:axisRead 1 z=κ*ρ^2/2)
    (reg:PhysicalRegularAt Y z)
    (rt:c30rTod5GaussianPositiveRawLogClock κ σ=ᶠ[𝓝 z](t∘Y))
    (rl:c30rTod5GaussianRawLogDepth=ᶠ[𝓝 z](ℓ∘Y))
    (screen:0<gncScreenDet p q s)
    (matrix:restMassActualNativeSpacetimeTensorPull Y H.g z=
      gncMetricMat (axisRead 1 z*(-2*κ+axisRead 1 z*f)) (axisRead 1 z*h) (axisRead 1 z*k) p q s)
    (rows:∀i j,|gncMetricMat f h k p q s i j|≤A)
    (sp:∀(b:ℝ)(y:ℝ×ℝ),d*‖(b,y)‖^2≤
      (1+ρ^2*f/4)*b^2+ρ*b*(h*y.1+k*y.2)+(p*y.1^2+2*q*y.1*y.2+s*y.2^2))
    (price:original_positive_clock_price H t κ (1/(2*κ^2)) (axisRead 1 z) (Y z))
    (tip:FutureCausal H.g H.timeDirection (Y z) (mfderiv STModel STModel Y z (-σ • eAxis 1))) :
    let U := (1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
    let P := κ^2+1+A+(1+|κ|)^2*A
    let b := (1+3*(16*P)/d)⁻¹/U
    ContMDiffAt STModel RModel ∞ t (Y z) ∧ ContMDiffAt STModel RModel ∞ ℓ (Y z) ∧
      (∀ v,FutureCausal H.g H.timeDirection (Y z) v→0<actualStationaryRealTangent (mfderiv STModel RModel t (Y z) v)) ∧
      ∃ W:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        let T := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W t) 0
        let L := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W ℓ) 0
        0<b ∧ 0<2*U ∧ Metric.ball T (b*‖T‖)⊆H.actualGraphOwnScaledTemporalCone (Y z) W ∧ ‖L‖≤(2*U)*‖T‖ := by
  intro U P b
  let J : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel Y z
  let L₀:=c30rTod5PositiveGaussianRelativeFrame κ σ ρ
  let L:=J.comp L₀
  let B:N→L[ℝ]N→L[ℝ]ℝ := (H.g (Y z)).bilinearComp L L
  let dt : SpaceTimeModel→L[ℝ]ℝ := mfderiv STModel RModel t (Y z)
  let dl : SpaceTimeModel→L[ℝ]ℝ := mfderiv STModel RModel ℓ (Y z)
  obtain ⟨bite,_,smoothL,readT,readL,rTip,_⟩:=
    c30rTod5_the_actual_positive_gravity_log_clock_and_original_log_depth_read_one_invertible_physical_frame κ σ ρ kp rp sig z rad
  have det:IsUnit (restMassActualNativeSpacetimeTensorPull Y H.g z).det := by
    rw [matrix,gnc_actual_written_null_screen_metric_det]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr screen.ne')
  obtain ⟨ls,_,_,_⟩ :=
    the_material_coordinate_expression_of_a_true_physical_clock_gives_its_actual_smooth_spacetime_germ_and_the_identical_squared_norm_of_its_physical_metric_dual
      H Y z ℓ c30rTod5GaussianRawLogDepth smoothL reg rl det
  obtain ⟨ts,V,Vread,VP⟩:=price
  have clock : fderiv ℝ (c30rTod5GaussianPositiveRawLogClock κ σ) z=dt.comp J := by
    have e:=rt.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp z (ts.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at e
    exact e
  have depth : fderiv ℝ c30rTod5GaussianRawLogDepth z=dl.comp J := by
    have e:=rl.mfderiv_eq (I:=STModel) (I':=RModel)
    rw [mfderiv_comp z (ls.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at e
    exact e
  have neg : H.g (Y z) V V<0 := by
    have a := (abs_lt.mp VP).2
    have h : 1/(2*κ^2)<1/κ^2 := by
      have H := inv_pos.mpr (sq_pos_of_pos kp)
      rw [one_div,one_div,mul_inv]
      linarith only [H]
    have neg0 : (2*axisRead 1 z/κ)*H.g (Y z) V V<0 := by linarith only [a,h]
    have R:0<axisRead 1 z := by rw [rad];positivity
    exact neg_of_mul_neg_right neg0 (div_nonneg (mul_nonneg zero_le_two R.le) kp.le)
  have tip' : 0<dt (J (-σ • eAxis 1)) := by
    rw [clock] at rTip
    exact rTip
  have future : ∀ v,FutureCausal H.g H.timeDirection (Y z) v→0<dt v :=
    c30rTod5_one_genuine_future_null_column_orients_the_whole_dual_cone_of_its_same_original_timelike_clock
      H (Y z) dt V (J (-σ • eAxis 1)) Vread neg tip tip'
  have jbi : Bijective J :=
    ⟨reg.2,(LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp reg.2⟩
  obtain ⟨norm,met⟩:=
    c30rTod5_the_actual_nondegenerate_gaussian_frame_has_its_literal_original_spatial_quadratic_and_uniform_full_norm
      H.g Y z κ σ ρ f h k p q s A kp rp small sig A₀ rad matrix rows
  have bg(w:ℝ×(ℝ×ℝ)) : d*‖w‖^2≤B (0,w) (0,w) := by
    rw [show B (0,w) (0,w)=_ from met w.1 w.2]
    exact sp w.1 w.2
  have dT(w:N):dt (L w)=ρ⁻¹*w.1 := by
    rw [clock] at readT
    exact readT w
  have dL(w:N):dl (L w)=(-2*ρ⁻¹)*w.2.1 := by
    rw [depth] at readL
    exact readL w
  have ln : ‖dl.comp L‖≤2*ρ⁻¹ := by
    apply (dl.comp L).opNorm_le_bound (by positivity)
    intro w
    rw [ContinuousLinearMap.comp_apply,dL,Real.norm_eq_abs,abs_mul]
    have g : |w.2.1|≤‖w‖ := by
      rw [←Real.norm_eq_abs]
      exact (le_max_left ‖w.2.1‖ ‖w.2.2‖).trans (le_max_right ‖w.1‖ ‖w.2‖)
    rw [neg_mul,abs_neg,abs_of_nonneg (by positivity : 0≤2*ρ⁻¹)]
    exact mul_le_mul_of_nonneg_left g (by positivity)
  let E := (LinearEquiv.ofBijective L₀.toLinearMap bite).toContinuousLinearEquiv
  have P₀:0≤16*P := by dsimp only [P];positivity
  obtain ⟨W,bp,rp',C,R⟩ :=
    c30rTod5_the_actual_original_clock_adapted_columns_use_their_own_scaled_relative_price_after_centering_the_same_material_writer
      H I Y z (reg.1.mdifferentiableAt (by simp)) jbi E t ℓ
      (ts.mdifferentiableAt (by simp)) (ls.mdifferentiableAt (by simp))
      ρ⁻¹ d (16*P) 2 (inv_pos.mpr rp) dp P₀ zero_lt_two norm bg dT ln future
  exact ⟨ts,ls,fun v h=>future v h,W,bp,rp',C,R⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_gravity_log_room_pays_its_same_affine_future_covector_and_both_relative_cone_prices
