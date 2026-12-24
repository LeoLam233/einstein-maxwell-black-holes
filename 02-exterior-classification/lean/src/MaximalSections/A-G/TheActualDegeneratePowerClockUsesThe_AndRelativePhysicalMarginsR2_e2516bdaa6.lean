import C30RTod5TheActualDegenerateGaussianRoomGivesItsSameSmoothPositiveClockAndBothOriginalPhysicalCovectorsR3
import C30RTod5TheSameActualDegenerateGaussianGramHasItsExactBoundedAndCoercivePhysicalClockFrameR4
import C30RTod5OneActualPowerClockUsesTheSameCoefficientForItsUniformInverseAndSpatialConePrices
import C30RTod5TheActualGaussianPowerClockAndLogRadiusPayTheirRelativeApertureInOneOriginalPhysicalCoframeR3
import C30RTod5TheActualFourNativeMetricRowsGiveTheirOwnUniformBilinearBoundWithoutChangingTheCoframe
import TOD2_CORNER_GNC_ACTUAL_ADAPTED_NULL_SCREEN_FRAME

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric WedgeEdge C30RSeatEnds
open Tod3.StationaryPrimitive Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "N" => C30RTod5GaussianChartModel
local notation "E" => ℝ×(ℝ×ℝ)

private theorem samePowerColumnsLinearBound (a σ : ℝ) (a₀ : 0≤a) (a₁ : a≤1) (σ₂ : σ^2=1) :
    ∀ v : N,∀ i,|c30rTod5GaussianClockWrittenColumns a σ v i|≤2*‖v‖ := by
  have S : |σ|=1 := by
    have e : |σ|^2=1 := (sq_abs σ).trans σ₂
    have h : (|σ|-1)*(|σ|+1)=0 := by nlinarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  intro v i
  have T : |v.1|≤‖v‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact le_max_left _ _
  have R : |v.2.1|≤‖v‖ := by
    have c : ‖v.2.1‖≤‖v.2‖ := le_max_left _ _
    exact (Real.norm_eq_abs _ ▸ c).trans (le_max_right ‖v.1‖ ‖v.2‖)
  have A : |v.2.2.1|≤‖v‖ := by
    have h : ‖v.2.2.1‖≤‖v.2.2‖ := le_max_left _ _
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right ‖v.2.1‖ ‖v.2.2‖).trans (le_max_right ‖v.1‖ ‖v.2‖))
  have B : |v.2.2.2|≤‖v‖ := by
    have h : ‖v.2.2.2‖≤‖v.2.2‖ := le_max_right _ _
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right ‖v.2.1‖ ‖v.2.2‖).trans (le_max_right ‖v.1‖ ‖v.2‖))
  have one : ‖v‖≤2*‖v‖ := by linarith only [norm_nonneg v]
  fin_cases i
  · change |σ*v.1+a*v.2.1|≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,S,one_mul,abs_of_nonneg a₀,two_mul]
    exact add_le_add T ((mul_le_of_le_one_left (abs_nonneg _) a₁).trans R)
  · exact R.trans one
  · exact A.trans one
  · exact B.trans one

/-- All four-pointwise clock properties are produced in the same original
zero-gravity Gaussian chart from its six measured slots. The common
positive coefficient is selected from the compact screen estimates
before defining the global physical time. No substitute metric and no
auxiliary near-horizon elliptic density enters these estimates. -/
theorem c30rTod5_the_actual_degenerate_physical_room_pays_both_clock_margins_with_the_one_common_power_coefficient
    (H:ClassificationInput (M:=M) (S:=S)) (I:SpaceTimeModel≃L[ℝ]N)
    (Y:SpaceTimeModel→M) (z:SpaceTimeModel) (t ℓ:M→ℝ)
    (a σ f k₁ k₂ p q s L A d:ℝ) (ap:0<a) (a₁:a≤1) (σ₂:σ^2=1)
    (rp:0<axisRead 1 z) (r₁:axisRead 1 z≤1) (A₀:0≤A) (dp:0<d)
    (reg:PhysicalRegularAt Y z)
    (readT:c30rTod5GaussianRawPowerClock a σ=ᶠ[𝓝 z](t∘Y))
    (readR:c30rTod5GaussianRawLogDepth=ᶠ[𝓝 z](ℓ∘Y))
    (screen:0<gncScreenDet p q s)
    (res:gncActualRadialQuadratic f k₁ k₂ p q s≤L) (aL:a*max L 0≤1)
    (rows:∀ i j,|gncMetricMat f k₁ k₂ p q s i j|≤A)
    (lower:∀ (b:ℝ) (y:ℝ×ℝ),d*‖(b,y)‖^2 ≤ (2*a+a^2*f)*b^2+
      2*a*b*(k₁*y.1+k₂*y.2)+(p*y.1^2+2*q*y.1*y.2+s*y.2^2))
    (raw:restMassActualNativeSpacetimeTensorPull Y H.g z=
      gncMetricMat ((axisRead 1 z)^2*f) (axisRead 1 z*k₁) (axisRead 1 z*k₂) p q s)
    (futureR:FutureCausal H.g H.timeDirection (Y z) (mfderiv STModel STModel Y z (-σ • eAxis 1))) :
    let r := axisRead 1 z
    let U := (1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
    let c := (1+3*(16*A*2^2)/d)⁻¹/U
    ContMDiffAt STModel RModel ∞ t (Y z) ∧ ContMDiffAt STModel RModel ∞ ℓ (Y z) ∧
    (∀ v,FutureCausal H.g H.timeDirection (Y z) v→0<actualStationaryRealTangent (mfderiv STModel RModel t (Y z) v)) ∧
    (r^2*c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
      (c30rTod5GaussianPowerClockCovector a r)≤-a) ∧
    ∃ W:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let T := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W t) 0
      let R := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W ℓ) 0
      0<c ∧ 0<U ∧ Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone (Y z) W ∧ ‖R‖≤U*‖T‖ := by
  intro r U c
  have rread : axisRead 1 z=r := rfl
  have det : IsUnit ((restMassActualNativeSpacetimeTensorPull Y H.g z).det) := by
    rw [raw,gnc_actual_written_null_screen_metric_det]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr screen.ne')
  have price : r^2*c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
      (c30rTod5GaussianPowerClockCovector a r)≤-a := by
    rw [raw,rread]
    exact c30rTod5_the_prescribed_common_power_clock_coefficient_has_the_exact_uniform_negative_inverse_square
      r f k₁ k₂ p q s a L rp screen ap.le res aL
  obtain ⟨T,D,readt,readd,F⟩:=
    c30rTod5_the_original_positive_radius_power_clock_has_its_true_smooth_physical_germ_and_exact_future_cone
      H Y z t ℓ a σ ap σ₂ rp reg readT readR det price futureR
  let J : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel Y z
  let B₀ := c30rTod5GaussianNativeClockFrame a σ r
  let g : SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ := H.g (Y z)
  let B : N→L[ℝ]N→L[ℝ]ℝ := g.bilinearComp (J.comp B₀) (J.comp B₀)
  have col (w:N) : B₀ w=c30rTod5GaussianSpatialTemporalColumns a σ r w :=
    c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns a σ r w
  obtain ⟨whole,space⟩:=
    c30rTod5_the_literal_gaussian_metric_shape_in_its_actual_power_clock_columns_has_the_unscaled_positive_screen_and_same_radial_spatial_gap
       H.g Y z r a σ f k₁ k₂ p q s rp raw
  have exactB (u v:N) : B u v=frameTwoEval (gncMetricMat f k₁ k₂ p q s)
      (c30rTod5GaussianClockWrittenColumns a σ u) (c30rTod5GaussianClockWrittenColumns a σ v) := by
    change H.g (Y z) (J (B₀ u)) (J (B₀ v))=_
    rw [col,col]
    exact whole u v
  have bd : ‖B‖≤16*A*(2:ℝ)^2 :=
    c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
      B _ _ A 2 A₀ (by norm_num) exactB rows (samePowerColumnsLinearBound a σ ap.le a₁ σ₂)
  have S (w:E) : d*‖w‖^2≤B (0,w) (0,w) := by
    change d*‖w‖^2≤H.g (Y z) (J (B₀ (0,w))) (J (B₀ (0,w)))
    rw [col]
    rw [show H.g (Y z) (J (c30rTod5GaussianSpatialTemporalColumns a σ r (0,w)))
      (J (c30rTod5GaussianSpatialTemporalColumns a σ r (0,w)))=_ from space w.1 w.2]
    exact lower w.1 w.2
  refine ⟨T,D,fun v V=>F v V,price,?_⟩
  exact c30rTod5_the_same_physical_power_clock_and_log_depth_pay_the_original_scaled_matching_aperture_in_their_actual_gaussian_room
    H I Y z a σ r d (16*A*2^2) σ₂ rp r₁ dp (by positivity) reg.1 reg.2 t ℓ
    (T.mdifferentiableAt (by simp)) (D.mdifferentiableAt (by simp)) bd S
    (fun w=>by change (mfderiv STModel RModel t (Y z)) (J (B₀ w))=_; rw [col]; exact readt w)
    (fun w=>by change (mfderiv STModel RModel ℓ (Y z)) (J (B₀ w))=_; rw [col]; exact readd w) F

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_degenerate_physical_room_pays_both_clock_margins_with_the_one_common_power_coefficient