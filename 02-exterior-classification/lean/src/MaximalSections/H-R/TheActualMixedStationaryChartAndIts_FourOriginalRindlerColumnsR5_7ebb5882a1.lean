import C30RTod5TheTimeOneTravelPhaseAndBothPhysicalScaleColumnsMakeOneExactInvertibleNativeSwitchFrameR2
import C30RTod5TheRealBalancedRindlerClockCancelsItsOwnStationaryAngularVelocityAndRetainsTheExactPhysicalRadialLegInTheTravelFrameR3
import C30RTod5TheSameActualMixedGramApproachesItsExactRindlerCapMatrixUniformlyOnEveryCompactSubroomR2
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "W" => (ℝ×ℝ×Ω)

private theorem c30rTod5_native_physical_pair_uses_the_same_two_bilinear_columns
    (g:Cov2)(z u v:SpaceTimeModel):
    actualFillingPair4 (g z) v u=chartB g z u v:=by
  rw [chartB_eval]
  unfold actualFillingPair4
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def c30rTod5AbsoluteStationarySignedTravelSlots (L:(ℝ×Ω)≃L[ℝ]SpaceModel) :
    SpaceTimeModel≃L[ℝ]W :=
  actualAxisRepack.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L.symm)

def c30rTod5LiteralSignedMixedRindlerTransition (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (κ:ℝ)(rad:ℝ→ℝ)(P:ℝ×Ω→Ω)(z:SpaceTimeModel):SpaceTimeModel :=
  let a:=c30rTod5AbsoluteStationarySignedTravelSlots L z
  c30rTod5CanonicalTravelSlots.symm (rad a.2.1*Real.exp (κ*a.1),
    rad a.2.1*Real.exp (-(κ*a.1)),P (a.1,a.2.2))

private theorem c30rTod5_mixed_rindler_travel_axes_are_the_literal_normal_and_screen_multipliers
    (κ:ℝ)(i:Ix4):
    let z:=eAxis i
    c30rTod5CanonicalTravelSlots.symm (κ*z 0+z 1,-(κ*z 0)+z 1,z 2,z 3)=
       c30rTod5MixedNativeTravelLeg κ i:=by
  intro z
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [z,c30rTod5CanonicalTravelSlots,c30rTod5MixedNativeTravelLeg,eAxis] <;> rfl

/-- At the actual zero-time event, the old stationary tensor pulled
by the same compensated time/radius frame is the original physical
Rindler tensor in its fixed positive-normal columns. The radial
derivative may have either sign, but must be the actual one at this
point of the signed chart. -/
theorem c30rTod5_the_actual_positive_mixed_writer_reads_its_same_normalized_raw_metric_with_no_angular_or_radial_reselection
    {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
    (g:MetricField M)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ r d dr:ℝ)(rp:0<r)(dr0:dr≠0)
    (rad:ℝ→ℝ)(hr:rad d=r)(rs:HasDerivAt rad dr d)
    (θ:Ω)(P:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)
    (ps:HasFDerivAt P DP (0,θ))(pz:∀ᶠ y:Ω in 𝓝 θ,P (0,y)=y)
    (X V:SpaceTimeModel→M) :
    let x:=actualAxisRepack.symm (0,L (d,θ))
    let a:=c30rTod5CanonicalTravelSlots.symm (r,r,θ)
    let F:=c30rTod5LiteralSignedMixedRindlerTransition L κ rad P
    let J:=c30rTod5PhysicalCapTravelFrame L r⁻¹ dr⁻¹ 1
      (inv_ne_zero rp.ne') (inv_ne_zero dr0) one_ne_zero (DP (1,0))
    let B:=actualChartJacobian J (0:SpaceTimeModel)
    (V=ᶠ[𝓝 x] (X∘F))→MDifferentiableAt STModel STModel X a→
    B.transpose*(restMassActualNativeSpacetimeTensorPull V g x)*B=
      c30rTod5MixedNativeTravelGram κ (restMassActualNativeSpacetimeTensorPull X g) a :=by
  intro x a F J B eq xs
  let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
  let N:=c30rTod5CanonicalTravelSlots
  let f(z:W):W:=(rad z.2.1*Real.exp (κ*z.1),rad z.2.1*Real.exp (-(κ*z.1)),P (z.1,z.2.2))
  let C:=c30rTod5InputStationaryRindlerTravelFrame r dr (DP (1,0))
  have H:=c30rTod5_the_actual_balanced_normal_writer_and_its_true_stationary_angle_have_the_literal_rindler_travel_columns
    κ r d dr rp dr0 rad hr rs θ P DP ps pz
  have rx:R x=(0,(d,θ)):=by
    change ((actualAxisRepack x).1,L.symm (actualAxisRepack x).2)=_
    unfold x
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have fx:F x=a:=by
    change N.symm (f (R x))=N.symm (r,r,θ)
    rw [rx,show f (0,(d,θ))=(r,r,θ) from H.1]
  have fd₀:DifferentiableAt ℝ f (R x):=rx.symm ▸ H.2.1
  have der:HasFDerivAt F
    (N.symm.toContinuousLinearMap.comp ((fderiv ℝ f (R x)).comp R.toContinuousLinearMap)) x:=
    N.symm.toContinuousLinearMap.hasFDerivAt.comp x (fd₀.hasFDerivAt.comp x R.toContinuousLinearMap.hasFDerivAt)
  have cols(w:SpaceTimeModel):R (J w)=C (N w):=by
    change ((actualAxisRepack (J w)).1,L.symm (actualAxisRepack (J w)).2)=_
    rw [c30rTod5_actual_physical_compensated_frame_reads_the_four_literal_native_columns,
      ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
    rw [(c30rTod5_the_true_rindler_model_travel_frame_is_a_time_preserving_scaled_invertible_shear r dr rp.ne' dr0 (DP (1,0))).2]
    change (r⁻¹*w 0,dr⁻¹*w 1,(1:ℝ) • (w 2,w 3)-(r⁻¹*w 0) • DP (1,0))=
      (w 0/r,w 1/dr,(w 2,w 3)-(w 0/r) • DP (1,0))
    simp only [one_smul,div_eq_mul_inv,mul_comm]
  have leg(i:Ix4):fderiv ℝ F x (J (eAxis i))=c30rTod5MixedNativeTravelLeg κ i:=by
    rw [der.fderiv]
    change N.symm (fderiv ℝ f (R x) (R (J (eAxis i))))=_
    rw [cols,rx]
    have h := H.2.2 (N (eAxis i))
    change fderiv ℝ f (0,(d,θ)) (C (N (eAxis i)))=
      (κ*(eAxis i) 0+(eAxis i) 1,-(κ*(eAxis i) 0)+(eAxis i) 1,(eAxis i) 2,(eAxis i) 3) at h
    rw [h,c30rTod5_mixed_rindler_travel_axes_are_the_literal_normal_and_screen_multipliers]
  have xs':MDifferentiableAt STModel STModel X (F x):=fx.symm ▸ xs
  have Vd:=eq.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp x xs' der.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv] at Vd
  have bridge(i:Ix4):mfderiv STModel STModel V x (J (eAxis i))=
      mfderiv STModel STModel X (F x) (c30rTod5MixedNativeTravelLeg κ i):=by
    rw [Vd]
    change mfderiv STModel STModel X (F x) (fderiv ℝ F x (J (eAxis i)))=_
    rw [leg]
  have law:∀u v:SpaceTimeModel,∀A:Matrix Ix4 Ix4 ℝ,
    actualFillingPair4 (B.transpose*A*B) u v=actualFillingPair4 A (J u) (J v):=
    (c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
      L r⁻¹ dr⁻¹ 1 (inv_ne_zero rp.ne') (inv_ne_zero dr0) one_ne_zero (DP (1,0))).2.2.2
  ext i j
  rw [←c30rTod5_true_written_pair_on_basis_columns (B.transpose*(restMassActualNativeSpacetimeTensorPull V g x)*B) i j,law,
    c30rTod5_native_physical_pair_uses_the_same_two_bilinear_columns,
    Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings]
  change g (V x) (mfderiv STModel STModel V x (J (eAxis i))) (mfderiv STModel STModel V x (J (eAxis j))) =
    chartB (restMassActualNativeSpacetimeTensorPull X g) a (c30rTod5MixedNativeTravelLeg κ i) (c30rTod5MixedNativeTravelLeg κ j)
  have point : (X∘F) x=X a := congrArg X fx
  rw [bridge i,bridge j,eq.eq_of_nhds,point,fx,
    Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings] <;> rfl
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_mixed_writer_reads_its_same_normalized_raw_metric_with_no_angular_or_radial_reselection
