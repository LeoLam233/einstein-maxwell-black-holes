import C30RTod5TheActualExtremeEndSwitchUsesItsOwnScaledOriginalCorotatingTimeAndExactlyCancelsBothRealAngularDriftsR3
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

/-- The actual charged cylindrical switch is compared in the very same physical scaled corotating room. This retains the true tangential correction on every coordinate leg. -/
theorem c30rTod5_the_same_extreme_stationary_writer_reads_the_full_native_metric_in_its_actual_compensated_cylindrical_travel_frame
    {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    (g:MetricField M)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ r d dr:ℝ)
    (rp:0<r)(dn:dr≠0)(rad:ℝ→ℝ)(rr:rad d=r)(rs:HasDerivAt rad dr d)
    (θ W₀:Ω)(P:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)
    (pd:HasFDerivAt P DP (0,θ))(pz:∀ᶠ y in 𝓝 θ,P (0,y)=y)
    (X V:E→M) :
    let x:=actualAxisRepack.symm (0,L (d,θ))
    let a:=c30rTod5CanonicalTravelSlots.symm (0,1,θ)
    let F:=c30rTod5LiteralExtremeSwitchScaledChart L σ r rad P
    let Z:=DP (1,0)+(σ*r) • W₀
    let J:=c30rTod5PhysicalCapTravelFrame L r⁻¹ (dr⁻¹*r) 1
      (inv_ne_zero rp.ne') (mul_ne_zero (inv_ne_zero dn) rp.ne') one_ne_zero Z
    let B:=actualChartJacobian J (0:E)
    let C (w:E):E:=c30rTod5CanonicalTravelSlots.symm (σ*w 0,w 1,(w 2,w 3)-(σ*w 0) • W₀)
    (V=ᶠ[𝓝 x] (X∘F)) → MDifferentiableAt STModel STModel X a →
      B.transpose*(restMassActualNativeSpacetimeTensorPull V g x)*B=
      fun i j=>chartB (restMassActualNativeSpacetimeTensorPull X g) a (C (eAxis i)) (C (eAxis j)) :=by
  intro x a F Z J B C eq xs
  obtain ⟨F₀,Fd,Fleg⟩:=
    c30rTod5_the_extreme_switch_scale_derivative_has_the_true_signed_time_the_literal_radius_and_the_same_moving_angle
      L σ r d dr rp dn rad rr rs θ W₀ P DP pd pz
  have ax: F x=a:=F₀
  have xs':MDifferentiableAt STModel STModel X (F x):=ax.symm ▸ xs
  have Vd:=eq.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp x xs' Fd.mdifferentiableAt,mfderiv_eq_fderiv] at Vd
  let Lg:Cov2:=restMassActualNativeSpacetimeTensorPull X g
  let v(i:Ix4):E:=C (eAxis i)
  have leg(i:Ix4):fderiv ℝ F x (J (eAxis i))=v i:=Fleg (eAxis i)
  have vv(i:Ix4):mfderiv STModel STModel V x (J (eAxis i))=
      mfderiv STModel STModel X a (v i):=by
    rw [Vd]
    change mfderiv STModel STModel X (F x) (fderiv ℝ F x (J (eAxis i)))=_
    rw [leg,ax]
  have law:∀u v:E,∀ G:Matrix Ix4 Ix4 ℝ,
    actualFillingPair4 (B.transpose*G*B) u v=actualFillingPair4 G (J u) (J v):=
    (c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
      L r⁻¹ (dr⁻¹*r) 1 (inv_ne_zero rp.ne') (mul_ne_zero (inv_ne_zero dn) rp.ne') one_ne_zero Z).2.2.2
  ext i j
  rw [←c30rTod5_true_written_pair_on_basis_columns (B.transpose*(restMassActualNativeSpacetimeTensorPull V g x)*B) i j,law]
  have pair:∀u v:E,actualFillingPair4 (restMassActualNativeSpacetimeTensorPull V g x) v u=
      chartB (restMassActualNativeSpacetimeTensorPull V g) x u v:=by
    intro u v
    rw [chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pair,Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings]
  change g (V x) (mfderiv STModel STModel V x (J (eAxis i))) (mfderiv STModel STModel V x (J (eAxis j))) =
    chartB Lg a (v i) (v j)
  have point:V x=X a:=eq.eq_of_nhds.trans (congrArg X ax)
  rw [vv i,vv j,point]
  exact (Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
    g X a (v i) (v j)).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_extreme_stationary_writer_reads_the_full_native_metric_in_its_actual_compensated_cylindrical_travel_frame
