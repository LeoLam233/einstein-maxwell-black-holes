import C30RTod5TheActualPositiveGaussianSwitchReadsTheTrueSameTimeAndRadialColumnsWithoutChangingItsPhysicalAngleR2
import C30RSeatEndsTheActualNondegenerateGaussianMetricInItsOwnScaledPhysicalTimeRadiusAndAngularCoframeFactorsEveryNormalAndAngularErrorAtExactlyItsNativeOrderR2
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

private theorem c30rTod5_gaussian_signed_coframe_is_the_same_three_native_columns_after_reversing_only_time
    (κ σ r:ℝ)(i:Ix4):
    let a:=positiveGaussianCoframeWriters κ r
    let s:ℝ:=if i=0 then σ else 1
    let w:=eAxis i
    c30rTod5CanonicalTravelSlots.symm (σ/r*w 0+(κ*r)⁻¹*w 1,κ*r*w 1,(w 2,w 3))=
      s • ∑ k:Ix4,a k i • eAxis k :=by
  intro a s w
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [a,w,s,positiveGaussianCoframeWriters,Fin.sum_univ_four,eAxis,c30rTod5CanonicalTravelSlots,div_eq_mul_inv] <;> rfl

private theorem c30rTod5_metric_on_these_two_native_gaussian_columns_reads_its_true_symmetric_congruence
    (g:Cov2)(x:E)(A:Matrix Ix4 Ix4 ℝ)(i j:Ix4)(a b:ℝ):
    chartB g x (a • ∑ k:Ix4,A k i • eAxis k) (b • ∑ k:Ix4,A k j • eAxis k)=
      a*b*(A.transpose*g x*A) i j :=by
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,chartB_axes,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- In a raw ordinary positive-gravity switch, the exact signed
normalized four-by-four Gram is the physical Gaussian Gram with
only its genuine material time orientation reversed if necessary.
It is not computed in a reselected horizon chart. -/
theorem c30rTod5_the_actual_positive_gaussian_signed_stationary_room_transfers_every_native_metric_entry_to_its_travel_frame
    {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    (g:MetricField M)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ σ r d dr:ℝ)
    (kp:0<κ)(rp:0<r)(dn:dr≠0)(rad:ℝ→ℝ)(rr:rad d=r)(rs:HasDerivAt rad dr d)
    (θ:Ω)(P:ℝ×Ω→Ω)(DP:(ℝ×Ω)→L[ℝ]Ω)
    (pd:HasFDerivAt P DP (0,θ))(pz:∀ᶠ y in 𝓝 θ,P (0,y)=y)
    (X V:E→M) :
    let x:=actualAxisRepack.symm (0,L (d,θ))
    let a:=c30rTod5CanonicalTravelSlots.symm (Real.log (Real.sqrt (κ/2)*r)/κ,κ/2*r^2,θ)
    let F:=c30rTod5LiteralOrdinaryPositiveGaussianSwitchChart L κ σ rad P
    let J:=c30rTod5PhysicalCapTravelFrame L r⁻¹ dr⁻¹ 1
      (inv_ne_zero rp.ne') (inv_ne_zero dn) one_ne_zero (DP (1,0))
    let B:=actualChartJacobian J (0:E)
    let C:=positiveGaussianCoframeWriters κ r
    let s (i:Ix4):ℝ:=if i=0 then σ else 1
    (V=ᶠ[𝓝 x] (X∘F)) → MDifferentiableAt STModel STModel X a →
      B.transpose*(restMassActualNativeSpacetimeTensorPull V g x)*B=
      fun i j=>s i*s j*(C.transpose*(restMassActualNativeSpacetimeTensorPull X g a)*C) i j :=by
  intro x a F J B C s eq xs
  obtain ⟨F₀,Fd,Fleg⟩:=
    c30rTod5_the_real_ordinary_positive_switch_writer_has_its_exact_compensated_native_gaussian_columns
      L κ σ r d dr kp rp dn rad rr rs θ P DP pd pz
  have ax: F x=a:=F₀
  have xs':MDifferentiableAt STModel STModel X (F x):=ax.symm ▸ xs
  have Vd:=eq.mfderiv_eq (I:=STModel) (I':=STModel)
  rw [mfderiv_comp x xs' Fd.mdifferentiableAt,mfderiv_eq_fderiv] at Vd
  let Lg:Cov2:=restMassActualNativeSpacetimeTensorPull X g
  let v(i:Ix4):E:=s i • ∑ k:Ix4,C k i • eAxis k
  have leg(i:Ix4):fderiv ℝ F x (J (eAxis i))=v i:=
    (Fleg (eAxis i)).trans (c30rTod5_gaussian_signed_coframe_is_the_same_three_native_columns_after_reversing_only_time κ σ r i)
  have vv(i:Ix4):mfderiv STModel STModel V x (J (eAxis i))=
      mfderiv STModel STModel X a (v i):=by
    rw [Vd]
    change mfderiv STModel STModel X (F x) (fderiv ℝ F x (J (eAxis i)))=_
    rw [leg,ax]
  have law:∀u v:E,∀ G:Matrix Ix4 Ix4 ℝ,
    actualFillingPair4 (B.transpose*G*B) u v=actualFillingPair4 G (J u) (J v):=
    (c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
      L r⁻¹ dr⁻¹ 1 (inv_ne_zero rp.ne') (inv_ne_zero dn) one_ne_zero (DP (1,0))).2.2.2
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
    s i*s j*(C.transpose*Lg a*C) i j
  have point:V x=X a:=eq.eq_of_nhds.trans (congrArg X ax)
  rw [vv i,vv j,point]
  exact (Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
    g X a (v i) (v j)).symm.trans
    (c30rTod5_metric_on_these_two_native_gaussian_columns_reads_its_true_symmetric_congruence Lg a C i j (s i) (s j))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_gaussian_signed_stationary_room_transfers_every_native_metric_entry_to_its_travel_frame
