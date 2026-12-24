import C30RTod5TheSamePhysicalChargedAngularIsometryPreservesExactlyTheTrialBooksOriginalFiniteAreaR4
import C30RTod5TheOriginalAngularIsometryPreservingItsActualDriftTransportsTheSameRaisedCurrentAndEveryIntrinsicWeakPairR4
import C30RTod5OneActualFiniteStationaryTimeAveragePreservesEveryOriginalMeasuredAdjointTestByExactFubiniR2
import C30RTod5TheSameChargedScreenClassicalDivergenceAndAllItsGlobalIntrinsicWeakPairsHaveTheSameZeroTests
import C30RTod5TheAbsoluteValueOfTheSameSignedChargedDensityObeysEveryTrueWeakTestOnItsOwnOriginalMeasuredAngleR2

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

/-- The positive density is averaged over the true angular flow's
actual period. Ellipticity is not used again, and neither uniqueness of
the kernel nor a separate angular flow or metric is assumed. -/
theorem c30rTod5_the_actual_stationary_period_produces_one_smooth_positive_invariant_solenoidal_density_on_its_same_charged_screen
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
    (metric:∀i z,B.B.metric i z=actualNHScreenCov (A i).A.a (A i).A.b (A i).A.c
      (chargedGaussianAngleInjection (c30rTod5ReadSameProductAngle z)))
    (P:ℝ→Y→Y)(T:ℝ)(Tp:0<T)
    (P₀:∀x,P 0 x=x)(Padd:∀s t x,P (s+t) x=P s (P t x))(Period:∀x,P T x=x)
    (Ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×Y=>P z.1 z.2))
    (isom:∀s x (u v:TangentSpace I₂ x),
      c30rTod5ChargedIntrinsicScreenGram A (P s x) (mfderiv I₂ I₂ (P s) x u) (mfderiv I₂ I₂ (P s) x v)=
       c30rTod5ChargedIntrinsicScreenGram A x u v)
    (invariant:∀s x (v:TangentSpace I₂ x),
      c30rTod5ChargedIntrinsicScreenDrift A (P s x) (mfderiv I₂ I₂ (P s) x v)=
       c30rTod5ChargedIntrinsicScreenDrift A x v)
    (f:Y→ℝ)(fs:ContMDiff I₂ I₁ ∞ f)(fp:∀x,0<f x)(fd:ActualOriginalScreenSolenoidalDensity A f):
    let Γ:=c30rTod5ActualPositivePeriodAngularMean P T f
    ContMDiff I₂ I₁ ∞ Γ ∧ (∀x,0<Γ x) ∧ (∀s x,Γ (P s x)=Γ x) ∧ ActualOriginalScreenSolenoidalDensity A Γ := by
  classical
  intro Γ
  let μ:=B.μ
  letI:IsFiniteMeasure μ:=B.finite
  have move(s:ℝ):ContMDiff I₂ I₂ ∞ (P s):=Ps.comp (contMDiff_const.prodMk contMDiff_id)
  let Q(s:ℝ):Y≃ₜY:={
    toFun:=P s
    invFun:=P (-s)
    left_inv:=by intro x;rw [←Padd,neg_add_cancel,P₀]
    right_inv:=by intro x;rw [←Padd,add_neg_cancel,P₀]
    continuous_toFun:=(move s).continuous
    continuous_invFun:=(move (-s)).continuous}
  let u:E₀:=⟨⟨f,fs.continuous⟩,fs⟩
  let U(s:ℝ):E₀:=⟨⟨f∘P s,fs.continuous.comp (move s).continuous⟩,fs.comp (move s)⟩
  obtain ⟨pos,dual⟩:=c30rTod5_the_original_charged_screen_is_positive_and_the_same_trial_current_pays_the_intrinsic_dual_identity A B owns
  have zero:∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→
      (∫x,(show ℝ from mfderiv I₂ I₁ ψ x (B.current u x)) ∂μ)=0:=
    c30rTod5_one_classical_zero_angular_divergence_kills_every_smooth_intrinsic_pair_in_its_same_physical_area
      A B owns u (fun i z Z=>c30rTod5_the_true_physical_solenoidal_equation_has_its_same_classical_divergence_on_every_registered_angular_chart
        A B owns f fs fd i z Z)
  have hz(s:ℝ):∀ ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→
      (∫x,(show ℝ from mfderiv I₂ I₁ ψ x (B.current (U s) x)) ∂μ)=0:=by
    have mp:MeasurePreserving (Q s) μ μ:=
      (c30rTod5_the_actual_charged_screen_isometry_preserves_the_same_measured_trial_books_original_physical_area
        A B metric (Q s) (move s) (isom s)).2
    have covariant:=c30rTod5_the_true_angle_isometry_and_its_invariant_drift_push_forward_exactly_the_actual_raised_current
      (c30rTod5ChargedIntrinsicScreenGram A) (c30rTod5ChargedIntrinsicScreenDrift A) pos (Q s) (move s) (move (-s))
      (isom s) (invariant s) f fs (B.current u) (B.current (U s)) (dual u) (dual (U s))
    exact c30rTod5_the_same_area_preserving_actual_angular_motion_transports_every_intrinsic_weak_test
      (Q s) (move s) (move (-s)) μ mp (B.current u) (B.current (U s)) covariant zero
  obtain ⟨Gs,Gp,Ginv⟩:=c30rTod5_the_positive_original_stationary_period_pays_one_smooth_invariant_positive_average_on_the_same_actual_angle
    P T Tp Padd Period Ps f fs fp
  let e:=B.B.chart
  let R(i:Y)(z:E₂)(Z:z∈(e i).target):C30RTod5ActualChargedAdjointRoom A B i z:=
    Classical.choice (c30rTod5_every_point_on_every_true_charged_angular_chart_has_its_own_exact_retained_adjoint_room A B owns i z Z)
  refine ⟨Gs,Gp,Ginv,?_⟩
  apply c30rTod5_the_same_smooth_angular_density_with_all_native_weak_tests_is_solenoidal_in_every_original_gaussian_room
    A B R Γ Gs
  intro i z Z p ps pk pt
  let r:=R i z Z
  let D₁:=c30rTod5EuclideanAngularWeakOperator r.a r.b p
  let q:=c30rTod5ActualCompactAngularAreaTest B.B i D₁
  have da:=c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test r.a r.b r.aS r.bS p ps
  have qc:Continuous q:=
    (c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
      B.B i μ (fun t T=>(B.density i t T).2) D₁ da.1.continuous
      (pk.of_isClosed_subset isClosed_closure da.2) (da.2.trans (pt.trans r.actual))).1
  change (∫x,Γ x*q x ∂μ)=0
  exact c30rTod5_the_same_finite_stationary_time_average_preserves_all_true_angular_test_equations μ P T Tp
    Ps.continuous f q fs.continuous qc (fun s _=>
      c30rTod5_the_zero_intrinsic_angular_test_is_every_actual_local_measured_adjoint_test_of_the_same_scalar
        A B (U s) (hz s) i z Z r p ps pk pt)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_stationary_period_produces_one_smooth_positive_invariant_solenoidal_density_on_its_same_charged_screen