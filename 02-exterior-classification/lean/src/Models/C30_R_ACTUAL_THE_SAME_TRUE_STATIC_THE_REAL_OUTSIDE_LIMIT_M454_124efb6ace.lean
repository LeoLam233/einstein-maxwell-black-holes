import TOD2_C30R_ACTUAL_THE_STATIC_DEVELOPMENT_METRIC_IS_THE_UNDIVIDED_ORIGINAL_KILLING_QUOTIENT_AT_EVERY_PHYSICAL_POINT_BEFORE_ANY_END_CHART_M452
import TOD6_OTHER_END_ACTUAL_EITHER_ORDINARY_TIME_SIDE_HAS_NONNEGATIVE_ORIGINAL_STATIONARY_SQUARE_AT_THE_TRUE_POINT
import TOD6_HORIZON_GENERATOR_ACTUAL_CONTINUOUS_STATIONARY_BARRIER_R3

/-! Read the old static end on its genuine zero sheet. The original
stationary square is negative in the DOC before taking the limit;
its value on the actual null sheet is the square of the angle velocity
in the positive screen metric. Hence the entire angle velocity is
zero on the sheet, not only at an axial point. This pays all vanished
angular rows of the undivided quotient on the same physical reference. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6600000
variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace Ω] [ChartedSpace (ℝ×ℝ) Ω] [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ Ω]

theorem kn_actual_the_original_stationary_square_of_the_real_static_inverse_is_nonpositive_on_the_whole_actual_DOC_closure
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (inv:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ →
    ∀x∈closure H.outside,H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)≤0 := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro ss
  let d:=D.a⁻¹
  let f:=fun x:M=>H.g x (d • H.T x) (d • H.T x)
  have fac(x:M):f x=d^2*H.g x (H.T x) (H.T x):=by
    change H.g x (d • H.T x) (d • H.T x)=_
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have fc:Continuous f:=by
    have a:f=(fun x=>d^2*H.g x (H.T x) (H.T x)):=funext fac
    rw [a]
    exact continuous_const.mul H.actual_stationary_square_continuous
  have base:H.outside⊆{x:M|f x≤0}:=by
    intro x hx
    let z:H.actualOutsideOpen:=⟨x,hx⟩
    let N:=Real.exp (u (H.actualOrbitProjection z))
    have v: f x= -(mpScale N)*N^2 :=
      (kn_actual_the_original_static_inverse_before_any_development_pays_the_undivided_stationary_quotient_with_no_clock_or_lapse_denominator H D σ C u F inv z ss).1
    change f x≤0
    rw [v]
    have c0:0≤mpScale N:=by change 0≤((1+N)^2)⁻¹;positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c0) (sq_nonneg N)
  exact closure_minimal base (isClosed_le fc continuous_const)

omit [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ Ω] in
theorem kn_actual_the_true_old_null_screen_with_its_actual_original_Killing_tangent_pays_all_zero_angular_stationary_quotient_rows
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (inv:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (V:ℝ×Ω→M)
    (γ:Ω→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (genuine:∀w,V w∈closure H.outside)
    (pos:∀ang a,a≠0→0<γ ang a a) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let I:=RModel.prod 𝓘(ℝ,ℝ×ℝ)
    let dV:=fun w=>mfderiv I STModel V w
    let T:=fun w=>D.a⁻¹ • H.T (V w)
    ContMDiff CutModel STModel ∞ σ →
    (∀w:ℝ×Ω,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (dV w a) (dV w b)=γ w.2 a.2 b.2) →
    (∀w,∃a:ℝ×(ℝ×ℝ),dV w a=T w) →
    ∀w,H.g (V w) (T w) (T w)=0 ∧ ∀b:ℝ×(ℝ×ℝ),
      H.g (V w) (T w) (dV w b)=0 ∧
      -(H.g (V w) (T w) (T w))*H.g (V w) (dV w b) (dV w b)+(H.g (V w) (T w) (dV w b))^2=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro I dV T ss gram tang w
  have nonpos:H.g (V w) (T w) (T w)≤0:=
    kn_actual_the_original_stationary_square_of_the_real_static_inverse_is_nonpositive_on_the_whole_actual_DOC_closure H D σ C u F inv ss _ (genuine w)
  obtain ⟨a,ha⟩:=tang w
  have v:a.2=0:=by
    by_contra bad
    have k:=pos w.2 a.2 bad
    rw [←gram w a a,ha] at k
    exact (not_lt_of_ge nonpos) k
  have nullSquare:H.g (V w) (T w) (T w)=0:=by
    rw [←ha,gram w a a,v,map_zero]
  refine ⟨nullSquare,fun b=>?_⟩
  have mixed:H.g (V w) (T w) (dV w b)=0:=by
    rw [←ha,gram w a b,v,map_zero,ContinuousLinearMap.zero_apply]
  exact ⟨mixed,by simp [nullSquare,mixed]⟩
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_stationary_square_of_the_real_static_inverse_is_nonpositive_on_the_whole_actual_DOC_closure
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_old_null_screen_with_its_actual_original_Killing_tangent_pays_all_zero_angular_stationary_quotient_rows
