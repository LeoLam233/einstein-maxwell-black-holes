import C30RSeatEndsEveryFiniteRatioWindowInTheActualChargedExtremeEndHasItsUniformAllTimeLinearMetricAndFaradayJetLimitWithRespectToThePhysicalSmallRadiusInItsOwnReferenceRoomR2
import C30RTod5TheDensityCorrectedClockDerivativeReadsTheActualGaussianBasisAndTheSameScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => (ℝ×ℝ)
local notation "X" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,E)

theorem c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read
    (s r:ℝ)(y:E) :
    c30rTod5WriteActualNativeGaussianPhase (originalChargedNativePhaseVector (s,r,y))=(s,r,y) := by
  have eq:(originalChargedNativePhaseVector (s,r,y))=c30rTod5ReadActualNativeGaussianPhase (s,r,y):=by
    change originalChargedNativePhaseVector (s,r,y)=c30rTod5GaussianNativeClockFrame 0 1 1 (s,r,y)
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,c30rTod5GaussianSpatialTemporalColumns,add_assoc]
  rw [eq,c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase]

theorem c30rTod5_the_same_native_phase_dilation_keeps_the_original_moving_angle_and_scales_the_true_time_and_radius
    (ε s r:ℝ)(y:E) :
    actualNHDilation ε (originalChargedNativePhaseVector (s,r,y)) =
      originalChargedNativePhaseVector (ε⁻¹*s,ε*r,y) := by
  have h:=actualNH_same_native_dilation_axis_reads ε (originalChargedNativePhaseVector (s,r,y))
  let f:=originalChargedNativePhaseVector
  have a₀(p:C30RTod5GaussianChartModel):axisRead 0 (f p)=p.1:=by
    obtain ⟨v,r,y⟩:=p
    exact congrArg Prod.fst (c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read v r y)
  have a₁(p:C30RTod5GaussianChartModel):axisRead 1 (f p)=p.2.1:=by
    obtain ⟨v,r,y⟩:=p
    exact congrArg (fun z:C30RTod5GaussianChartModel=>z.2.1)
      (c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read v r y)
  have a₂(p:C30RTod5GaussianChartModel):axisRead 2 (f p)=p.2.2.1:=by
    obtain ⟨v,r,y⟩:=p
    exact congrArg (fun z:C30RTod5GaussianChartModel=>z.2.2.1)
      (c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read v r y)
  have a₃(p:C30RTod5GaussianChartModel):axisRead 3 (f p)=p.2.2.2:=by
    obtain ⟨v,r,y⟩:=p
    exact congrArg (fun z:C30RTod5GaussianChartModel=>z.2.2.2)
      (c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read v r y)
  ext i
  fin_cases i
  · change axisRead 0 (actualNHDilation ε (f (s,r,y)))=axisRead 0 (f (ε⁻¹*s,ε*r,y))
    rw [a₀]
    exact h.1.trans (congrArg (fun q:ℝ=>ε⁻¹*q) (a₀ (s,r,y)))
  · change axisRead 1 (actualNHDilation ε (f (s,r,y)))=axisRead 1 (f (ε⁻¹*s,ε*r,y))
    rw [a₁]
    exact h.2.1.trans (congrArg (fun q:ℝ=>ε*q) (a₁ (s,r,y)))
  · change axisRead 2 (actualNHDilation ε (f (s,r,y)))=axisRead 2 (f (ε⁻¹*s,ε*r,y))
    rw [a₂]
    exact h.2.2.1.trans (a₂ (s,r,y))
  · change axisRead 3 (actualNHDilation ε (f (s,r,y)))=axisRead 3 (f (ε⁻¹*s,ε*r,y))
    rw [a₃]
    exact h.2.2.2.trans (a₃ (s,r,y))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace X M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The reference normalized radius is one, so the reference raw radius
is the physically chosen density Γ(y). It ranges over a compact graph
in the same finite-ratio window, not over a replacement screen. -/
theorem c30rTod5_the_true_finite_ratio_window_admits_its_original_variable_density_radius_and_a_uniform_original_full_matrix_rate
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)(T:ℝ)(Tp:0<T)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace E ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
    letI:=ch
    let Q:=if up then H else H.horizonTimeReverse
    let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∀(i:↥c.val)(A:OriginalNativeChargedHorizonRoom H j i),
      originalHorizonDataDependOnTheSameActualAngularPlane A.A →
    ∀g:E→ℝ,(∀y,0<g y)→ContinuousOn g (chartAt E i).target→
    let Y:=originalChargedGaussianAngularWriter j i
    let G:=restMassActualNativeSpacetimeTensorPull Y H.g
    let z:=fun (s:ℝ)(y:E)=>originalChargedNativePhaseVector (s,g y,y)
    ∃d>0,d<A.d ∧ ∃η>0,η≤1 ∧
      let K:=closedBall (chartAt E i i) d
      ContinuousOn (fun y=>A.A.metric (z 0 y)) K ∧
      ∀k l:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) 1,∀s:ℝ,∀y∈K,
        |actualCoordinatePull (actualNHDilation (ε*η)) G (z s y) k l-A.A.metric (z 0 y) k l|≤B*ε := by
  classical
  letI : ChartedSpace E ↥c.val:=ch
  intro Q j i A angular g gp gs Y G z
  obtain ⟨d,dp,dA,price⟩:=
    all_genuine_finite_ratio_windows_of_the_original_counted_extreme_material_writer_have_the_same_uniform_metric_and_Faraday_expansion_at_all_material_times
      R c up T Tp D ch u V N model i A angular
  let K:=closedBall (chartAt E i i) (d/2)
  have KC:IsCompact K:=isCompact_closedBall _ _
  have sub:K⊆ball (chartAt E i i) d:=closedBall_subset_ball (half_lt_self dp)
  have dom:K⊆(chartAt E i).target:=fun y hy=>A.sub (A.ball (Metric.ball_subset_closedBall ((ball_subset_ball dA) (sub hy))))
  have gC:ContinuousOn g K:=gs.mono dom
  obtain ⟨B,hB⟩:=KC.exists_bound_of_continuousOn gC
  let B₀:=max 1 B
  have Bp:0<B₀:=one_pos.trans_le (le_max_left _ _)
  have br(y:E)(hy:y∈K):g y<B₀+1:=by
    have e:=hB y hy
    rw [Real.norm_eq_abs,abs_of_pos (gp y)] at e
    exact (e.trans (le_max_right _ _)).trans_lt (lt_add_one _)
  let L:=(fun y:E=>(g y,y)) '' K
  have LC:IsCompact L:=KC.image_of_continuousOn (gC.prodMk continuousOn_id)
  have LP:L⊆Ioo (-(B₀+1)) (B₀+1)×ˢball (chartAt E i i) d:=by
    rintro p ⟨y,hy,rfl⟩
    exact ⟨⟨(neg_lt_zero.mpr (by positivity : 0<B₀+1)).trans (gp y),br y hy⟩,sub hy⟩
  obtain ⟨η,ηp,η1,raw⟩:=price (B₀+1) (by positivity)
  let U:=originalChargedGaussianWrittenRoom (B₀+1) (ball (chartAt E i i) d)
  have reads(s:ℝ)(y:E):axisRead 1 (z s y)=g y ∧ chargedGaussianAngleProjection (z s y)=y:=by
    rcases y with ⟨y₁,y₂⟩
    constructor
    · simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    · ext <;> simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
  have zr(s:ℝ)(y:E)(hy:y∈K):(axisRead 1 (z s y),chargedGaussianAngleProjection (z s y))∈L:=by
    rw [(reads s y).1,(reads s y).2]
    exact mem_image_of_mem _ hy
  have zU:MapsTo (z 0) K U:=by
    intro y hy
    change axisRead 1 (z 0 y)∈Ioo (-(B₀+1)) (B₀+1) ∧ axisRead 0 (z 0 y)∈(univ:Set ℝ) ∧
      chargedGaussianAngleProjection (z 0 y)∈ball (chartAt E i i) d
    exact ⟨(LP (zr 0 y hy)).1,mem_univ _,(LP (zr 0 y hy)).2⟩
  have zc:ContinuousOn (z 0) K:=by
    have f:Continuous originalChargedNativePhaseVector:=by unfold originalChargedNativePhaseVector;fun_prop
    exact f.comp_continuousOn (continuousOn_const.prodMk (gC.prodMk continuousOn_id))
  have one(k:Ix4):actualNHDilationWeights 1 k=1:=by fin_cases k <;>simp [actualNHDilationWeights]
  have fix(s:ℝ)(y:E)(k l:Ix4):A.A.metric (z s y) k l=A.A.metric (z 0 y) k l:=by
    have h:=the_same_physical_charged_gaussian_limit_preserves_each_metric_and_Faraday_component_for_a_true_time_translation_and_radial_dilation_at_the_same_angle
      A.A angular 1 one_ne_zero (z 0 y) (z s y)
      ((reads s y).2.trans (reads 0 y).2.symm) (by rw [(reads s y).1,(reads 0 y).1,one_mul]) k l
    simpa only [one,one_mul,mul_one] using h.1
  refine ⟨d/2,half_pos dp,(half_lt_self dp).trans_le dA,η,ηp,η1,?_,?_⟩
  · change ContinuousOn (fun (y:E)(k l:Ix4)=>A.A.metric (z 0 y) k l) K
    apply continuousOn_pi.mpr
    intro k
    apply continuousOn_pi.mpr
    intro l
    exact ((raw L LC LP k l).1.limit.continuousOn).comp zc zU
  · intro k l
    obtain ⟨A₀,A0,bound⟩:=(raw L LC LP k l).1.rate []
    refine ⟨A₀*η,mul_nonneg A0 ηp.le,?_⟩
    intro ε er s y hy
    have ep:ε*η∈Ioo (0:ℝ) η:=
      ⟨mul_pos er.1 ηp,(mul_lt_mul_of_pos_right er.2 ηp).trans_eq (one_mul _)⟩
    have h:=bound (ε*η) ep (z s y) (zr s y hy)
    change |actualCoordinatePull (actualNHDilation (ε*η)) G (z s y) k l-A.A.metric (z s y) k l|≤A₀*(ε*η) at h
    rw [fix] at h
    exact h.trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_phase_dilation_keeps_the_original_moving_angle_and_scales_the_true_time_and_radius
#print axioms EMClassification.Tod4.c30rTod5_the_true_finite_ratio_window_admits_its_original_variable_density_radius_and_a_uniform_original_full_matrix_rate
