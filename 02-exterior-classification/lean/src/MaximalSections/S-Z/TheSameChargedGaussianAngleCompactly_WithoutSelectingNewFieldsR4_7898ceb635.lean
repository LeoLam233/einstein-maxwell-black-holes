import C30RTod5TheSameSelectedChargedGaussianLimitIsExactlyDiagonalInItsTrueDensityTimeDepthAndScreenFrame
import C30RTod5TheActualEightAngularReadersPayTheExactDensityClockBalanceAndDiagonalBlockInTheirOwnPublishedPhysicalLimitR2
import C30RTod5ThePositivePhysicalScreenOnACompactOriginalAngularDiskPaysItsOwnUniformDensityClockModelGap
import C30RTod5TheLiteralDensityAngularAndRadialShearsHaveAUniformNativeColumnBoundAndModelSpatialPriceOnEveryTrueCompactRoom
import C30RTod5TheActualFourNativeMetricRowsGiveTheirOwnUniformBilinearBoundWithoutChangingTheCoframe
import C30RSeatEndsTheActualCountedDegenerateHorizonDeterminesASingleRaisedPhysicalEinsteinMaxwellFluxInAllNativeAngularRoomsFromItsOneWeightedDensityR2
import C30RTod5TheTrueUniformFourSlotErrorPreservesTheOriginalDensityClockSpatialBlockAndFullBilinearBoundR2
import C30RTod5TheSameExtremeSpacetimeAnnulusCanUseItsActualVariablePositiveDensityAsTheTrueReferenceRadiusR2

namespace EMClassification.Tod4
open Set Function Matrix Metric WedgeEdge C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery Tod3.SpinClifford Tod3.StationaryPrimitive Tod3.RestHarmonic
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase E
local notation "PC" => 𝓘(ℝ,E)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


private theorem actualDensityReferenceBlockNorm
    (G:Matrix Ix4 Ix4 ℝ)(J:P→L[ℝ]SpaceTimeModel)(A M:ℝ)
    (A0:0≤A)(M0:0≤M)(Gbound:‖G‖≤A)(legs:∀u:P,∀l:Ix4,|(J u).ofLp l|≤M*‖u‖) :
    ‖(chartB (fun _=>G) 0).bilinearComp J J‖≤16*A*M^2 := by
  let B: P→L[ℝ]P→L[ℝ]ℝ:=(chartB (fun _=>G) 0).bilinearComp J J
  have table(i j:Ix4):|G i j|≤A:=
    (Real.norm_eq_abs _).trans_le ((Matrix.norm_le_iff A0).mp Gbound i j)
  have read(u v:P):B u v=frameTwoEval G (J u).ofLp (J v).ofLp:=
    (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors
      (fun _=>G) 0 (J u).ofLp (J v).ofLp).symm
  exact c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
    B G (fun u=>(J u).ofLp) A M A0 M0 read table legs

private theorem actualDensityReferenceSpaceDiagonal
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][ChartedSpace E C][IsManifold PC ∞ C]
    {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
    (Γ:C→ℝ)(radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)(i:C)
    (σ:ℝ)(σ₂:σ^2=1)(y:E)(hy:y∈Metric.ball (chartAt E i i) (A i).d)
    (dif:DifferentiableAt ℝ (Γ ∘ (chartAt E i).symm) y):
    let a:=(A i).A
    let g:=Γ ∘ (chartAt E i).symm
    let γ:=originalChargedAngularGram a (chargedGaussianAngleInjection y)
    let J:=c30rTod5ReadActualNativeGaussianPhase.comp
      (c30rTod5ActualDensityClockGaussianFrame (g y) 1 σ (fderiv ℝ g y) (chargedNativePhysicalDriftVector a g y))
    let G:=a.metric (originalChargedNativePhaseVector (0,g y,y))
    ∀u:ℝ×E,chartB (fun _=>G) 0 (J (0,u)) (J (0,u))=g y*u.1^2+γ u.2 u.2 := by
  intro a g γ J G u
  have eq := c30rTod5_the_same_genuine_charged_density_radius_model_pays_the_exact_diagonal_four_metric_in_its_actual_temporal_frame
    A Γ radial i 0 1 σ zero_lt_one σ₂ y hy dif (0,u) (0,u)
  have zEq:originalChargedNativePhaseVector (0,g y*1,y)=originalChargedNativePhaseVector (0,g y,y):=
    congrArg originalChargedNativePhaseVector (Prod.ext rfl (Prod.ext (mul_one _) rfl))
  dsimp only at eq
  rw [zEq] at eq
  change chartB (fun _=>G) 0 (J (0,u)) (J (0,u))=g y*(-(0:ℝ)*0+u.1*u.1)+γ u.2 u.2 at eq
  exact eq.trans (by ring)

/-- The reference annulus can use normalized x=1. Its raw radius is then
the actual density Γ(y); varying Γ over a compact angular patch costs no
independent radial clock or choice of the eight physical fields. -/
theorem c30rTod5_the_actual_normalized_charged_angle_pays_one_compact_density_clock_model_on_its_own_existing_original_angular_room
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][ChartedSpace E C][IsManifold PC ∞ C]
    {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
    (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)
    (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)
    (i:C)(K:Set E)(KC:IsCompact K)(KN:K.Nonempty)
    (Kb:K⊆Metric.ball (chartAt E i i) (A i).d)
    (own:originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
    (σ:ℝ)(σ₂:σ^2=1) :
    let a:=(A i).A
    let g:=Γ ∘ (chartAt E i).symm
    let D:=fderiv ℝ g
    let W:=chargedNativePhysicalDriftVector a g
    let G:=fun y:E=>a.metric (originalChargedNativePhaseVector (0,g y,y))
    let τ:=fun y:E=>c30rTod5PhysicalDensityClockCovector (g y) (g y) (D y (1,0)) (D y (0,1))
    let J:=fun y:E=>c30rTod5ReadActualNativeGaussianPhase.comp (c30rTod5ActualDensityClockGaussianFrame (g y) 1 σ (D y) (W y))
    (∀y∈K,actualNativeHorizonWrittenBalance a g y= -1) →
    ContinuousOn G K →
    ∃ (B₀ C₀ m K₀:ℝ),0<B₀ ∧ 0≤C₀ ∧ 0<m ∧ 0≤K₀ ∧
      (∀y∈K,0<g y ∧ g y≤B₀) ∧ ContinuousOn (fun y=>(G y,τ y)) K ∧
      (∀y∈K,(G y).det<0 ∧ c30rTod5ActualClockDualSquare (G y) (τ y)<0) ∧
      (∀y∈K,∀u:P,∀l:Ix4,|(J y u).ofLp l|≤C₀*‖u‖) ∧
      ∀y∈K,
        let b:=(chartB (fun _=>G y) 0).bilinearComp (J y) (J y)
        ‖b‖≤K₀ ∧ ∀w:ℝ×E,(2*m)*‖w‖^2≤b (0,w) (0,w) := by
  classical
  intro a g D W G τ J balance GC
  let z:=chargedGaussianAngleInjection
  have dom(y:E)(hy:y∈K):y∈(chartAt E i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall (Kb hy)))
  have gPos(y:E):0<g y:=gp _
  have gS(y:E)(hy:y∈K):ContDiffAt ℝ ∞ g y:=
    contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt
      ((chartAt E i).open_target.mem_nhds (dom y hy))))
  have gc:ContinuousOn g K:=fun y hy=>(gS y hy).continuousAt.continuousWithinAt
  have dc:ContinuousOn D K:=fun y hy=>((gS y hy).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have wc:ContinuousOn W K:=fun y hy=>((the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell
    (A i) g y (gS y hy) (Kb hy)).2.1).continuousAt.continuousWithinAt
  have zK:MapsTo z K (originalChargedGaussianWrittenRoom (A i).δ (A i).O):=by
    intro y hy
    have h:originalChargedNativePhaseVector (0,0,y)=z y:=by
      simp [originalChargedNativePhaseVector,z]
    have a:=c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read 0 0 y
    rw [h] at a
    have rr:axisRead 1 (z y)=0:=congrArg (fun q:P=>q.2.1) a
    have aa:(axisRead 2 (z y),axisRead 3 (z y))=y:=congrArg (fun q:P=>q.2.2) a
    have δp:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
    change axisRead 1 (z y)∈Ioo (-(A i).δ) (A i).δ ∧
      axisRead 0 (z y)∈(univ:Set ℝ) ∧ (axisRead 2 (z y),axisRead 3 (z y))∈(A i).O
    rw [rr,aa]
    exact ⟨⟨neg_lt_zero.mpr δp,δp⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall (Kb hy))⟩
  have pC:ContinuousOn (a.a ∘ z) K:=a.aC.continuousOn.comp z.continuous.continuousOn zK
  have qC:ContinuousOn (a.b ∘ z) K:=a.bC.continuousOn.comp z.continuous.continuousOn zK
  have sC:ContinuousOn (a.c ∘ z) K:=a.cC.continuousOn.comp z.continuous.continuousOn zK
  have pos(y:E)(hy:y∈K):0<a.a (z y) ∧ 0<gncScreenDet (a.a (z y)) (a.b (z y)) (a.c (z y)):=
    own.1.2.2.2.2.2 (z y) (zK hy)
  obtain ⟨ell,ep,el⟩:=c30rTod5_the_same_positive_physical_two_screen_has_its_own_uniform_coercivity_on_each_actual_compact_angle_disk
    K KC (a.a ∘ z) (a.b ∘ z) (a.c ∘ z) pC qC sC pos
  obtain ⟨y₀,k₀,gmin⟩:=KC.exists_isMinOn KN gc
  obtain ⟨p,pB⟩:=KC.exists_bound_of_continuousOn gc
  obtain ⟨d,dB⟩:=KC.exists_bound_of_continuousOn dc
  obtain ⟨w,wB⟩:=KC.exists_bound_of_continuousOn wc
  obtain ⟨b,bB⟩:=KC.exists_bound_of_continuousOn GC
  let B₀:=max 1 p
  let B₁:=max (max 1 d) w
  let B₂:=max 1 b
  have Bp:0<B₀:=one_pos.trans_le (le_max_left _ _)
  have Bp₁:0<B₁:=(one_pos.trans_le (le_max_left _ _)).trans_le (le_max_left _ _)
  have Bp₂:0<B₂:=one_pos.trans_le (le_max_left _ _)
  have HH(y:E)(hy:y∈K):g y≤B₀:=by
    have pp:=pB y hy
    rw [Real.norm_eq_abs,abs_of_pos (gPos y)] at pp
    exact pp.trans (le_max_right _ _)
  let c:=min (g y₀) ell/2
  have cp:0<c:=half_pos (lt_min (gPos y₀) ep)
  let C:=1+2/(1:ℝ)+B₀*1+1*B₁*(1+2*B₁)+(1+2*B₁)
  let M:=‖c30rTod5ReadActualNativeGaussianPhase‖*C
  have C0:0≤C:=by dsimp only [C];positivity
  have M0:0≤M:=mul_nonneg (norm_nonneg _) C0
  let K₀:=16*B₂*M^2
  have legs(y:E)(hy:y∈K)(u:P)(l:Ix4):|(J y u).ofLp l|≤M*‖u‖:=
    (c30rTod5_the_actual_density_clock_frame_has_uniform_native_column_lengths_on_a_fixed_positive_scale_room
      (g y) 1 σ 1 1 B₀ B₁ zero_lt_one le_rfl le_rfl (gPos y) (HH y hy) σ₂ Bp₁.le (D y) (W y)
      ((dB y hy).trans ((le_max_right _ _).trans (le_max_left _ _))) ((wB y hy).trans (le_max_right _ _))).2 u l
  refine ⟨B₀,M,c,K₀,Bp,M0,cp,by dsimp only [K₀];positivity,fun y hy=>⟨gPos y,HH y hy⟩,
    ?_,?_,legs,?_⟩
  · have D0:ContinuousOn (fun y:E=>D y ((1:ℝ),0)) K:=
      ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous).comp_continuousOn dc
    have D1:ContinuousOn (fun y:E=>D y ((0:ℝ),1)) K:=
      ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous).comp_continuousOn dc
    have cc:ContinuousOn τ K:=by
      apply continuousOn_pi.mpr
      intro i
      fin_cases i
      · exact continuousOn_const
      · exact gc.neg.div (gc.pow 2) (fun y _=>pow_ne_zero _ (gPos y).ne')
      · exact D0.div gc (fun y _=>(gPos y).ne')
      · exact D1.div gc (fun y _=>(gPos y).ne')
    exact GC.prodMk cc
  · intro y hy
    have hp:=c30rTod5_the_same_eight_original_angular_fields_pay_the_exact_negative_normalized_density_price_at_every_time_in_the_chosen_limit
      a g y (g y) 0 (gPos y) (gPos y) own.2 (balance y hy) (pos y hy).2
    exact ⟨hp.1,neg_of_mul_neg_right (hp.2.trans_lt (neg_lt_zero.mpr (gPos y))) (sq_nonneg _)⟩
  · intro y hy b'
    have bn:‖b'‖≤K₀:=actualDensityReferenceBlockNorm (G y) (J y) B₂ M Bp₂.le M0
      ((bB y hy).trans (le_max_right _ _)) (legs y hy)
    refine ⟨bn,?_⟩
    intro u
    let γ:=originalChargedAngularGram a (z y)
    have diag:b' (0,u) (0,u)=g y*u.1^2+γ u.2 u.2:=
      actualDensityReferenceSpaceDiagonal A Γ radial i σ σ₂ y (Kb hy)
        ((gS y hy).differentiableAt (by simp)) u
    rw [diag]
    have same:2*c=min (g y₀) ell:=by dsimp only [c];ring
    have Γlower:2*c≤g y:=same ▸ ((min_le_left _ _).trans (gmin hy))
    have ang(v:E):2*c*‖v‖^2≤γ v v:=by
      have d:=el y hy v
      rw [originalChargedAngularGram_apply,chargedTrueScreenG]
      have l:2*c≤ell:=same ▸ min_le_right _ _
      have poly: a.a (z y)*v.1*v.1+a.b (z y)*(v.1*v.2+v.2*v.1)+a.c (z y)*v.2*v.2=
         a.a (z y)*v.1^2+2*a.b (z y)*v.1*v.2+a.c (z y)*v.2^2:=by ring
      rw [poly]
      exact (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans d
    exact c30rTod5_the_actual_density_diagonal_spatial_block_has_its_literal_uniform_product_norm_lower_bound
      (g y) (2*c) (by positivity) Γlower γ ang u

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_normalized_charged_angle_pays_one_compact_density_clock_model_on_its_own_existing_original_angular_room
