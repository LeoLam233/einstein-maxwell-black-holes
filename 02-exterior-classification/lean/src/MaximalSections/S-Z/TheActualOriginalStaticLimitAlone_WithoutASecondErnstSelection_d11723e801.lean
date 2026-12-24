import C30RSeatEndsTheActualExtremeCorotatingLimitingMetricIsOneSmoothTimeIndependentFourMatrixInTheSameTrueLaunchAngleAndItsOwnPositiveRatioWithAnActualNegativeDeterminantThroughoutR2
import C30RSeatEndsTheTrueExtremeCorotatingEndHasAnAllTimeUniformLinearErrorWithAllNativeDerivativesOfItsPhysicalMetricAndFaradayFieldOnEveryFixedSpatialRatioAnnulusR2
import C30RSeatEndsTheFullGenuineFourSlotRemainderControlsTheActualMovingTimeLineAndPreservesItsUniformTimelikeGapOverTheSameCompactExtremeModelR2
import C30RSeatEndsTheTrueHorizontalTimeDirectionOfTheSameExtremeRankOneMetricHasItsStrictNegativeSquareAndItsActualMovingAngularLegForEveryPositiveRadiusR2
import C30RSeatEndsTheExtremeTimeMinusDriftLineInTheTrueScaledSpacetimeWriterEvaluatesTheActualMetricOnItsLiteralMovingFourDimensionalTangentR3
import C30RSeatEndsTheActualExtremeTravelCapKeepsTheFullOriginalNormalizedChargedModelAndBothTrueAngularMotionsOnItsOwnGaussianAndAngularScreen

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem tod5_original_native_extreme_phase_records_every_original_time_radius_and_angular_column (z:E):
    originalChargedNativePhaseVector (axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=z:=by
  have b:∀p:ℝ×ℝ×Ω,
      (c30rTod5CanonicalTravelSlots.symm p:E)=originalChargedNativePhaseVector p:=by
    intro p
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis] <;> rfl
  rw [←b]
  exact c30rTod5CanonicalTravelSlots.symm_apply_apply z

/-- The normalized s=1 near-horizon metric has a strictly timelike drift leg.
The single selected physical screen, its true all-time rate and compact positive
ratio window are sufficient. No horizon potentials or second experiment. -/
theorem c30rTod5_the_same_selected_unchanged_extreme_metric_already_pays_its_uniform_timelike_old_drift_directly_from_the_true_static_limit
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[T2Space ↥c.val][CompactSpace ↥c.val][Nonempty ↥c.val][PreconnectedSpace ↥c.val]
    [SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (up:Bool)(T:ℝ)(tp:0<T)(per:∃t>0,∀y∈c.val,P t y=y)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (write:ℝ→↥c.val→M):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ→
    ∀(i:↥c.val)(K:Set (ℝ×Ω)),IsCompact K→
    K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d→
    let X:=originalChargedScaledCorotatingEvent J i Γ Φ
    ∃η>0,∃m>0,∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
      let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) (chargedGaussianAngleProjection z)
      let v:=originalSharpExtremeTimeMinusDriftTangent (axisRead 1 z) w
      let k:=mfderiv NativeSpaceTimeModel STModel (X ε) z v
      H.g (X ε z) k k≤ -m:=by
  classical
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro J A Γ W Φ complete i K Kc hK X
  obtain ⟨owns,gs,gp,pde,_,pinv,rad,rW,sm,init,ic,grp,inv,iso,φper,stat,comm,wr⟩:=complete
  let e:=chartAt Ω i
  let vel:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
  let T₀:=fun p:ℝ×Ω=>originalSharpExtremeTimelikeLine p.1 (vel p.2)
  let point:=fun (t:ℝ)(p:ℝ×Ω)=>originalChargedNativePhaseVector (t,p.1,p.2)
  let G:=fun (ε t:ℝ)(p:ℝ×Ω)=>restMassActualNativeSpacetimeTensorPull (X ε) H.g (point t p)
  let L:=actualCorotatingLimitingMetric A Γ W Φ i
  let Z:= Ioi (0:ℝ)×ˢball (e i) (A i).d
  let π:=fun z:E=>(axisRead 1 z,chargedGaussianAngleProjection z)
  have pRead(t:ℝ)(p:ℝ×Ω):π (point t p)=p:=by
    ext <;> simp [π,point,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
  have target:K⊆Ioi (0:ℝ)×ˢe.target:=fun p hp=>⟨(hK hp).1,(A i).sub ((A i).ball (ball_subset_closedBall (hK hp).2))⟩
  obtain ⟨L₀,Lsm,Lread,_⟩:=
    the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room
      A owns Γ gs gp pde rad W Φ rW sm init ic grp inv iso stat i
  have LE(t:ℝ)(p:ℝ×Ω)(pK:p∈K):L (point t p)=L₀ p:=by
    have pZ:π (point t p)∈Z:= (pRead t p).symm ▸ hK pK
    exact (Lread (point t p) pZ).trans (congrArg L₀ (pRead t p))
  have contL:ContinuousOn L₀ K:=by
    intro p hp
    have openZ:IsOpen Z:=isOpen_Ioi.prod isOpen_ball
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_pi.mpr (fun a=>continuousAt_pi.mpr (fun b=>?_))
    exact (Lsm a b).continuousOn.continuousAt (openZ.mem_nhds (hK hp))
  have contT:ContinuousOn T₀ K:=by
    intro p hp
    obtain ⟨_,wm,_⟩:=each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i p.2 (hK hp).2
    have v:ContinuousAt (fun q:ℝ×Ω=>vel q.2) p:=ContinuousAt.comp (g:=vel) (f:=fun q:ℝ×Ω=>q.2) wm.continuousAt continuousAt_snd
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_pi.mpr (fun a=>?_);fin_cases a
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (continuousAt_fst.mul v.fst).neg
    · exact (continuousAt_fst.mul v.snd).neg
  have negative(p:ℝ×Ω)(hp:p∈K):frameTwoEval (L₀ p) (T₀ p) (T₀ p)<0:=by
    let z:=point 0 p
    have hz:π z=p:=pRead 0 p
    have hr:axisRead 1 z=p.1:=congrArg Prod.fst hz
    have hy:chargedGaussianAngleProjection z=p.2:=congrArg Prod.snd hz
    let M:FourMatrix:=fun a b=>actualNHDegenerateStaticTimeModel
      (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2))
      (Γ (e.symm p.2)) p.1 (vel p.2) (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b))
    have eq:L₀ p=M:=by
      rw [←LE 0 p hp]
      ext a b
      have rr:0<axisRead 1 z:=hr.symm ▸ (hK hp).1
      have yy:chargedGaussianAngleProjection z∈ball (chartAt Ω i i) (A i).d:=hy.symm ▸ (hK hp).2
      have exactSlot:=the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
        A owns Γ gs gp pde rad W Φ rW sm init ic grp inv iso stat i z rr yy a b
      rw [hr,hy] at exactSlot
      exact exactSlot
    rw [eq]
    exact (the_lapse_scaled_time_line_with_its_genuine_negative_angular_drift_has_exact_negative_square_in_the_full_degenerate_Ernst_model
      _ _ _ _ (gp (e.symm p.2)) (hK hp).1).2.2
  obtain ⟨δ,δp,words⟩:=
    both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus
      R c up per T tp D ch u V N model A owns Γ gs gp pde rad W Φ rW sm init ic grp inv iso φper i K Kc target false
  have rate(a b:Ix4):∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀t:ℝ,∀p∈K,|G ε t p a b-L₀ p a b|≤B*ε:=by
    obtain ⟨B,B0,estimate⟩:=words a b []
    refine ⟨B,B0,?_⟩
    intro ε ep t p hp
    have zK:π (point t p)∈K:=(pRead t p).symm ▸ hp
    have h:|G ε t p a b-L (point t p) a b|≤B*ε:=estimate ε ep (point t p) zK
    rwa [LE t p hp] at h
  obtain ⟨B,B0,m,mp,η,ηp,_,price⟩:=
    the_full_sixteen_actual_metric_errors_on_an_original_compact_launch_pay_both_the_linear_error_and_uniform_strict_gap_for_its_own_moving_timelike_direction
      K Kc L₀ G T₀ contL contT negative δ δp rate
  refine ⟨η,ηp,m,mp,?_⟩
  intro ε ep z zK w v k
  let p:=π z
  let t:=axisRead 0 z
  have q:point t p=z:=tod5_original_native_extreme_phase_records_every_original_time_radius_and_angular_column z
  have paid:frameTwoEval (G ε t p) (T₀ p) (T₀ p)≤ -m:=(price ε ep t p zK).2
  have line:=the_real_extreme_time_minus_drift_line_is_the_actual_tangent_of_the_same_written_metric_with_unit_time_and_its_exact_two_angular_entries
      (X ε) H.g (point t p) p.1 (vel p.2)
  have physical:=line.2.le.trans paid
  rw [q] at physical
  exact physical
 
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_unchanged_extreme_metric_already_pays_its_uniform_timelike_old_drift_directly_from_the_true_static_limit
