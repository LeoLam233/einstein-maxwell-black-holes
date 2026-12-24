import C30RSeatEndsTheActualChargedGaussianAngularLaunchOfEveryDegenerateEndReadsTheSameStrictlyTimelikeUnitRatioLimitJointlyOnTheFullErnstIntervalR7
import C30RSeatEndsTheFullGenuineFourSlotRemainderControlsTheActualMovingTimeLineAndPreservesItsUniformTimelikeGapOverTheSameCompactExtremeModelR2
import C30RSeatEndsEachOriginalChargedScreenOfTheActuallyNormalizedCanonicalExtremeEndHasItsTrueAngularTimeLegAndExactNegativeSquareInTheSameFullLimitingFourMetricR2
import C30RSeatEndsTheExtremeTimeMinusDriftLineInTheTrueScaledSpacetimeWriterEvaluatesTheActualMetricOnItsLiteralMovingFourDimensionalTangentR3
import C30RSeatEndsEveryPositiveRadialRatioOfTheWrittenExtremeCanonicalModelIsExactlyTheSameUnitRatioMatrixWithItsTrueRadialAndTemporalLegRescaledR2
open Set Function Filter Topology Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 Tod3.StationaryRicci WedgeEdge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]

theorem the_complete_Ernst_family_on_the_same_actual_degenerate_end_possesses_the_uniformly_timelike_genuine_time_minus_radial_ratio_times_angular_drift_line_and_its_full_metric_price_on_every_compact_positive_ratio_angular_launch
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)(ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))(p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (Φ:C×ℝ→C)
 (i:C)(K:Set (ℝ×Ω))(kc:IsCompact K)(sub:K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d)
 (sharp:∀K':Set (ℝ×Ω),IsCompact K'→K'⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d→
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let X:=originalChargedScaledCorotatingEvent j i Γ Φ
  ∃δ>0,∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K',
    |gncActualOrdinaryWord I (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z-
    gncActualOrdinaryWord I (fun q=>originalSharpExtremePhysicalLimit A Γ horizon P up i s q a b) z|≤L*ε):
 ∃L≥0,∃m>0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀t:ℝ,∀p∈K,
 let z:=originalChargedNativePhaseVector (t,p.1,p.2)
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) p.2
 let v:=originalSharpExtremeTimeMinusDriftTangent p.1 w
 let k:=mfderiv NativeSpaceTimeModel STModel X z v
 let u:=originalSharpExtremeTimelikeLine p.1 w
 let M:=originalSharpExtremePhysicalLimit A Γ horizon P up i s z
 let trueSquare:ℝ:=c30rGlobalSharpTensor Qe s (X z) k k
 v.ofLp=u ∧ |trueSquare-frameTwoEval M u u|≤L*ε ∧ trueSquare≤ -m ∧ frameTwoEval M u u<0:=by
 classical
 let e:=chartAt Ω i
 let v:=fun (t:ℝ)(p:ℝ×Ω)=>originalChargedNativePhaseVector (t,p.1,p.2)
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 let Z:=Icc (0:ℝ) 1 ×ˢ K
 let U:=fun p:ℝ×(ℝ×Ω)=>originalSharpExtremeTimelikeLine p.2.1 (w p.2.2)
 let unit:=fun (q:ℝ×Ω)=>originalSharpExtremePhysicalLimit A Γ horizon P up i q.1 (v 0 (1,q.2))
 let f:ℝ×(ℝ×Ω)→Matrix Ix4 Ix4 ℝ:=fun p a b=>actualExtremeRadialBasisScale p.2.1 a*actualExtremeRadialBasisScale p.2.1 b*(unit (p.1,p.2.2) a b)
 let F:=fun (ε t:ℝ)(p:ℝ×(ℝ×Ω))=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe p.1) (v t p.2)
 have coords(t:ℝ)(p:ℝ×Ω):axisRead 1 (v t p)=p.1 ∧ chargedGaussianAngleProjection (v t p)=p.2:=by
   constructor
   · simp [v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
   · ext <;>simp [v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 have eq(t:ℝ)(p:ℝ×(ℝ×Ω))(rp:0<p.2.1):originalSharpExtremePhysicalLimit A Γ horizon P up i p.1 (v t p.2)=f p:=by
   funext a b
   simp only [f,unit,originalSharpExtremePhysicalLimit,(coords t p.2).1,(coords t p.2).2,(coords 0 (1,p.2.2)).1,(coords 0 (1,p.2.2)).2]
   exact each_positive_native_ratio_of_the_original_extreme_canonical_model_is_the_unit_ratio_matrix_on_its_exact_rescaled_time_and_radial_basis _ _ _ rp _ _ _ _ _ _ _ _
 have jnt:ContinuousOn f Z:=by
   intro p hp
   have live:=sub hp.2
   have ca:ContinuousAt unit (p.1,p.2.2):=(the_original_charged_Gaussian_launch_of_the_same_density_and_stationary_screen_has_a_continuous_joint_Ernst_model_with_actual_negative_clock_inverse_at_unit_ratio A owns Γ gs gp pde P up ps p0 horizon hm i p.1 p.2.2 hp.1 live.2).1
   have shape:ContinuousAt (fun q:ℝ×(ℝ×Ω)=>(q.1,q.2.2)) p:=by fun_prop
   have radius:ContinuousAt (fun q:ℝ×(ℝ×Ω)=>q.2.1) p:=by fun_prop
   have sc(a:Ix4):ContinuousAt (fun q:ℝ×(ℝ×Ω)=>actualExtremeRadialBasisScale q.2.1 a) p:=by
     by_cases a0:a=0
     · simpa [actualExtremeRadialBasisScale,a0] using radius
     · by_cases a1:a=1
       · simp only [actualExtremeRadialBasisScale,if_neg a0,if_pos a1]
         exact ContinuousAt.comp (g:=fun s:ℝ=>s⁻¹) (f:=fun q:ℝ×(ℝ×Ω)=>q.2.1) (x:=p) (continuousAt_inv₀ (ne_of_gt live.1)) radius
       · simpa [actualExtremeRadialBasisScale,a0,a1] using (continuousAt_const : ContinuousAt (fun _:ℝ×(ℝ×Ω)=>(1:ℝ)) p)
   apply ContinuousAt.continuousWithinAt
   refine continuousAt_pi.mpr (fun a=>continuousAt_pi.mpr (fun b=>?_))
   have read:ContinuousAt (fun q:ℝ×(ℝ×Ω)=>unit (q.1,q.2.2) a b) p:=by
     have cu : ContinuousAt (unit ∘ (fun q:ℝ×(ℝ×Ω)=>(q.1,q.2.2))) p :=
        ContinuousAt.comp (g:=unit) (f:=fun q:ℝ×(ℝ×Ω)=>(q.1,q.2.2)) ca shape
     exact (continuousAt_pi.mp (continuousAt_pi.mp cu a) b)
   exact ((sc a).mul (sc b)).mul read
 have vc:ContinuousOn U Z:=by
   intro p hp
   have live:=sub hp.2
   obtain ⟨_,wm,_⟩:=each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i p.2.2 live.2
   have drift:ContinuousAt (fun q:ℝ×(ℝ×Ω)=>w q.2.2) p:=ContinuousAt.comp (g:=w) (f:=fun q:ℝ×(ℝ×Ω)=>q.2.2) wm.continuousAt (by fun_prop)
   have radius:ContinuousAt (fun q:ℝ×(ℝ×Ω)=>q.2.1) p:=by fun_prop
   apply ContinuousAt.continuousWithinAt
   refine continuousAt_pi.mpr (fun a=>?_);fin_cases a
   · exact continuousAt_const
   · exact continuousAt_const
   · exact (radius.mul drift.fst).neg
   · exact (radius.mul drift.snd).neg
 have negative(p:ℝ×(ℝ×Ω))(hp:p∈Z):frameTwoEval (f p) (U p) (U p)<0:=by
   have live:=sub hp.2
   have a:=coords 0 p.2
   have answer:=the_same_actual_canonical_extreme_model_has_its_physical_negative_time_minus_drift_line_with_exact_square_everywhere_in_the_true_co_rotating_launch_room A (fun i=>(owns i).1) Γ gp horizon P up i p.1 hp.1 (v 0 p.2) (by rw [a.1];exact live.1) (by rw [a.2];exact live.2)
   have sign:=answer.2.2
   rw [eq 0 p live.1] at sign
   simpa only [a.1,a.2,U,w,e] using sign
 obtain ⟨δ,dp,bound⟩:=sharp K kc sub
 have rate(a b:Ix4):∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀t:ℝ,∀p∈Z,|F ε t p a b-f p a b|≤L*ε:=by
   obtain ⟨L,L0,est⟩:=bound a b []
   refine ⟨L,L0,?_⟩;intro ε er t p hp
   have live:v t p.2∈π ⁻¹' K:=by
     change (axisRead 1 (v t p.2),chargedGaussianAngleProjection (v t p.2))∈K
     rw [(coords t p.2).1,(coords t p.2).2];exact hp.2
   have bound₀:|F ε t p a b-originalSharpExtremePhysicalLimit A Γ horizon P up i p.1 (v t p.2) a b|≤L*ε:=
     est ε er p.1 hp.1 (v t p.2) live
   rwa [eq t p (sub hp.2).1] at bound₀
 obtain ⟨L,Lp,m,mp,η,ep,_,safe⟩:=the_full_sixteen_actual_metric_errors_on_an_original_compact_launch_pay_both_the_linear_error_and_uniform_strict_gap_for_its_own_moving_timelike_direction Z (isCompact_Icc.prod kc) f F U jnt vc negative δ dp rate
 refine ⟨L,Lp,m,mp,η,ep,?_⟩
 intro ε er s ss t p hp
 let q:ℝ×(ℝ×Ω):=(s,p)
 have hq:q∈Z:=⟨ss,hp⟩
 obtain ⟨error,timelike⟩:=safe ε er t q hq
 have real:=the_real_extreme_time_minus_drift_line_is_the_actual_tangent_of_the_same_written_metric_with_unit_time_and_its_exact_two_angular_entries (X ε) (c30rGlobalSharpTensor Qe s) (v t p) p.1 (w p.2)
 dsimp only
 refine ⟨real.1,?_,?_,?_⟩
 · rw [real.2,eq t q (sub hp).1];exact error
 · rw [real.2];exact timelike
 · rw [eq t q (sub hp).1];exact negative q hq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_complete_Ernst_family_on_the_same_actual_degenerate_end_possesses_the_uniformly_timelike_genuine_time_minus_radial_ratio_times_angular_drift_line_and_its_full_metric_price_on_every_compact_positive_ratio_angular_launch
