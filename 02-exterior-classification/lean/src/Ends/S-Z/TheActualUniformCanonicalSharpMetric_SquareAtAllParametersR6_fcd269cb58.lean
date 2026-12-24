import C30RSeatEndsTheOriginalDegenerateScaledCorotatingEventReadsItsOwnRegisteredStationaryTimeAsTheExactFirstCovectorDividedByItsTrueScaleOnTheWholePositiveGermR2
import C30RSeatEndsTheActualChargedGaussianAngularLaunchOfEveryDegenerateEndReadsTheSameStrictlyTimelikeUnitRatioLimitJointlyOnTheFullErnstIntervalR7
import C30RSeatEndsTheUniformAllParameterPhysicalSharpTensorRemainderAndTimelikeStationaryModelGiveOneInverseClockMarginOnEachCompactExtremeLaunchRoom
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

/-- This estimate is on the original scaled writer, not on the abstract
limit alone. Radius = ε at the chosen evaluation point. -/
theorem the_all_order_sharp_estimate_on_this_same_physical_extreme_writer_pays_the_registered_inverse_clock_on_its_true_compact_unit_radius_slice
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)(ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))(p0:∀y,P (orientedStationaryTime up 0) y=y)
 (horizon:C→(ℝ×(ℝ×ℝ)))(hm:ContMDiff PC 𝓘(ℝ,ℝ×(ℝ×ℝ)) ∞ horizon)
 (Φ:C×ℝ→C)(inv:∀s y,Γ (Φ (y,s))=Γ y)
 (time:M→ℝ)(w:ℝ)(wp:0<w)(clock:∀r∈Ioo (0:ℝ) w,∀v y,time (j r (v,y))=orientedStationaryTime up (v+Γ y/r))
 (B:ℝ)(bp:0<B)(cap:∀y,Γ y≤B)
 (i:C)(K:Set Ω)(kc:IsCompact K)(sub:K⊆Metric.ball (chartAt Ω i i) (A i).d)
 (sharp:∀K':Set (ℝ×Ω),IsCompact K'→K'⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d→
  let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
  let X:=originalChargedScaledCorotatingEvent j i Γ Φ
  ∃δ>0,∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K',
    |gncActualOrdinaryWord I (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z-
    gncActualOrdinaryWord I (fun q=>originalSharpExtremePhysicalLimit A Γ horizon P up i s q a b) z|≤L*ε):
 ∃η>0,∃m>0,∀ε∈Ioo (0:ℝ) η,∀y∈K,∀s∈Icc (0:ℝ) 1,
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let z:=originalChargedNativePhaseVector (0,1,y)
 let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z
 G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial (time∘X) z)≤ -m/ε^2:=by
 let e:=chartAt Ω i
 let v:=fun y:Ω=>originalChargedNativePhaseVector (0,1,y)
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let f:=fun (s:ℝ)(y:Ω)=>originalSharpExtremePhysicalLimit A Γ horizon P up i s (v y)
 let G:=fun (ε s:ℝ)(y:Ω)=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) (v y)
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 have coords(y:Ω):axisRead 1 (v y)=1 ∧ chargedGaussianAngleProjection (v y)=y:=by
   constructor
   · simp [v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
   · ext <;>simp [v,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 let K':=({1}:Set ℝ)×ˢK
 have KT:K'⊆Ioi (0:ℝ)×ˢMetric.ball (e i) (A i).d:=by
   intro k hk
   have eq:k.1=1:=hk.1
   exact ⟨by rw [Set.mem_Ioi,eq];norm_num,sub hk.2⟩
 obtain ⟨δ,dp,bound⟩:=sharp K' (isCompact_singleton.prod kc) KT
 have rate(a b:Ix4):∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀y∈K,|G ε s y a b-f s y a b|≤L*ε:=by
   obtain ⟨L,L0,est⟩:=bound a b []
   refine ⟨L,L0,?_⟩
   intro ε er s hs y hy
   have live:v y∈π ⁻¹' K':=by
     change axisRead 1 (v y)∈({1}:Set ℝ) ∧ chargedGaussianAngleProjection (v y)∈K
     rw [(coords y).1,(coords y).2]; exact ⟨Set.mem_singleton _,hy⟩
   exact est ε er s hs (v y) live
 have joint(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(y:Ω)(hy:y∈K):
    ContinuousAt (fun z:ℝ×Ω=>f z.1 z.2) (s,y) ∧ Matrix.det (f s y)<0 ∧ c30rTod5ActualClockDualSquare (f s y) stationTime<0:=
    the_original_charged_Gaussian_launch_of_the_same_density_and_stationary_screen_has_a_continuous_joint_Ernst_model_with_actual_negative_clock_inverse_at_unit_ratio A owns Γ gs gp pde P up ps p0 horizon hm i s y hs (sub hy)
 obtain ⟨δ₁,dp₁,m,mp,_,safe⟩:=the_uniform_physical_Ernst_family_on_the_unit_radius_launch_of_a_compact_angular_room_has_one_common_negative_inverse_clock_margin K kc f G (fun s hs y hy=>(joint s hs y hy).1) (fun s hs y hy=>(joint s hs y hy).2) δ dp rate
 refine ⟨min δ₁ (w/B),lt_min dp₁ (div_pos wp bp),m,mp,?_⟩
 intro ε er y hy s hs
 have small:ε∈Ioo (0:ℝ) δ₁:=⟨er.1,er.2.trans_le (min_le_left _ _)⟩
 have width:Γ (e.symm y)*ε<w:=by
   have lim:ε*B<w:=(lt_div_iff₀ bp).mp (er.2.trans_le (min_le_right _ _))
   exact (mul_le_mul_of_nonneg_right (cap _) er.1.le).trans_lt (by simpa only [mul_comm] using lim)
 have a:=coords y
 have tar:y∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall (sub hy)))
 have hr:=the_clock_of_the_genuine_density_normalized_corotating_event_has_the_original_first_covector_at_scale_epsilon_with_no_angular_or_radial_error j time up Γ gs.continuous gp Φ inv w clock i ε er.1 (v y) (by rw [a.1];exact zero_lt_one) (by rw [a.2];exact tar) (by simpa only [a.1,a.2,mul_one] using width)
 obtain ⟨det,c⟩:=safe ε small s hs y hy
 refine ⟨det,(le_div_iff₀ (sq_pos_of_pos er.1)).mpr ?_⟩
 rw [mul_comm,hr.2.2];exact c
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_all_order_sharp_estimate_on_this_same_physical_extreme_writer_pays_the_registered_inverse_clock_on_its_true_compact_unit_radius_slice
