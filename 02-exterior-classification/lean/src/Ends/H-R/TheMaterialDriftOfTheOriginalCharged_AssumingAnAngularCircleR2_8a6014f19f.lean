import C30RSeatEndsEveryActualCoordinateRoomOfTheChargedAngularScreenReadsOneSmoothPositiveIntrinsicGramOnItsWholeGenuineTargetIncludingAwayFromItsCenteredGaussianBall
import C30RSeatEndsTheCompleteMaterialDriftFlowOfTheOriginalSolenoidalDensityPreservesItsVeryOwnPhysicalAngularMetricOnAllTangentPairsAtAllActualTimesR7
import C30RTod5TheActualCompactMeasuredAngularActionHasOneCommonPositiveReturnFromItsOwnModTwoBoundaries
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]



open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
/-- The actual material flow, not an auxiliary rotation, has one common
period on the whole original angular surface. The mod-two cycles here are
those of the true R20 truncation; they do not specify an angular field. -/
theorem the_real_material_drift_of_the_same_intrinsic_zero_gravity_screen_returns_to_every_true_angular_label_at_one_common_positive_time
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (cycles:∀z:NativeChain C 1,nativeDel1 C z=0→∃v:NativeChain C 2,nativeDel2 C v=z):
 ∃T>0,∀y:C,Φ (y,T)=y:=by
 classical
 letI:MetricSpace C:=TopologicalSpace.metrizableSpaceMetric C
 letI:LocallyPathConnectedSpace C:=ChartedSpace.locallyPathConnectedSpace (H:=Y) C
 letI:ConnectedSpace C:={ toNonempty := inferInstance }
 letI:PathConnectedSpace C:=pathConnectedSpace_iff_connectedSpace.mpr inferInstance
 let P:=fun (s:ℝ)(y:C)=>Φ (y,s)
 have group(s t:ℝ)(x:C):P (s+t) x=P s (P t x):=by rw [add_comm];exact grp x t s
 have joint:ContMDiff (RModel.prod PC) PC ∞ (fun q:ℝ×C=>P q.1 q.2):=sm.comp (contMDiff_snd.prodMk contMDiff_fst)
 have iso:=the_complete_flow_of_the_actual_original_charged_density_drift_is_a_genuine_all_time_isometry_of_its_own_physical_angular_metric A owns Γ gs gp pde W Φ read sm init ic grp
 obtain ⟨sy,pos,smooth⟩:=each_true_full_angular_chart_of_the_genuine_charged_horizon_reads_the_same_smooth_positive_physical_tangent_Gram_on_its_entire_target A owns Γ gs gp pde
 exact c30rTod5_the_actual_measured_stationary_angle_action_returns_at_one_true_positive_time_from_its_own_angular_mod_two_boundaries
   (Classical.choice (inferInstance:Nonempty C)) P init group joint (actualOriginalChargedTangentGramCLM A) (actualOriginalChargedFullRoomGram A)
   iso (fun _ _ _ _ _=>rfl) sy pos smooth cycles
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_material_drift_of_the_same_intrinsic_zero_gravity_screen_returns_to_every_true_angular_label_at_one_common_positive_time
