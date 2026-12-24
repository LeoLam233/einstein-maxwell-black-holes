import C30RTod5TheOriginalChargedGaussianLaunchHasItsOwnJointCanonicalMetricAndCompensatedTimeAtEveryPositiveRatioR3
import C30RTod5TheActualScaledExtremeFirstJetControlsItsPhysicalSignedSwitchThroughTheGenuineInverseDifferentialR2

namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]


/-- The entire physical angular launch, ratio interval, and allowed
Ernst values pay a common first-jet tolerance before a cutoff of
the actual doubled orbit is chosen. -/
theorem c30rTod5_the_genuine_degenerate_launch_pays_one_active_timelike_threshold_in_its_own_scale_for_every_point_of_a_compact_physical_ratio
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))
 (p0:∀y,P (orientedStationaryTime up 0) y=y)
 (tr:C→ℝ×ℝ×ℝ)(tg:ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr)
 (i:C)(K:Set (ℝ×Ω))(kc:IsCompact K)
 (live:K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d)
 (B:ℝ)(bp:0≤B):
 let W:=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm)
 ∃δ>0,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
   ∀(G:Cov2)(h:E→E)(v:E)(ε a:ℝ),0<ε→ε<δ→a≠0→DifferentiableAt ℝ h z→
   fderiv ℝ h z (c30rTod5CanonicalTravelSlots.symm (1,0,(-axisRead 1 z) • W (chargedGaussianAngleProjection z)))=a • v→
   ‖actualPhysicalFullMetricJet (fun w=>(actualChartJacobian h w).transpose*(G w)*actualChartJacobian h w) z -
      actualPhysicalFullMetricJet (originalSharpExtremePhysicalLimit A Γ tr P up i s) z‖≤B*ε→
   actualFillingPair4 (G z) v v<0:=by
 intro W
 let X:=Icc (0:ℝ) 1×ˢK
 let M (p:ℝ×ℝ×Ω):Matrix Ix4 Ix4 ℝ := originalSharpExtremePhysicalLimit A Γ tr P up i p.1
   (originalChargedNativePhaseVector (0,p.2.1,p.2.2))
 let V (p:ℝ×ℝ×Ω):E:=c30rTod5CanonicalTravelSlots.symm (1,0,(-p.2.1) • W p.2.2)
 have geom (p:ℝ×ℝ×Ω)(hp:p∈X):
     ContinuousAt M p ∧ ContinuousAt V p ∧ actualFillingPair4 (M p) (V p) (V p)<0:=
   c30rTod5_the_actual_original_extreme_gaussian_launch_owns_its_true_compensated_time_and_full_canonical_tensor_jointly_at_every_positive_ratio
     A owns Γ gs gp pde P up ps p0 tr tg i p.1 p.2.1 p.2.2 hp.1 (live hp.2).1 (live hp.2).2
 obtain ⟨δ,dp,one⟩:=c30rTod5_the_same_actual_active_extreme_first_jet_retains_the_transported_compensated_time_direction_on_every_small_physical_scale
   X (isCompact_Icc.prod kc) M V (fun p hp=>(geom p hp).1.continuousWithinAt)
   (fun p hp=>(geom p hp).2.1.continuousWithinAt) (fun p hp=>(geom p hp).2.2) B bp
 refine ⟨δ,dp,?_⟩
 intro s ss z hz G h v ε a ep εd an hd hv j
 let p:ℝ×ℝ×Ω:=(s,axisRead 1 z,chargedGaussianAngleProjection z)
 have match':originalSharpExtremePhysicalLimit A Γ tr P up i s z=M p:=by
   let w:=originalChargedNativePhaseVector (0,p.2.1,p.2.2)
   have aw:chargedGaussianAngleProjection w=p.2.2:=by
     ext <;> simp [w,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have rw₀:axisRead 1 w=p.2.1:=by
     simp [w,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
   ext a b
   change originalSharpExtremePhysicalLimit A Γ tr P up i s z a b=
     originalSharpExtremePhysicalLimit A Γ tr P up i s w a b
   simp only [originalSharpExtremePhysicalLimit,aw,rw₀,p]
 exact one p ⟨ss,hz⟩ G (originalSharpExtremePhysicalLimit A Γ tr P up i s) h z v ε a ep εd an hd hv match' j

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_genuine_degenerate_launch_pays_one_active_timelike_threshold_in_its_own_scale_for_every_point_of_a_compact_physical_ratio
