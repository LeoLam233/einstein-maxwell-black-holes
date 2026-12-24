import C30RTod5EachCompactActualExtremeLaunchHasOnePhysicalCompensatedTimePriceBeforeAnyLateSignedCut
import C30RSeatEndsTheSameActualOrdinaryGaussianSharpRimHasOneClosedPhysicalAngularCoverOneLateTruncationAndUniformConstantsForBothInstalledPowerBarriersAndTheWholeMetricJetR2

namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive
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



local notation "X" => (ℝ×Ω)

omit [T2Space C] [CompactSpace C] [Nonempty C] [SecondCountableTopology C]
  [MeasurableSpace C] [BorelSpace C] [PreconnectedSpace C] in
def C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
    (Qe:ActualNormalizedErnstPotentials H)(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
    (Γ:C→ℝ)(Φ:C×ℝ→C)(P:ℝ→C→C)(up:Bool)(tr:C→ℝ×ℝ×ℝ)(i:C)
    (K:Set X)(δ B:ℝ):Prop:=
  let V:=originalChargedScaledCorotatingEvent j i Γ Φ
  let model:=fun s=>originalSharpExtremePhysicalLimit A Γ tr P up i s
  ∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
    let G:=restMassActualNativeSpacetimeTensorPull (V ε) (c30rGlobalSharpTensor Qe s)
    ‖actualPhysicalFullMetricJet (fun w=>c30rTod5GenuineNativeTemporalCutoff (G w) (model s w) (originalPhysicalRatioCutoffProfile false w)) z-
      actualPhysicalFullMetricJet (model s) z‖≤B*ε

omit [T2Space C] [CompactSpace C] [Nonempty C] [SecondCountableTopology C]
  [MeasurableSpace C] [BorelSpace C] [PreconnectedSpace C] in
def C30RTod5TheActualExtremeLaunchUniformStationaryCompensation
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
    (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)(P:ℝ→C→C)(up:Bool)
    (tr:C→ℝ×ℝ×ℝ)(i:C)(K:Set X)(δ B:ℝ):Prop:=
  let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm)
  ∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
    ∀(G:Cov2)(h:E→E)(v:E)(ε a:ℝ),0<ε→ε<δ→a≠0→DifferentiableAt ℝ h z→
    fderiv ℝ h z (c30rTod5CanonicalTravelSlots.symm (1,0,(-axisRead 1 z) • w (chargedGaussianAngleProjection z)))=a • v→
    ‖actualPhysicalFullMetricJet (fun w=>(actualChartJacobian h w).transpose*(G w)*actualChartJacobian h w) z-
      actualPhysicalFullMetricJet (originalSharpExtremePhysicalLimit A Γ tr P up i s) z‖≤B*ε→
    actualFillingPair4 (G z) v v<0

set_option maxHeartbeats 0 in
/-- The uncut original charged Gaussian estimate is paid on its own compact
angle images. Its first jet and the true compact timelike reserve are paired
before choosing either the actual cutoff or an Ernst parameter. -/
theorem c30rTod5_the_same_original_extreme_angular_body_chooses_its_real_uniform_receiving_cover_with_the_uncut_nonlinear_jet_and_actual_time_margin
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (Qe:ActualNormalizedErnstPotentials H)
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀y,0<Γ y)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)(Φ:C×ℝ→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P (orientedStationaryTime up z.1) z.2))
 (p0:∀y,P (orientedStationaryTime up 0) y=y)
 (tr:C→ℝ×ℝ×ℝ)(tg:ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr)
 (paid:∀i:C,∀K:Set X,IsCompact K→K⊆Ioi 0×ˢMetric.ball (chartAt Ω i i) (A i).d→
  ∃δ>0,∃B≥0,C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ P up tr i K δ B):
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:C=>chartAt Ω k)
  (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A k).d)
  (fun _ _ _ _=>True)
  (fun i U δ B=>
   C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ P up tr i (Icc (1/2:ℝ) 1×ˢU) δ B ∧
   C30RTod5TheActualExtremeLaunchUniformStationaryCompensation A Γ P up tr i (Icc (1/2:ℝ) 1×ˢU) δ B):=by
  unfold ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle
  refine the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
    (fun i:C=>chartAt Ω i) (mem_chart_source Ω) (fun _=>univ) (fun _=>isOpen_univ) (fun _=>mem_univ _)
    (fun i=>Metric.ball (chartAt Ω i i) (A i).d) (fun _=>Metric.isOpen_ball)
    (fun i=>Metric.mem_ball_self (A i).positive.2) (fun _ _ _ _=>True)
    (fun i U δ B=>
      C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ P up tr i (Icc (1/2:ℝ) 1×ˢU) δ B ∧
      C30RTod5TheActualExtremeLaunchUniformStationaryCompensation A Γ P up tr i (Icc (1/2:ℝ) 1×ˢU) δ B) ?_
  intro i U Uc Ub
  let K:=Icc (1/2:ℝ) 1×ˢU
  have kc:IsCompact K:=isCompact_Icc.prod Uc
  have kl:K⊆Ioi 0×ˢMetric.ball (chartAt Ω i i) (A i).d:=fun x hx=>
    ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (show (1/2:ℝ)≤x.1 from hx.1.1),Ub hx.2⟩
  obtain ⟨d,dp,B,bp,jet⟩:=paid i K kc kl
  obtain ⟨δ,δp,margin⟩:=c30rTod5_the_genuine_degenerate_launch_pays_one_active_timelike_threshold_in_its_own_scale_for_every_point_of_a_compact_physical_ratio
    A owns Γ gs gp pde P up ps p0 tr tg i K kc kl B bp
  refine ⟨⟨1,zero_lt_one,1,zero_lt_one,trivial⟩,min d δ,lt_min dp δp,B,bp,?_⟩
  constructor
  · intro ε εm s hs z hz
    exact jet ε ⟨εm.1,εm.2.trans_le (min_le_left _ _)⟩ s hs z hz
  · intro s hs z hz G h v ε a ep eδ an hd hv j
    exact margin s hs z hz G h v ε a ep (eδ.trans_le (min_le_right _ _)) an hd hv j

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_original_extreme_angular_body_chooses_its_real_uniform_receiving_cover_with_the_uncut_nonlinear_jet_and_actual_time_margin
