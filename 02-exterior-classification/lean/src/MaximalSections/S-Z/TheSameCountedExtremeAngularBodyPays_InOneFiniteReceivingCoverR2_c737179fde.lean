import C30RTod5TheActualChargedExtremeLaunchSuppliesTheSamePositiveBarrierAndCurvatureToleranceOnEveryTrulyMeasuredPhysicalCutR2
import C30RTod5TheSameCountedDegenerateGaussianAndItsLiteralThreePotentialTracePayAWholeActualAngularTravelCoverBeforeTheLateFillingR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
open MeasureTheory Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

set_option maxHeartbeats 0 in

theorem c30rTod5_the_same_counted_charged_extreme_end_pays_every_true_closed_shoulder_first_jet_and_both_barrier_signs_before_choosing_any_actual_filling
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
 (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI : IsManifold PC ∞ ↥c.val := model.2.1
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→

 ∀(J₀:ℝ→↥c.val→M)(horizon:↥c.val→V₃),
 (∀ᶠ s:ℝ in atTop,∀y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))→
 (∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)))→

 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c.val=>chartAt Y k) (fun _=>univ)
  (fun k=>Metric.ball (chartAt Y k k) (A k).d) (fun _ _ _ _=>True)
  (fun k U d B=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ D.P.eval up horizon k (Icc (1/2:ℝ) 1×ˢU) d B ∧
    ∃m>0,∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1×ˢU→
    let raw:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j k Γ Φ ε) (c30rGlobalSharpTensor Qe s)
    let ref:=originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up k s
    DifferentiableAt ℝ raw z ∧ DifferentiableAt ℝ ref z ∧
      ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
        ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet ref z‖≤B*ε→(G z).det<0 ∧
        ActualMaterialPowerSignsAt G ε 1 (1/2) m true z):=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ geom.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 unfold ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle
 refine the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
    (fun k:↥c.val=>chartAt Y k) (mem_chart_source Y) (fun _=>univ) (fun _=>isOpen_univ) (fun _=>mem_univ _)
    (fun k=>Metric.ball (chartAt Y k k) (A k).d) (fun _=>Metric.isOpen_ball)
    (fun k=>Metric.mem_ball_self (A k).positive.2) (fun _ _ _ _=>True) (fun k U d B=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ D.P.eval up horizon k (Icc (1/2:ℝ) 1×ˢU) d B ∧
    ∃m>0,∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1×ˢU→
    let raw:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j k Γ Φ ε) (c30rGlobalSharpTensor Qe s)
    let ref:=originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up k s
    DifferentiableAt ℝ raw z ∧ DifferentiableAt ℝ ref z ∧
      ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
        ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet ref z‖≤B*ε→(G z).det<0 ∧
        ActualMaterialPowerSignsAt G ε 1 (1/2) m true z) ?_
 intro i U hc hsub
 let K:=Icc (1/2:ℝ) 1 ×ˢ U
 have Kc:IsCompact K:=isCompact_Icc.prod hc
 have Kp:K⊆Ioi (0:ℝ) ×ˢ Metric.ball (chartAt Y i i) (A i).d:=fun x hx=>
   ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hx.1.1,hsub hx.2⟩
 have Kb:K⊆Icc (1/2:ℝ) 2 ×ˢ Metric.ball (chartAt Y i i) (A i).d:=fun x hx=>
   ⟨⟨hx.1.1,hx.1.2.trans (by norm_num)⟩,hsub hx.2⟩
 obtain ⟨d₁,dp₁,B,bp,jet⟩:=
   the_original_counted_physical_extreme_horizon_and_its_own_three_ADM_traces_alone_pay_its_nonlinear_ADM_switch_jet_before_any_global_maximal_graph_or_sharp_interior_is_required
    adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init
    ic grp inv iso per station comm static J₀ horizon clocked trace i K Kc Kp
 obtain ⟨d₂,dp₂,m,mp,signs⟩:=c30rTod5_the_same_actual_extreme_angular_launch_compactum_controls_the_curvatures_of_every_measured_late_power_graph_in_its_true_physical_frame
    adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init
    ic grp inv iso per station comm static J₀ horizon clocked trace i K Kc Kb B bp
 refine ⟨⟨1,one_pos,1,one_pos,trivial⟩,min d₁ d₂,lt_min dp₁ dp₂,B,bp,?_,m,mp,?_⟩
 · intro ε he s hs z hz
   exact jet ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ s hs z hz
 · intro ε he s hs z hz
   exact signs ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ s hs z hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_counted_charged_extreme_end_pays_every_true_closed_shoulder_first_jet_and_both_barrier_signs_before_choosing_any_actual_filling
