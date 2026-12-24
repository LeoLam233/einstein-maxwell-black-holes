import C30RTod5TheSameCountedExtremeAngularBodyPaysBothActualNonlinearFirstJetsAndPhysicalPowerSignsInOneFiniteReceivingCoverR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

/-- A uniform measured first-jet error from the actual canonical
extreme model is all the installed graph needs. For each prescribed β∈(0,1) the strict curvature margin is of order
ε^(1−β). The order-ε metric error is smaller on the same physical room. The ambient field entering is the actual
nonlinear switch pullback or its genuine retained field. -/
private theorem tod6TheActualExtremalLocalMetricErrorPreservesBothSignedMeanCurvaturesForThePrescribedPower
    (G₀:ℝ→Cov2)(U:Set E)(J:Set C30RTod5BarrierFirstJet)(jc:IsCompact J)
    (jo:J⊆c30rTod5BarrierFirstJetDomain)(B a₀ m:ℝ)(bp:0≤B)(ap:0<a₀)(mp:0<m)
    (β:ℝ)(βlo:0<β)(βhi:β<1)
    (mdl:let sl:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope 1 β a (w 1) else 0
      ∀s∈Icc (0:ℝ) 1,∀z∈U,∀a∈Icc (0:ℝ) a₀,
      (G₀ s z).transpose=G₀ s z ∧ DifferentiableAt ℝ (G₀ s) z ∧
      (∀h∈Icc (-a) a,DifferentiableAt ℝ (sl h) z ∧ c30rTod5NativeBarrierFirstJetOf (G₀ s) (sl h) z∈J) ∧
      chartVectorDivergence (G₀ s) (stationaryGraphNormalCoord (G₀ s) (sl a)) z≤ -m*a ∧
      m*a≤chartVectorDivergence (G₀ s) (stationaryGraphNormalCoord (G₀ s) (sl (-a))) z):
    ∃η>0,∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈U,∀G:Cov2,
      DifferentiableAt ℝ G z→(G z).transpose=G z→
      ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet (G₀ s) z‖≤B*ε→
      (G z).det<0 ∧ ActualMaterialPowerSignsAt G ε 1 β (m/2) true z:=by
  obtain ⟨δ,dp,changeMean⟩:=the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts
    J jc jo (1-β) m B (sub_pos.mpr βhi) (sub_lt_self _ βlo) mp bp
  have pAt:ContinuousAt (fun e:ℝ=>e^(1-β)) 0:=
    Real.continuousAt_rpow_const _ _ (Or.inr (sub_nonneg.mpr βhi.le))
  have zsmall:(0:ℝ)^(1-β)<a₀:=by rwa [Real.zero_rpow (sub_pos.mpr βhi).ne']
  obtain ⟨r,rp,small⟩:=Metric.eventually_nhds_iff.mp (pAt.eventually (gt_mem_nhds zsmall))
  refine ⟨min δ r,lt_min dp rp,?_⟩
  intro ε ep s ss z zs G gd gs close
  let a:=ε^(1-β)
  let sl:=fun (a:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope 1 β a (w 1) else 0
  have dε:ε∈Ioo (0:ℝ) δ:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  have e0:dist ε 0<r:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos ep.1]
    exact ep.2.trans_le (min_le_right _ _)
  have amp:a∈Icc (0:ℝ) a₀:=⟨(Real.rpow_pos_of_pos ep.1 _).le,(small e0).le⟩
  obtain ⟨mSym,mDiff,slopes,minus,plus⟩:=mdl s ss z zs a amp
  have pa:=slopes a ⟨neg_le_self amp.1,le_rfl⟩
  have ma:=slopes (-a) ⟨le_rfl,neg_le_self amp.1⟩
  have down:=changeMean ε dε G (G₀ s) (sl a) z gd mDiff pa.1 gs mSym pa.2 close
  have ups:=changeMean ε dε G (G₀ s) (sl (-a)) z gd mDiff ma.1 gs mSym ma.2 close
  refine ⟨down.1,?_⟩
  unfold ActualMaterialPowerSignsAt
  simp only [if_true]
  exact ⟨down.2.1,ups.2.1,by simpa only [neg_mul, a, sl] using down.2.2.1 minus,ups.2.2.2 plus⟩

end
end EMClassification.C30RSeatEnds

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
/-- The exact compact angular launch and its already measured original
three-potential trace give a curvature tolerance before any later
physical filling is chosen. A coordinate pullback of an active switch
is admitted from its own measured first jet in the real chart only. -/
private theorem tod6TheTrueOriginalExtremalAngularLaunchControlsThePrescribedPowerInEveryMeasuredPhysicalFrame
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


 ∀(β:ℝ),0<β→β<1→∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Icc (1/2:ℝ) 2 ×ˢMetric.ball (chartAt Y i i) (A i).d→
 ∀B≥0,∃δ>0,∃m>0,
    let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ
    let raw:=fun (ε s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
    let ref:=fun s=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s
    ∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
      DifferentiableAt ℝ (raw ε s) z ∧ DifferentiableAt ℝ (ref s) z ∧
      ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
        ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet (ref s) z‖≤B*ε→
        (G z).det<0 ∧ ActualMaterialPowerSignsAt G ε 1 β m true z:=by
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
 let Jactual:=fun (s:ℝ)(y:↥c.val)=>j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))
 have transfer(y:↥c.val):Tendsto (fun s:ℝ=>let m:=Jactual s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)):=by
   apply (trace y).congr'
   filter_upwards [clocked] with s hs
   rw [hs y]
 obtain ⟨hs,_,potI,words⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static Jactual horizon (fun _ _=>rfl) transfer
 have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=model.2.2.2.2.2.2.2.2.1
 have clock:ContMDiff RModel RModel ∞ (orientedStationaryTime up):=by
   cases up
   · exact contMDiff_id.neg
   · exact contMDiff_id
 have oriented:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval (orientedStationaryTime up z.1) z.2):=
   ps.comp ((clock.comp contMDiff_fst).prodMk contMDiff_snd)
 have zero:∀y,D.P.eval (orientedStationaryTime up 0) y=y:=by
   intro y;cases up <;>simpa [orientedStationaryTime] using D.P.zero y

 intro β βlo βhi i K compact band B bp
 have foot:K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d:=fun x hx=>⟨lt_of_lt_of_le (by norm_num) (band hx).1.1,(band hx).2⟩
 have comm':∀s t x,Φ (D.P.eval (orientedStationaryTime up s) x,t)=D.P.eval (orientedStationaryTime up s) (Φ (x,t)):=fun s t x=>(comm _ _ _).symm
 obtain ⟨a₀,ap,cmb,cp,J,jc,jo,mdl⟩:=the_true_charged_extreme_launch_pays_one_compact_barrier_jet_body_and_both_physical_mean_curvature_margins_over_all_its_stationary_times_and_all_canonical_parameters
   A owns Γ gs gp pde D.P.eval up oriented zero W Φ sm init ic read comm' inv iso horizon hs potI i K compact band
   β 1 βlo βhi one_pos
 obtain ⟨δr,drp,rawWord⟩:=words i K compact foot
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let written:=fun (a s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X a) (c30rGlobalSharpTensor Qe s)
 let G₀:=fun s=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s
 have regular:∀a∈Ioo (0:ℝ) δr,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,DifferentiableAt ℝ (written a s) z:=by
   intro a ah s sh z zh
   apply differentiableAt_pi.mpr;intro k
   apply differentiableAt_pi.mpr;intro l
   obtain ⟨_,_,each⟩:=rawWord k l []
   exact ((each a ah s sh z zh).2.1).differentiableAt (by simp)
 obtain ⟨η,ηp,barrier⟩:=tod6TheActualExtremalLocalMetricErrorPreservesBothSignedMeanCurvaturesForThePrescribedPower
   G₀ (π ⁻¹' K) J jc jo B a₀ cmb bp ap cp β βlo βhi mdl
 refine ⟨min η δr,lt_min ηp drp,cmb/2,half_pos cp,?_⟩
 intro π₀ X₀ raw Gref ε ep s ss z hz
 have er:ε∈Ioo (0:ℝ) δr:=⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩
 have eη:ε∈Ioo (0:ℝ) η:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 exact ⟨regular ε er s ss z hz,(mdl s ss z hz 0 ⟨le_rfl,ap.le⟩).2.1,barrier ε eη s ss z hz⟩

end
end EMClassification.C30RSeatEnds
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

theorem c30rTod6_the_same_counted_extreme_end_has_one_physical_closed_shoulder_cover_with_both_actual_barrier_signs_for_each_prescribed_decay_exponent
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

 ∀β:ℝ,0<β→β<1→ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c.val=>chartAt Y k) (fun _=>univ)
  (fun k=>Metric.ball (chartAt Y k k) (A k).d) (fun _ _ _ _=>True)
  (fun k U d B=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ D.P.eval up horizon k (Icc (1/2:ℝ) 1×ˢU) d B ∧
    ∃m>0,∀ε∈Ioo (0:ℝ) d,∀s∈Icc (0:ℝ) 1,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈Icc (1/2:ℝ) 1×ˢU→
    let raw:=restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j k Γ Φ ε) (c30rGlobalSharpTensor Qe s)
    let ref:=originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up k s
    DifferentiableAt ℝ raw z ∧ DifferentiableAt ℝ ref z ∧
      ∀G:Cov2,DifferentiableAt ℝ G z→(G z).transpose=G z→
        ‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet ref z‖≤B*ε→(G z).det<0 ∧
        ActualMaterialPowerSignsAt G ε 1 β m true z):=by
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
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace β βlo βhi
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
        ActualMaterialPowerSignsAt G ε 1 β m true z) ?_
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
 obtain ⟨d₂,dp₂,m,mp,signs⟩:=tod6TheTrueOriginalExtremalAngularLaunchControlsThePrescribedPowerInEveryMeasuredPhysicalFrame
    adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init
    ic grp inv iso per station comm static J₀ horizon clocked trace β βlo βhi i K Kc Kb B bp
 refine ⟨⟨1,one_pos,1,one_pos,trivial⟩,min d₁ d₂,lt_min dp₁ dp₂,B,bp,?_,m,mp,?_⟩
 · intro ε he s hs z hz
   exact jet ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ s hs z hz
 · intro ε he s hs z hz
   exact signs ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ s hs z hz
end
end EMClassification.C30RSeatEnds

#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_counted_extreme_end_has_one_physical_closed_shoulder_cover_with_both_actual_barrier_signs_for_each_prescribed_decay_exponent
