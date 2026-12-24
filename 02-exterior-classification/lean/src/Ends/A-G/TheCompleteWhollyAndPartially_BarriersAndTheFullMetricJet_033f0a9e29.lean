import C30RSeatEndsEachCanonicalMixedR20PacketChoosesItsTrueOldReceivingCapAndPhaseOnlyOnceAndPaysThePhysicalInstalledSwitchFirstJetAndBothStrictOppositeBarriersOfThatVeryChoiceR2
import C30RSeatEndsTheActualWholeAngularBodyOfEitherChosenMixedR20CapHasOneUniformPositiveBarrierMarginAndFullFirstJetBoundForEveryRealLateClosedSwitchWithoutReplacingAnyReceiverR2
import C30RSeatEndsTheThreePotentialCoefficientsOfAnInstalledParametricEndCapAreExactlyTheLimitsOnItsOriginalClockZeroSectionThroughPhysicalNormalTimeEvenWhenThatTimeDivergesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
theorem both_true_mixed_end_types_of_the_canonical_roster_have_one_original_cap_on_which_the_registered_three_traces_and_all_real_old_travel_and_uniform_switch_receipts_agree
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 {old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet))}
 (W:C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=↥c.val) old (some c))
 (l:ℝ)(late:W.cut≤l){Z:Type*}[TopologicalSpace Z](mark:↥c.val≃ₜ Z)
 (D:PhysicalReferenceForOneOriginalMark R c)(pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
 (write:ℝ→↥c.val→M)
 (actual:OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe D.P mark W.time.t write)
 (enters:∀s>l,∀y,(N.product (0,W.chart.symm (s,y))).val=write s y)
 (tr:↥c.val→ℝ×ℝ×ℝ)(registered:∀y,Tendsto (fun s:ℝ=>let m:=write s y;(N.electric m,N.magnetic m,N.twist m)) atTop (𝓝 (tr y))):
 letI:ChartedSpace Ω ↥c.val:=W.charted
 letI:IsManifold PC ∞ ↥c.val:=W.manifold
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let C:=fun i:edgeComponents R.sectionSet=>↥i.val
 let I:=Option (edgeComponents R.sectionSet)
 let Ang:=C30RTod5SharpRimAngle C
 ∃(κ T η:ℝ)(G:Ω×Z→M),0<κ ∧ 0<T ∧ 0<η ∧ (∀y,D.P.eval T y=y) ∧
 OriginalFiniteTrueAllTimeRindlerAtlas H G κ ∧ (∀s y,write s y=G ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
 (∀p∈truePositiveNormalSquare η,∀s:ℝ,clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→∀y:↥c.val,
   H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (D.P.eval s y))) ∧
 ∃(A:∀z:Z,OriginalCountedPhysicalRindlerPatch H G κ z)(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)
  (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:↥c.val→OpenPartialHomeomorph ↥c.val Ω)
  (F:Finset ↥c.val)(K₀:↥c.val→Set ↥c.val)(d:ℝ),
 phase.action=D.P ∧ phase.ang=1 ∧ phase.drift=0 ∧ (∀y,X.Γ y=1) ∧
 0<d ∧ (∀y,∃j∈F,y∈K₀ j) ∧ (∀j∈F,IsCompact (K₀ j) ∧ K₀ j⊆(θ j).source) ∧
 (∀s>l,Real.exp (-s)<d→∀y:↥c.val,
   let curve(t:ℝ):M:=(N.product (t,W.chart.symm (s,phase.action.eval (-(phase.ang*t)) y))).val
   H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) ∧
 (∀j:↥c.val,(θ j).source=mark ⁻¹' (A (mark j)).near ∧
    (∀z,(θ j) z=(A (mark j)).θ (mark z)) ∧
    ∀y∈(θ j).source,c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y)=c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y)) ∧
 let B:=fun j:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A j)
 let Fp:=fun (z:ℝ×Z)=>mark (D.P.eval z.1 (mark.symm z.2))
 ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 (∀y,Tendsto (fun r:ℝ=>let m:=G ((r,r),mark y);(N.electric m,N.magnetic m,N.twist m)) (𝓝[>] 0) (𝓝 (tr y))) ∧
 ∀[fi:Fintype I],∀(atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) C),
 atlas.log (some c)=W.chart→atlas.ch (some c)=W.charted→
 ∀(b p:ℝ),0<b→0<p→p<1→∀Z₀:Set E,IsCompact Z₀→(∀z∈Z₀,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))→
 let a:=fun k:↥c.val=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let other:=fun k:↥c.val=>(atlas.angle (some c) k).source
 let γ:=fun (y:↥c.val)(v w:Ω)=>X.γ y v w
 let Power:=fun (k:↥c.val)(U:Set Ω)=>
   let j:Σ i:I,Ang i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=W.charted
   ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) (mark k) U b p Z₀ γ
 let Jet:=fun (k:↥c.val)(U:Set Ω)=>
   let j:Σ i:I,Ang i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=W.charted
   ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) (mark k) U Z₀ γ
 ∃room:↥c.val→Set Ω,(∀k,IsOpen (room k) ∧ a k k∈room k) ∧
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle a other room
  (fun k U d m=>∃hp:Power k U,originalInstalledPhysicalPowerAt hp d m)
  (fun k U d M=>∃hj:Jet k U,originalInstalledPhysicalFirstJetAt hj d M):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=W.charted
 letI:IsManifold PC ∞ ↥c.val:=W.manifold
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 letI:CompactSpace ↥c.val:=by
   obtain ⟨x,hx⟩:=c.property
   exact isCompact_iff_compactSpace.mp (show IsCompact c.val from hx ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1)
 intro C I Ang
 obtain ⟨_,_,_,κ,T,a,η,G,Z₀,ρ,kp,tp,ap,rate,ep,per,model,_,_,geom,cut,_,inside,ret,move⟩:=actual
 have event(s:ℝ)(h:l<s)(y:↥c.val):(N.product (0,W.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y):=(enters s h y).trans (cut s y)
 have flight(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(t:ℝ)(y:↥c.val)(hh:(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η):
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (D.P.eval t y)):=by
   have ex:clockedOriginalNormalMove κ t (r,r)=(r*Real.exp (κ*t),r*Real.exp (-(κ*t))):=by simp only [clockedOriginalNormalMove,mul_comm]
   exact (move (r,r) ⟨hr,hr⟩ t (ex.symm ▸ hh) y).trans (congrArg (fun z:Ω=>G (z,mark (D.P.eval t y))) ex)
 obtain ⟨A,X,phase,θ,F,K₀,d,act,ang,drift,Γ,dp,cov,kc,trav,rr⟩:=
   c30rTod5_the_actual_mixed_rim_installs_its_one_native_cap_with_a_finite_positive_width_for_its_unchanged_timelike_original_travel adm N W l late mark G κ η kp ep model event D.P pc flight
 have price:=the_actual_mixed_cap_read_in_the_already_installed_receiving_angles_has_its_own_intrinsic_screen_equal_to_the_forward_physical_pullback mark A X θ (fun i=>(rr i).1) (fun i=>(rr i).2.2.1) (fun i=>(rr i).2.2.2.2.1) (fun i=>(rr i).2.2.2.2.2.1) (fun i y h=>((rr i).2.2.2.2.2.2 y h).1)
 obtain ⟨tr₀,sm,ti,lim,final⟩:=the_same_selected_mixed_end_has_a_single_uniformly_late_physical_switch_cover_and_common_power_curvature_and_first_jet_constants_over_the_entire_original_angle adm N Qe qa qb qψ R c W l late mark D pc G κ T η kp tp ep per move event A
 have eq:tr₀=tr:=the_registered_potential_trace_on_the_actual_mixed_clock_zero_section_is_the_original_positive_diagonal_limit_on_that_very_same_angle
   (fun r y=>G ((r,r),mark y)) (fun m:M=>(N.electric m,N.magnetic m,N.twist m)) tr₀ tr lim write l (fun s _ y=>cut s y) registered
 subst tr₀
 exact ⟨κ,T,η,G,kp,tp,ep,per,model,cut,move,A,X,phase,θ,F,K₀,d,act,ang,drift,Γ,dp,cov,kc,trav,(fun i=>⟨(rr i).1,(rr i).2.2.1,fun y h=>((rr i).2.2.2.2.2.2 y h).1⟩),sm,ti,lim,final X price⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_true_mixed_end_types_of_the_canonical_roster_have_one_original_cap_on_which_the_registered_three_traces_and_all_real_old_travel_and_uniform_switch_receipts_agree
