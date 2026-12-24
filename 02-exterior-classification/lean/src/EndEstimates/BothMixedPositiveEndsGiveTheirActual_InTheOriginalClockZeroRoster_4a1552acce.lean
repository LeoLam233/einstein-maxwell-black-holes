import C30RSeatEndsTheSameFixedMixedCapWithItsOwnTwoNormalPowerAndFirstJetDataSuppliesOneJointFiniteReceivingAtlasForAllTheRetainedAndInstalledRadialPowerSigns
namespace EMClassification.Tod4
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open C30RSeatEnds TopologicalSpace Metric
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
theorem c30rTod6_the_measured_all_parameter_mixed_power_and_first_jet_cover_uses_exactly_the_Ernst_triple_already_returned_by_the_one_true_clock_zero_roster.{uFill}
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
 (actualEnd:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(ch:ChartedSpace Ω ↥c.val)
 (l:ℝ){Z:Type*}[TopologicalSpace Z](mark:↥c.val≃ₜZ)(D:PhysicalReferenceForOneOriginalMark R c)(κ:ℝ):
 letI:=ch
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(phase:C30RTod5ActualCommonCapAngularPhase X)(a:↥c.val→OpenPartialHomeomorph ↥c.val Ω),
 OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uFill,_} adm N Qe R c actualEnd ch l mark D κ X phase a→
 ∀(Jz:ℝ→↥c.val→M)(tr:↥c.val→ℝ×ℝ×ℝ),
 (∀s>l,∀y,(N.product (0,actualEnd.symm (s,y))).val=Jz s y)→
 (∀y,Tendsto (fun s:ℝ=>let p:=Jz s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr y)))→
 N.electric=Qe.a→N.magnetic=Qe.b→N.twist=Qe.ψ→
 ∃(η:ℝ)(G:Ω×Z→M)(A:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k),
 0<κ ∧ 0<η ∧ OriginalFiniteTrueAllTimeRindlerAtlas H G κ ∧
 (∀s>l,∀y,(N.product (0,actualEnd.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
 (∀s p,p∈truePositiveNormalSquare η→clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→
     ∀y,H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (D.P.eval s y))) ∧
 phase.action=D.P ∧ phase.ang=1 ∧ phase.drift=0 ∧ (∀y,X.Γ y=1) ∧
 (∀j,(a j).source=mark ⁻¹' (A (mark j)).near ∧ (∀y,a j y=(A (mark j)).θ (mark y)) ∧
       (∀b,(a j).symm b=mark.symm ((A (mark j)).θ.symm b))) ∧
 (∀k:Z,∀y:↥c.val,mark y∈(A k).near→let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
       X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A k).g (θ y)).bilinearComp (mfderiv PC PC θ y) (mfderiv PC PC θ y)) ∧
 letI:ChartedSpace Ω ↥c.val:=ch
 ∃hm:IsManifold PC ∞ ↥c.val,
 letI:=hm
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let C:=fun i:edgeComponents R.sectionSet=>↥i.val
 let I:=Option (edgeComponents R.sectionSet)
 let Ang:=C30RTod5SharpRimAngle C
 let B:=fun j:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A j)
 let Fp:=fun (z:ℝ×Z)=>mark (D.P.eval z.1 (mark.symm z.2))
 ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 (∀y,Tendsto (fun r:ℝ=>let m:=G ((r,r),mark y);(N.electric m,N.magnetic m,N.twist m)) (𝓝[>] 0) (𝓝 (tr y))) ∧
 ∀[fi:Fintype I],∀(atlas:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) C),
 atlas.log (some c)=actualEnd→atlas.ch (some c)=ch→
 ∀(b p:ℝ),0<b→0<p→p<1→∀Z₀:Set E,IsCompact Z₀→(∀z∈Z₀,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))→
 let a:=fun k:↥c.val=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let other:=fun k:↥c.val=>(atlas.angle (some c) k).source
 let γ:=fun (y:↥c.val)(v w:Ω)=>X.γ y v w
 let Raw:=fun (k:↥c.val)(x:Ω)(s ε:ℝ)=>actualRindlerShrunkFourTensor (B (mark k)).X Qe s ε (c30rTod5LiftArmScreen x) (actualTwoRatioRindlerShape 1 1 κ)
 let Power:=fun (k:↥c.val) (U:Set Ω) (d m:ℝ)=>OriginalUntouchedPhysicalRetainedPositivePowerAt (fun s ε x=>Raw k x s ε) U b p Z₀ d m
 let Active:=fun (k:↥c.val)(U:Set Ω)=>
   let j:Σ i:I,Ang i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=ch
   ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,_,uFill} N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) (mark k) U b p Z₀ γ
 let Jet:=fun (k:↥c.val)(U:Set Ω)=>
   let j:Σ i:I,Ang i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=ch
   ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,_,uFill} N Qe atlas.log atlas.angle j mark G κ η l D.P Fp B (tr∘mark.symm) (mark k) U Z₀ γ
 ∃room:↥c.val→Set Ω,(∀k,IsOpen (room k) ∧ a k k∈room k) ∧
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet a other room (fun k:↥c.val=>(B (mark k)).O) 1 1 κ η l
  Power (fun k U d m=>∃ha:Active k U,originalInstalledPhysicalPowerAt ha d m)
  (fun k U d M=>∃hj:Jet k U,originalInstalledPhysicalFirstJetAt hj d M):=by
 classical
 letI:=ch
 intro X phase a src Jz tr outer given qa qb qψ
 obtain ⟨η,G,A,kp,ep,finite,event,move,ap,an,dr,ga,ar,sc,hm,data⟩:=
    c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N Qe R c actualEnd ch l mark D κ X phase a src
 refine ⟨η,G,A,kp,ep,finite,event,move,ap,an,dr,ga,ar,sc,hm,?_⟩
 letI:=hm
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro C I Ang B Fp
 obtain ⟨inner,sm,fix,lim,pay⟩:=data
 have depth:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝[>] (0:ℝ)):=by
   apply tendsto_nhdsWithin_iff.mpr
   refine ⟨?_,Eventually.of_forall (fun _=>Real.exp_pos _)⟩
   apply Metric.tendsto_nhds.mpr
   intro ε he
   filter_upwards [eventually_gt_atTop (-Real.log ε)] with s hs
   rw [Real.dist_eq,sub_zero,abs_of_pos (Real.exp_pos _)]
   exact (Real.exp_lt_exp.mpr (by linarith : -s<Real.log ε)).trans_eq (Real.exp_log he)
 have uniq:tr=inner:=by
   funext y
   apply tendsto_nhds_unique (given y)
   apply ((lim y).comp depth).congr'
   filter_upwards [eventually_gt_atTop l] with s hs
   have loc:(G ((Real.exp (-s),Real.exp (-s)),mark y))=Jz s y:=(event s hs y).symm.trans (outer s hs y)
   change (N.electric (G ((Real.exp (-s),Real.exp (-s)),mark y)),N.magnetic (G ((Real.exp (-s),Real.exp (-s)),mark y)),N.twist (G ((Real.exp (-s),Real.exp (-s)),mark y)))=(Qe.a (Jz s y),Qe.b (Jz s y),Qe.ψ (Jz s y))
   rw [loc,qa,qb,qψ]
 subst inner
 exact ⟨sm,fix,lim,pay⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_measured_all_parameter_mixed_power_and_first_jet_cover_uses_exactly_the_Ernst_triple_already_returned_by_the_one_true_clock_zero_roster
