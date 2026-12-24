import C30RSeatEndsOneFiniteCoverOnTheSameCompactPositiveAngularBodyGivesBothOriginalAndInstalledPowerMarginsAndTheirJointTrueJacobianWindowsR3
import C30RSeatEndsTheSameOrdinaryAndBothMixedPositivePhysicalRimsPayTheirTrueUnchangedOldPowerPricesOverOneFiniteNativeDomainCoverOfEveryDeepAngleBeforeTheCutR3
import C30RSeatEndsEitherActualMixedTravelCapKeepsBothOriginalPowerMarginsAndTheInstalledFirstJetOnItsIdenticalSignedMaterialWriterAndMeasuredAngleR3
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
set_option maxHeartbeats 0 in
theorem c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet.{uFill}
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
 (actualEnd:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(ch:ChartedSpace Ω ↥c.val)
 (l:ℝ){Z:Type*}[TopologicalSpace Z](mark:↥c.val≃ₜZ)(D:PhysicalReferenceForOneOriginalMark R c)(κ:ℝ):
 letI:=ch
 ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)(phase:C30RTod5ActualCommonCapAngularPhase X)(a:↥c.val→OpenPartialHomeomorph ↥c.val Ω),
 OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uFill,_} adm N Qe R c actualEnd ch l mark D κ X phase a→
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
 ∃tr:↥c.val→ℝ×ℝ×ℝ,ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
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
 intro X phase α src
 obtain ⟨η,G,A,kp,ep,finite,event,move,ap,an,dr,ga,ar,sc,hm,src'⟩:=src
 refine ⟨η,G,A,kp,ep,finite,event,move,ap,an,dr,ga,ar,sc,hm,?_⟩
 letI:=hm
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro C I Ang B Fp
 obtain ⟨tr,sm,inv,lim,pay⟩:=src'
 refine ⟨tr,sm,inv,lim,?_⟩
 intro fi atlas same cch b p bp pp pl Z₀ zc zw a other γ Raw Power Active Jet
 choose room opened cen paid using fun k:↥c.val=>pay (mark k)
 have live(k:↥c.val):k∈(a k).source:=by
   change k∈(Set.univ:Set ↥c.val) ∧ mark k∈((A (mark k)).θ.restr (A (mark k)).near).source
   rw [(A (mark k)).θ.restr_source' (A (mark k)).near (A (mark k)).open_near]
   exact ⟨mem_univ _,(A (mark k)).use (A (mark k)).center,(A (mark k)).center⟩
 have self(k:↥c.val):a k k∈room k:=cen k
 refine ⟨room,fun k=>⟨opened k,self k⟩,?_⟩
 refine the_same_compact_set_of_original_angles_pays_a_single_finite_system_of_real_normal_rooms_at_one_cutoff_for_both_installed_and_retained_power_graph_signs_and_the_identical_first_jet
    a live other (fun k=>(atlas.angle (some c) k).open_source) (atlas.angleCover (some c)) room opened self
    (fun k:↥c.val=>(B (mark k)).O) (fun k=>(B (mark k)).O.isOpen) (fun k=>(B (mark k)).in_chart ((B (mark k)).foot (mark k) (B (mark k)).center))
    1 1 κ η l ep kp Power (fun k U d m=>∃h:Active k U,originalInstalledPhysicalPowerAt h d m)
    (fun k K d M=>∃hj:Jet k K,originalInstalledPhysicalFirstJetAt hj d M) ?_
 intro k U uc ur
 have hA:Active k U:=(paid k U uc ur atlas k same cch b p bp pp pl Z₀ zc zw).2.1
 have hJ:Jet k U:=(paid k U uc ur atlas k same cch b p bp pp pl Z₀ zc zw).2.2
 have raw:∃d>0,∃m>0,Power k U d m:=(paid k U uc ur atlas k same cch b p bp pp pl Z₀ zc zw).1
 have pa:=hA
 have pj:=hJ
 obtain ⟨da,dap,m,mp,act⟩:=pa
 obtain ⟨dj,jp,M,Mp,jet⟩:=pj
 exact ⟨raw,⟨da,dap,m,mp,hA,act⟩,⟨dj,jp,M,Mp,hJ,jet⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet
