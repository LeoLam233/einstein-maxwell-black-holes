import C30RTod6EveryActualTypeOfPositiveOrdinaryCofinalGaussianPaysTheFullHeightOfItsOwnSolvedCompactSharpDeformationAcrossTheInstalledClosedShouldersAndTerminalCapFromOneFixedReferenceRim
import C30RTod6TheTwoActualMarkedMixedPositiveCapsPayTheFullHeightOfTheSameClosedParameterFillingAcrossBothPhysicalPagesItsTwoInstalledShouldersAndPureCapUsingOnlyItsRealFixedReferenceRim
import C30RSeatEndsEveryFixedGenuineEndOfTheSameOriginalMatchedClockOwnsTheSingleCapPhaseAndAngleChooserForItsFullRetainedAndInstalledPowerAndFirstJetAndPureCapTestsR4
namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6RegisteredHeightOrbitChartFX {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualFXCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualFXCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin
theorem c30rTod6_a_positive_gravity_member_of_the_original_counted_angular_roster_has_one_fixed_physical_sphere_whose_two_way_time_price_controls_the_full_all_parameter_solved_end_with_its_own_registered_cap [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)
    (original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (Walls:ActualGraphNativeLogClockCollars Q Idx)(er:∀j,(Walls.room j:Set Q)=(book.log j).source)
    (de:∀j,Walls.depth j=fun q=>(book.log j q).1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    ∀(G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ),
      (∀y,G.Γ (some i) 1 y=X.Γ y ∧ G.γ (some i) 1 y=X.γ y ∧ G.Yfield (some i) 1 y=X.Y y)→
      (∀y,Tendsto (fun s:ℝ=>let q:=j₀ s y;(Qe.a q,Qe.b q,Qe.ψ q)) atTop (𝓝 (trace (some i) y)))→
      ∀d₀>0,C30RTod6OnePositiveEndOfTheActualSharpFillingHasUniformHeightFromItsTrueReferenceRim N₀ Qe book i κ Walls d₀ (max l (book.base (some i))) G trace:=by
  classical
  let ch:=book.ch (some i)
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase physical G trace fld limit d₀ dp
  have apart:Pairwise (Disjoint on (fun j=>(book.log j).source)):=by
    intro a b ne
    change Disjoint (book.log a).source (book.log b).source
    rw [←er a,←er b]
    exact Walls.separate a b ne
  rcases physical with ordinary|bothMixed
  · obtain ⟨up,T,u,V,nm,model,tp,per,_,_,branch⟩:=ordinary
    rcases branch with ⟨bad,_⟩|⟨_,Γ,γ,pa,psign,_,zeroEq,_⟩
    · exact ((ne_of_gt kp) bad).elim
    have xY:∀y,X.Y y=orientedStationaryTime up 1 • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ):=by
      intro y
      let leg (t:ℝ)(A:StationaryFlow ↥i.val):Ω:=t • mfderiv RModel PC (fun z=>A.eval z y) 0 (1:ℝ)
      have first:X.Y y=leg phase.ang phase.action:=phase.angRead y
      exact first.trans ((congrArg (fun r:ℝ=>leg r phase.action) psign).trans (congrArg (leg (orientedStationaryTime up 1)) pa))
    exact c30rTod6_the_actual_ordinary_positive_normalized_Gaussian_cap_on_its_named_zero_section_pays_the_whole_uniform_height_barrier_of_the_same_cofinal_parameter_filling_from_one_early_reference_rim
      R₀ N₀ Qe qa qb qψ i book D up T κ tp kp u V nm model ⟨T,tp,per⟩ Walls er de apart X (congrFun Γ) γ xY l j₀ (by rw [same];exact zero)
      (fun s _ y=>zeroEq.2.2.2.2 s y) G trace fld limit d₀ dp
  · have mixed {Z:Type uM}[TopologicalSpace Z](m:↥i.val≃ₜZ)
          (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart ch l m D κ X phase (book.angle (some i))):
          C30RTod6OnePositiveEndOfTheActualSharpFillingHasUniformHeightFromItsTrueReferenceRim N₀ Qe book i κ Walls d₀ (max l (book.base (some i))) G trace:=
      c30rTod6_the_attained_and_the_partial_missing_angle_mixed_positive_cap_of_the_actual_counted_roster_have_a_real_reference_rim_whose_travel_price_controls_the_whole_deformed_sharp_graph
        R₀ adm N₀ Qe qa qb qψ i book U l late same sameCh m D κ Walls er de apart X phase h j₀ zero G trace fld limit d₀ dp
    rcases bothMixed with full|partialData
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) partialData
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_a_positive_gravity_member_of_the_original_counted_angular_roster_has_one_fixed_physical_sphere_whose_two_way_time_price_controls_the_full_all_parameter_solved_end_with_its_own_registered_cap
