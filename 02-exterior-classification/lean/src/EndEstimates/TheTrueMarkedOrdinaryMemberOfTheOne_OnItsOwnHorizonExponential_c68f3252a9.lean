import C30RTod6AllThreeGenuinePhysicalPositiveGravityEndTypesRegisterEveryMovingAngularPointOfTheirActualLateMaximalDeformationsWithOneBoundAndOneCommonCutoff
import C30RTod6EveryActualTypeOfPositiveOrdinaryCofinalGaussianPaysTheFullHeightOfItsOwnSolvedCompactSharpDeformationAcrossTheInstalledClosedShouldersAndTerminalCapFromOneFixedReferenceRim
import C30RSeatEndsEachGenuineNormalizedOrdinaryPositiveGravityEndItselfBuildsTheReflectionOfAllItsOriginalCanonicalMetricsOnOneSignedRoomOfItsOwnGaussianWriter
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
local instance c30rTod6RegisteredHeightOrbitChartGP {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualGPCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualGPCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)

/-- Within the original heterogeneous end roster, the ordinary branch produces the receiving atlas and physical reflection rooms from the same actual horizon exponential, before choosing any height/scale, angular centre, cut sequence or compact maximal solution. -/
theorem c30rTod6_the_actual_normalized_ordinary_member_of_the_true_terminal_cap_roster_produces_its_own_entire_physical_moving_observer_bound_from_the_same_zero_clock_no_auxiliary_signed_receivers_required [Fintype Ix] (Cidx:Type*)
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    {F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet}(i:Ix)[CompactSpace ↥i.val]
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(D₀:PhysicalReferenceForOneOriginalMark R₀ i)
    (up:Bool)(T κ:ℝ)(tp:0<T)(kp:0<κ)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(nm:(z:ℝ×↥i.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R₀ F i up T (book.ch (some i)) D₀.P u V nm κ)
    (sep:Pairwise (Disjoint on (fun j=>(book.log j).source)))
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    let J₀:=fun(r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • nm w)
    let σ:=orientedStationaryTime up 1
    let μ:=Real.sqrt (κ/2)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X)(l:ℝ),
     C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=EndY) N₀ Qe i (book.log (some i)) l κ X phase (book.angle (some i))→
     phase.action=D₀.P→phase.ang=σ→
     (∀r>l,∀y,(N₀.product (0,(book.log (some i)).symm (r,y))).val=J₀ ((κ/2)*Real.exp (-r)^2) (-((2*r-Real.log (κ/2))/(2*κ)),y))→
     ∃A:∀k:↥i.val,ActualNativeGaussianFermiWriter H J₀ κ T k,∃W:∀k:↥i.val,OriginalCountedSignedSharpOrdinaryRoom Qe N₀ (A k),
       ∀(B b₀:ℝ),0≤B→∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→
       C30RTod6OneWholePhysicalPositiveAngularBodyPaysTheActualSolvedCutObserver Cidx N₀ Qe book.log (some i) (Homeomorph.refl ↥i.val) (chartAt Ω) (actualArmSpacetimeRead J₀ κ) (fun k=>(W k).near) (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ) κ μ μ⁻¹ B b₀ σ cuts:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  intro J₀ σ μ X phase l cap pa ps event
  have full:=a_genuinely_normalized_ordinary_positive_gravity_end_supplies_a_single_signed_reflection_room_of_its_true_maximal_graph_ambient_Ernst_family_in_each_of_its_original_angular_coordinates N₀ Qe qa qb qψ R₀ i up T tp D₀ (book.ch (some i)) u V nm κ kp model
  choose A W hW using full
  have m:=model
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ep,move⟩:=m
  have sign:σ^2=1:=by cases up <;>norm_num [σ,orientedStationaryTime]
  have flight(r:ℝ)(hr:r∈Ioo (0:ℝ) η)(v:ℝ×↥i.val)(t:ℝ):
    H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,D₀.P.eval (σ*t) v.2):=by
    have atR:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩
    have id:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
    exact (congrArg (fun t₁=>H.flow.eval t₁ (J₀ r v)) id.symm).trans (((move r atR v).2.1 (σ*t)).symm)
  refine ⟨A,W,?_⟩
  intro B b₀ bp cuts grows
  exact c30rTod6_each_true_ordinary_positive_gaussian_end_pays_the_whole_angular_moving_normal_tilt_of_the_genuine_cofinal_deformation_from_its_actual_physical_roofs
    (Y:=Ang) (J:=Cidx) N₀ Qe book.log book.base book.target sep (some i) l κ kp X phase cap.1 gap (book.invSmooth (some i))
    J₀ T η σ D₀.P ep sign pa ps flight event A W B b₀ bp cuts grows
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_normalized_ordinary_member_of_the_true_terminal_cap_roster_produces_its_own_entire_physical_moving_observer_bound_from_the_same_zero_clock_no_auxiliary_signed_receivers_required
