import C30RTod6EveryActualTypeOfPositiveOrdinaryCofinalGaussianPaysTheFullHeightOfItsOwnSolvedCompactSharpDeformationAcrossTheInstalledClosedShouldersAndTerminalCapFromOneFixedReferenceRim
import C30RTod6TheTwoActualMarkedMixedPositiveCapsPayTheFullHeightOfTheSameClosedParameterFillingAcrossBothPhysicalPagesItsTwoInstalledShouldersAndPureCapUsingOnlyItsRealFixedReferenceRim
import C30RTod6TheActualCountedPhysicalCapRosterWithPositiveGravityControlsItsEntireSolvedSharpFillingHeightFromOneFixedRimForAllParametersWithoutCaseDependentCausalOrAngularInputs
import C30RTod6TheSamePhysicalClosedAndUnchangedPositiveShouldersPayTheirWholeEndHeightFromItsTrueEvenTwoPageRimTrace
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
local instance c30rTod6RegisteredRimTraceOrbitChartFV {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualFVCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualFVCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
theorem c30rTod6_the_registered_ordinary_end_accepts_the_two_true_height_traces_on_one_rim_in_its_own_original_clock_book [Fintype Ix]
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    {F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet}(i:Ix)[CompactSpace ↥i.val]
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(D₀:PhysicalReferenceForOneOriginalMark R₀ i)
    (up:Bool)(T κ:ℝ)(tp:0<T)(kp:0<κ)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(nm:(z:ℝ×↥i.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R₀ F i up T (book.ch (some i)) D₀.P u V nm κ)
    (period:∃s>0,∀x∈i.val,F s x=x)
    (Walls:ActualGraphNativeLogClockCollars Q Idx)(er:∀j,(Walls.room j:Set Q)=(book.log j).source)
    (de:∀j,Walls.depth j=fun q=>(book.log j q).1)(sep:Pairwise (Disjoint on (fun j=>(book.log j).source))):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    let J:=fun(r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • nm w)
    let σ:=orientedStationaryTime up 1
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val),
    (∀y,X.Γ y=1)→X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V→
    (∀y,X.Y y=σ • mfderiv RModel PC (fun t=>D₀.P.eval t y) 0 (1:ℝ))→
    ∀(l:ℝ)(j₀:ℝ→↥i.val→M),
    (∀s>l,∀y,(N₀.product (0,(book.log (some i)).symm (s,y))).val=j₀ s y)→
    (∀s>l,∀y,j₀ s y=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
    ∀(G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ),
      (∀y,G.Γ (some i) 1 y=X.Γ y ∧ G.γ (some i) 1 y=X.γ y ∧ G.Yfield (some i) 1 y=X.Y y)→
      (∀y,Tendsto (fun s:ℝ=>let q:=j₀ s y;(Qe.a q,Qe.b q,Qe.ψ q)) atTop (𝓝 (trace (some i) y)))→
      ∀d₀>0,C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N₀ Qe book i κ Walls d₀ (max l (book.base (some i))) G trace:=by
  classical
  let ch:=book.ch (some i)
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  intro J σ X Γone γeq generator l j₀ zero underlying G trace fld limit d₀ dp
  let tr : ↥i.val→ℝ×ℝ×ℝ:=trace (some i)
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥i.val=>D₀.P.eval z.1 z.2):=model.2.2.2.2.2.2.2.2.1
  have event:∀s>l,∀y,(N₀.product (0,(book.log (some i)).symm (s,y))).val=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y):=fun s hs y=>(zero s hs y).trans (underlying s hs y)
  obtain ⟨B,η,ηp,smTr,keepTr,flight,perAngle⟩:=c30rTod6_the_single_material_ordinary_end_already_owns_its_unchanged_and_active_power_jets_at_every_parameter_using_the_physical_angular_trace_named_by_the_outer_book N₀ Qe qa qb qψ R₀ i up T tp D₀ ch u V nm κ kp model period j₀ l tr underlying limit
  have pay:=perAngle X γeq
  let γ:=fun (y:↥i.val)(v w:Ω)=>X.γ y v w
  let scr:=fun k:↥i.val=>c30rTod5LiteralAngularGramWrittenIn X.γ (chartAt Ω k)
  let speed:=fun (k:↥i.val)(n:Ω)=>σ • deriv (fun t:ℝ=>(chartAt Ω k) (D₀.P.eval t ((chartAt Ω k).symm n))) 0
  obtain ⟨room,_,recv⟩:=the_actual_ordinary_positive_normal_flight_and_its_fixed_Fermi_columns_already_have_a_common_finite_material_cover_from_their_local_retained_installed_and_first_jet_prices
      (Y:=Ang) N₀ Qe book.log book.angle (some i) J κ σ l η D₀.P T B γ tr scr speed 1 (1/2) kp ηp originalClosedPowerAxisWindow (book.angleCover (some i)) (by
    intro k
    obtain ⟨U,uo,uk,good⟩:=pay k
    refine ⟨U,uo,uk,?_⟩
    intro K kc kr
    exact good K kc kr book k l event 1 (1/2) (by norm_num) (by norm_num) (by norm_num) originalClosedPowerAxisWindow the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.1 (fun z hz=>(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2))
  have sign:σ^2=1:=by cases up <;>norm_num [σ,orientedStationaryTime]
  have keep:C30RTod5CapActionPreservesItsLiteralShape X D₀.P:=by
    refine ⟨fun s y=>(Γone _).trans (Γone _).symm,?_⟩
    intro s y v w;rw [γeq]
    exact the_screen_of_the_actual_normalized_ordinary_Gaussian_model_is_preserved_at_every_time_by_its_own_stationary_action_without_a_separate_angular_isometry_assumption R₀ i up T D₀ ch u V nm κ model s y v w
  have tail:∀s>max l (book.base (some i)),∀y:↥i.val,(s,y)∈(book.log (some i)).target:=by
    intro s hs y;rw [book.target];exact ⟨(le_max_right _ _).trans_lt hs,Set.mem_univ _⟩
  obtain ⟨b,early,small,rC,rim,app⟩:=c30rTod6_the_two_actual_ordinary_end_orientations_give_uniform_true_positive_height_from_only_the_two_boundary_values_of_one_fixed_rim
    (Y:=Ang) N₀ Qe book.log book.angle (some i) J κ σ l η D₀.P T B γ tr scr speed kp sign η ηp flight event room ps Walls er de sep d₀ (max l (book.base (some i))) dp tail recv
  refine ⟨b,early,small,rC,rim,?_⟩
  intro cut bcut radial φ cutRadius L A roster band Kcap W one ss hs par late deep dom rd native side tag gap src radialEq install kind clock grav scale lo hi lit
  let O:=c30rTod6TheOldAngleOfThisSamePositiveParameterFilling Kcap one
  obtain ⟨seed,changeCap,angular⟩:=c30rTod6_one_genuine_parameter_cap_read_on_its_own_unit_slice_has_all_old_normalized_rows_and_all_sharp_rank_and_power_readings_in_each_true_positive_terminal_chart book cut radial _ L A roster Kcap dom rd G trace i model.2.1 X D₀.P σ fld ps keep generator keepTr smTr Γone
      (c30rTod6_the_unit_parameter_of_the_same_sharp_screen_book_is_exactly_its_original_inner_screen book G trace i) lit one ss hs par

  exact app cut bcut radial φ cutRadius L A roster band O Kcap W ss hs par late deep dom rd native side tag gap src radialEq install kind clock grav scale lo hi (book.angleSmooth (some i)) (book.angleInvSmooth (some i)) seed changeCap angular
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_registered_ordinary_end_accepts_the_two_true_height_traces_on_one_rim_in_its_own_original_clock_book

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
local instance c30rTod6RegisteredRimTraceOrbitChartFW {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualFWCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualFWCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
theorem c30rTod6_both_registered_mixed_ends_accept_the_two_actual_height_traces_of_the_same_original_cap_clock_rim [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (i:Ix)[CompactSpace ↥i.val](book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)
    {old₀:ActualGraphNativeLogClockCollars Q Idx}
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old₀ (some i))(l:ℝ)(late:U.cut≤l)
    (same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    {Z:Type*}[TopologicalSpace Z](mark:↥i.val≃ₜZ)(D₀:PhysicalReferenceForOneOriginalMark R₀ i)(κ:ℝ)
    (Walls:ActualGraphNativeLogClockCollars Q Idx)(er:∀j,(Walls.room j:Set Q)=(book.log j).source)
    (de:∀j,Walls.depth j=fun q=>(book.log j q).1)(sep:Pairwise (Disjoint on (fun j=>(book.log j).source))):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
      OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D₀ κ X phase (book.angle (some i))→
    ∀(j₀:ℝ→↥i.val→M),(∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)→
    ∀(G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ),
      (∀y,G.Γ (some i) 1 y=X.Γ y ∧ G.γ (some i) 1 y=X.γ y ∧ G.Yfield (some i) 1 y=X.Y y)→
      (∀y,Tendsto (fun s:ℝ=>let q:=j₀ s y;(Qe.a q,Qe.b q,Qe.ψ q)) atTop (𝓝 (trace (some i) y)))→
      ∀d₀>0,C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N₀ Qe book i κ Walls d₀ (max l (book.base (some i))) G trace:=by
  classical
  let ch:=book.ch (some i)
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase full j₀ zero G trace fld limit d₀ dp
  let tr:↥i.val→ℝ×ℝ×ℝ:=trace (some i)
  obtain ⟨η,G₀,A₀,kp,ep,finite,event,move,phaseAct,phaseSign,dr,Γone,ar,sc,hm,smTr,keepTr,_,pay⟩:=
    c30rTod6_the_measured_all_parameter_mixed_power_and_first_jet_cover_uses_exactly_the_Ernst_triple_already_returned_by_the_one_true_clock_zero_roster adm N₀ Qe R₀ i U.chart ch l mark D₀ κ X phase (book.angle (some i)) full j₀ tr zero limit qa qb qψ
  letI:IsManifold PC ∞ ↥i.val:=hm
  letI:IsManifold PC ∞ (Ang (some i)):=hm
  letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
  let B:=fun k:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A₀ k)
  let Fp:=fun z:ℝ×Z=>mark (D₀.P.eval z.1 (mark.symm z.2))
  obtain ⟨room,_,recv⟩:=pay book same rfl 1 (1/2) (by norm_num) (by norm_num) (by norm_num) originalClosedPowerAxisWindow the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.1 (fun z hz=>(the_genuine_closed_power_axis_is_a_fixed_compact_window_in_the_actual_physical_four_ratio_coordinates.2.1 z hz).2)
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×↥i.val=>D₀.P.eval v.1 v.2):=by rw [←phaseAct];exact phase.smooth
  have generator:∀y,X.Y y=(1:ℝ) • mfderiv RModel PC (fun t=>D₀.P.eval t y) 0 (1:ℝ):=by
    intro y
    let leg (t:ℝ)(A:StationaryFlow ↥i.val):Ω:=t • mfderiv RModel PC (fun z=>A.eval z y) 0 (1:ℝ)
    have first:X.Y y=leg phase.ang phase.action:=phase.angRead y
    exact first.trans ((congrArg (fun r:ℝ=>leg r phase.action) phaseSign).trans (congrArg (leg 1) phaseAct))
  have invRooms(k:↥i.val):let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ;ContMDiffOn PC PC ∞ a.symm a.target:=by
    have us:=U.smooth
    rw [sameCh] at us
    have f:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N₀ U.chart U.low l (U.deep.le.trans late) U.target us mark (A₀ (mark k)) event
    exact f.2.2.1
  have keepAtOriginal:
      letI:ChartedSpace Ω ↥i.val:=U.charted
      ∀ Xb:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val,
      ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥i.val=>D₀.P.eval z.1 z.2)→
      (∀y,Xb.Γ y=1)→
      (∀k:Z,∀y:↥i.val,mark y∈(A₀ k).near→let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A₀ k).θ
        Xb.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A₀ k).g (θ y)).bilinearComp (mfderiv PC PC θ y) (mfderiv PC PC θ y))→
      C30RTod5CapActionPreservesItsLiteralShape Xb D₀.P:=by
    letI:ChartedSpace Ω ↥i.val:=U.charted
    letI:IsManifold PC ∞ ↥i.val:=U.manifold
    intro Xb PS one read
    obtain ⟨θ,reads⟩:=c30rTod5_the_one_genuine_mixed_cap_has_the_actual_limit_screen_and_uniform_positive_normalized_raw_price adm N₀ U l late mark G₀ κ kp A₀ event Xb (fun j y hy=>read (mark j) y hy)
    exact c30rTod5_the_fixed_actual_mixed_cap_has_its_original_angular_isometry_in_every_real_time_on_its_identical_angular_manifold H mark G₀ κ η ep A₀ D₀.P PS Xb θ one
      (fun j=>(reads j).2.1) (fun j=>(reads j).1) (fun j=>(reads j).2.2.1) (fun j=>(reads j).2.2.2.1)
      (fun j=>(reads j).2.2.2.2.1) (fun j=>(reads j).2.2.2.2.2.1) (fun j=>(reads j).2.2.2.2.2.2.1) move
  rw [sameCh] at keepAtOriginal
  have keep:C30RTod5CapActionPreservesItsLiteralShape X D₀.P:=keepAtOriginal X ps Γone sc
  have flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G₀ ((r,r),mark y))=G₀ ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (D₀.P.eval t y)):=by
    intro r hr t y inside
    have rr:((r,r):Ω)∈truePositiveNormalSquare η:=by simp [truePositiveNormalSquare,hr.1,hr.2]
    have mv:clockedOriginalNormalMove κ t (r,r)∈truePositiveNormalSquare η:=by simpa only [clockedOriginalNormalMove,mul_comm r,neg_mul] using inside
    simpa only [clockedOriginalNormalMove,mul_comm r,neg_mul] using move t (r,r) rr mv y
  have event':∀s>l,∀y,(N₀.product (0,(book.log (some i)).symm (s,y))).val=G₀ ((Real.exp (-s),Real.exp (-s)),mark y):=by rw [same];exact event
  have tail:∀s>max l (book.base (some i)),∀y:↥i.val,(s,y)∈(book.log (some i)).target:=by
    intro s hs y;rw [book.target];exact ⟨(le_max_right _ _).trans_lt hs,Set.mem_univ _⟩
  let γ:=fun (y:↥i.val)(v w:Ω)=>X.γ y v w
  obtain ⟨b,early,small,rC,rim,app⟩:=c30rTod6_both_real_mixed_positive_ends_give_uniform_true_height_from_only_the_same_two_signed_boundary_values_at_one_fixed_rim
      (Y:=Ang) N₀ Qe book.log book.angle (some i) mark G₀ κ η l D₀.P Fp B (tr∘mark.symm) γ flight event' room ps kp invRooms (book.angleSmooth (some i)) Walls er de sep d₀ (max l (book.base (some i))) dp tail recv
  refine ⟨b,early,small,rC,rim,?_⟩
  intro cut bcut radial φ cutRadius L A roster band Kcap W one ss hs par late deep dom rd native side tag gap src radialEq install kind clock grav scale lo hi lit
  let O:=c30rTod6TheOldAngleOfThisSamePositiveParameterFilling Kcap one
  obtain ⟨seed,changeCap,angular⟩:=c30rTod6_one_genuine_parameter_cap_read_on_its_own_unit_slice_has_all_old_normalized_rows_and_all_sharp_rank_and_power_readings_in_each_true_positive_terminal_chart book cut radial _ L A roster Kcap dom rd G trace i hm X D₀.P 1 fld ps keep generator keepTr smTr Γone
      (c30rTod6_the_unit_parameter_of_the_same_sharp_screen_book_is_exactly_its_original_inner_screen book G trace i) lit one ss hs par

  apply app cut bcut radial φ cutRadius L A roster band O Kcap W ss hs par late deep dom rd native side tag gap src radialEq install kind clock grav scale lo hi
  · intro x
    dsimp only
    intro y hy
    have hit:=seed x y hy
    refine ⟨hit.1,hit.2.1,?_⟩
    simpa only [one_smul] using hit.2.2
  · intro x
    dsimp only
    intro v hv
    let j:Σ k:Idx,Ang k:=⟨some i,x⟩
    let g:=O.γ j (1,v)
    let Yv:=O.Y j (1,v)
    let law:ℝ×ℝ×ℝ→Prop:=fun t=>
      let p:=actualAngularCapCanonicalFactor ss (g Yv Yv) t.1 t.2.1 t.2.2
      Kcap.Γ j (ss,v)=p*O.Γ j (1,v) ∧ Kcap.γ j (ss,v)=p • c30rTod5NativeSharpEndScreen g Yv (actualAngularCapJitter ss) ∧ Kcap.Y j (ss,v)=Yv
    let y:↥i.val:=(book.angle (some i) x).symm v
    have got:law (tr y):=changeCap x v hv
    have ht:(tr∘mark.symm) (mark y)=tr y:=congrArg tr (mark.symm_apply_apply y)
    exact (congrArg law ht).mpr got
  · exact angular
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_both_registered_mixed_ends_accept_the_two_actual_height_traces_of_the_same_original_cap_clock_rim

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
local instance c30rTod6RegisteredRimTraceOrbitChartFX {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualFXCountedAngleCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualFXCountedAngleCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin
theorem c30rTod6_every_actual_positive_gravity_cap_in_the_original_counted_roster_has_its_own_closed_parameter_height_bound_from_only_the_true_two_page_rim_trace [Fintype Ix]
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
      ∀d₀>0,C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N₀ Qe book i κ Walls d₀ (max l (book.base (some i))) G trace:=by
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
    exact c30rTod6_the_registered_ordinary_end_accepts_the_two_true_height_traces_on_one_rim_in_its_own_original_clock_book
      R₀ N₀ Qe qa qb qψ i book D up T κ tp kp u V nm model ⟨T,tp,per⟩ Walls er de apart X (congrFun Γ) γ xY l j₀ (by rw [same];exact zero)
      (fun s _ y=>zeroEq.2.2.2.2 s y) G trace fld limit d₀ dp
  · have mixed {Z:Type uM}[TopologicalSpace Z](m:↥i.val≃ₜZ)
          (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart ch l m D κ X phase (book.angle (some i))):
          C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace N₀ Qe book i κ Walls d₀ (max l (book.base (some i))) G trace:=
      c30rTod6_both_registered_mixed_ends_accept_the_two_actual_height_traces_of_the_same_original_cap_clock_rim
        R₀ adm N₀ Qe qa qb qψ i book U l late same sameCh m D κ Walls er de apart X phase h j₀ zero G trace fld limit d₀ dp
    rcases bothMixed with full|partialData
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) partialData
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_every_actual_positive_gravity_cap_in_the_original_counted_roster_has_its_own_closed_parameter_height_bound_from_only_the_true_two_page_rim_trace
