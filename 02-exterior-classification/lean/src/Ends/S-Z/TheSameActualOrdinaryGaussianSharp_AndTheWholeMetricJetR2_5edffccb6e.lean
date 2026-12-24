import C30RSeatEndsTheSameActualNormalizedOrdinaryHorizonAndItsCountedClockPayBothPhysicalPowerBarriersAndAllFirstDerivativesOfTheirOwnInstalledSharpSwitchWithoutAnyPrescribedAxisDataR2
import C30RSeatEndsOneFiniteFamilyOfActualCompactAngularReceiversCarriesACommonPositivePressureMarginAndUniformFullFirstJetConstantForBothSidesOfTheSamePhysicalSwitch
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
/-- Expose the actual pointwise inequality inside the already certified estimate without
choosing another metric, chart, or graph; the two signs and the complete jet are untouched. -/
abbrev originalInstalledPhysicalPowerAt {P:ℝ→ℝ→Prop} (_proof:∃δ>0,∃m>0,P δ m) (δ m:ℝ):Prop:=P δ m
abbrev originalInstalledPhysicalFirstJetAt {P:ℝ→ℝ→Prop} (_proof:∃δ>0,∃B≥0,P δ B) (δ B:ℝ):Prop:=P δ B

/-- A single physical angular cover, whose compact images lie in the producer's actual
receiving rooms and whose labels also belong to the actual installed terminal chart. -/
def ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle {C:Type*}[TopologicalSpace C]
    (a:C→OpenPartialHomeomorph C Ω)(other:C→Set C)(room:C→Set Ω)
    (P J:C→Set Ω→ℝ→ℝ→Prop):Prop:=
 ∃(F:Finset C)(K:C→Set C)(δ μ B:ℝ),0<δ ∧ 0<μ ∧ 0≤B ∧
 (∀y,∃i∈F,y∈K i) ∧ ∀i∈F,IsCompact (K i) ∧ K i⊆(a i).source ∩ other i ∧
 IsCompact ((a i) '' K i) ∧ (a i) '' K i⊆room i ∧
 ∃ rp m rj M:ℝ,δ≤rp ∧ μ≤m ∧ δ≤rj ∧ M≤B ∧ P i ((a i) '' K i) rp m ∧ J i ((a i) '' K i) rj M

theorem the_actual_positive_ordinary_Gaussian_end_has_one_finite_cover_inside_both_real_angular_books_one_late_width_and_uniform_pressure_curvature_and_first_jet_prices_on_its_same_installed_switch
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)(period:∃s>0,∀x∈c.val,F s x=x):
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 let Q:=if up then H else H.horizonTimeReverse
 let J₀:=fun(r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 let σ:=orientedStationaryTime up 1
 let C:=fun i:edgeComponents R.sectionSet=>↥i.val
 let I:=Option (edgeComponents R.sectionSet)
 let Angle:=C30RTod5SharpRimAngle C
 ∃tr:↥c.val→ℝ×ℝ×ℝ,∃B:∀y:↥c.val,ActualNativeGaussianFermiWriter H J₀ κ T y,∃η>0,
 ContMDiff PC 𝓘(ℝ,ℝ×ℝ×ℝ) ∞ tr ∧ (∀s y,tr (D.P.eval s y)=tr y) ∧
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val,X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V →
 ∀[fi:Fintype I],∀(book:C30RTod5ActualSharpFillingRimAtlas («Q»:=C30RBase H) C)(l:ℝ),
 (∀s>l,∀y,(adm.product (0,(book.log (some c)).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
 ∀(b p:ℝ),0<b→0<p→p<1→∀Z:Set E,IsCompact Z→(∀z∈Z,z 1∈Icc (1/2:ℝ) 1 ∧ (z 2,z 3)=(0:Ω))→
 let a:=fun k:↥c.val=>chartAt Ω k
 let other:=fun k:↥c.val=>(book.angle (some c) k).source
 let γ:=fun (y:↥c.val)(v w:Ω)=>X.γ y v w
 let Power:=fun (k:↥c.val)(K:Set Ω)=>
   let j:Σ i:I,Angle i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=ch
   let scr:=c30rTod5LiteralAngularGramWrittenIn X.γ (a k)
   let V₀:=fun n:Ω=>σ • deriv (fun t:ℝ=>a k (D.P.eval t ((a k).symm n))) 0
   ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches adm Qe book.log book.angle j k J₀ κ σ l η D.P T B γ tr scr V₀ K b p Z
 let Jet:=fun (k:↥c.val)(K:Set Ω)=>
   let j:Σ i:I,Angle i:=⟨some c,k⟩
   letI:ChartedSpace Ω (C30RTod5SharpRimAngle C j.1):=ch
   let scr:=c30rTod5LiteralAngularGramWrittenIn X.γ (a k)
   let V₀:=fun n:Ω=>σ • deriv (fun t:ℝ=>a k (D.P.eval t ((a k).symm n))) 0
   ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches adm Qe book.log book.angle j k J₀ κ σ l η D.P T B γ tr scr V₀ K Z
 ∃room:↥c.val→Set Ω,(∀k,IsOpen (room k) ∧ a k k∈room k) ∧
 ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle a other room
  (fun k K d m=>∃hp:Power k K,originalInstalledPhysicalPowerAt hp d m)
  (fun k K d M=>∃hj:Jet k K,originalInstalledPhysicalFirstJetAt hj d M):=by
 classical
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 intro Q J₀ σ C I Angle
 obtain ⟨tr,B,η,ηp,sm,inv,contract⟩:=each_actual_normalized_positive_ordinary_member_of_the_original_counted_R20_has_the_complete_endogenous_power_and_first_jet_prices_on_every_late_real_installed_double_switch adm Qe qa qb qψ R c up T tp D ch u V N κ kp model period
 refine ⟨tr,B,η,ηp,sm,inv,?_⟩
 intro X cap fi book l event b p bp pp pl Z zc zw a other γ Power Jet
 choose room opened self paid using fun k:↥c.val=>contract X cap k
 refine ⟨room,fun k=>⟨opened k,self k⟩,?_⟩
 unfold ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle
 refine the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
    a (fun k=>mem_chart_source Ω k) other (fun k=>(book.angle (some c) k).open_source) (book.angleCover (some c)) room opened self
    (fun k K d m=>∃hp:Power k K,originalInstalledPhysicalPowerAt hp d m)
    (fun k K d M=>∃hj:Jet k K,originalInstalledPhysicalFirstJetAt hj d M) ?_
 intro k K kc kr
 have h:=paid k K kc kr book k l event b p bp pp pl Z zc zw
 have hP:Power k K:=h.1
 have hJ:Jet k K:=h.2
 have pos:=hP; have jet:=hJ
 obtain ⟨dp,hp,m,hm,can⟩:=pos
 obtain ⟨dj,hj,M,Mp,first⟩:=jet
 exact ⟨⟨dp,hp,m,hm,hP,can⟩,⟨dj,hj,M,Mp,hJ,first⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_ordinary_Gaussian_end_has_one_finite_cover_inside_both_real_angular_books_one_late_width_and_uniform_pressure_curvature_and_first_jet_prices_on_its_same_installed_switch
