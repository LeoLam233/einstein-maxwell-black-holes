import C30RTod6TheActualClosedAndRetainedPartsOfEachPositiveEndAndItsTruePureCapTogetherGiveTheWholeFixedRimHeightBoundInTheOriginalParameterizedSharpSolve
import C30RTod6OneTrueOriginalRimOfEachOrdinaryOrMixedPositiveEndControlsTheWholeActualSharpSolutionOnEveryLaterPhysicalDoubleUniformlyOverTheTraversalParameter
import C30RTod6TheMeasuredCanonicalParameterRimControlsItsActualCompactDeformationProblemInTheOnePhysicalTerminalAngularBookWithoutASecondSingletonOrAFictitiousExteriorAngle
import C30RTod6OneOriginalFixedPositiveRimControlsTheEntireTrueJoinedSolvedEndFromTheActualTwoPageHeightWithoutCrossSheetTimelikeTravel
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci
open C30RSeatEnds
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ} [Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)] {T:Type*}
local notation "Q" => C30RBase H
set_option backward.isDefEq.respectTransparency false

/-- Use the measurements of the installed closed switch at both interfaces and
of the genuinely unmodified end on its strictly exterior side. The three regions
cover the entire joined end. Only the true timelike travel to the fixed section
enters the bound; no native curvature at the compact solver's arbitrary chart
is requested. -/
theorem c30rTod6_the_installed_positive_cap_and_its_true_closed_and_retained_parts_consume_only_the_actual_two_page_fixed_rim_trace
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:ActualGraphNativeLogClockCollars Q I)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (er:∀i,(B.room i:Set Q)=(e i).source)(de:∀i,B.depth i=fun q=>(e i q).1)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))(i:I)[CompactSpace (Y i)]
    (κ d₀ start:ℝ)(kp:0<κ)(dp:0<d₀)
    (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
    ∃ b:ℝ, max start (B.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (θ:∀k,Y k→OpenPartialHomeomorph (Y k) Ω)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Y k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=P.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→P.kind i=.nondegenerate→
    P.timeUnits i=1→P.κ i=κ→P.scale i=4*Real.exp (-c i)→R.lo i=P.gapUnits i*(4*Real.exp (-c i))/4→
    (∀(a:Y i),let j:Σk,Y k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>P.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>P.γ j (ss,θ))
      let Y':=fun θ:Ω=>P.Y j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,Y k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    (∀x∈interior D₀,∀(k:Y i)(a:Bool×Q),x∈R.physicalRoom (.switch ⟨i,k⟩ a)→
      R.lo i≤d x.val.2→d x.val.2≤R.hi i→∃m>0,∃(C₀:ℝ)(lim:Y i→Ω→Cov2),
      C30RTod6OneTruePositiveClosedSwitchWithItsOriginalMovingLimit W old terminal (e i) x ss (4*Real.exp (-c i)) 1 (1/2) m C₀ lim)→
    (∀x∈interior D₀,R.hi i<d x.val.2→C30RTod6OnePhysicalUncutPositivePowerFrameOnTheTrueInstalledParameterBand W old terminal (e i) x 1 (1/2))→
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,Y k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+5*r₀^(1/2:ℝ):=by
  classical
  obtain ⟨b,early,small,rimC,rimRead,pay⟩:=
    c30rTod6_the_entire_genuine_positive_end_accepts_its_actual_two_rim_height_for_the_same_solved_graph_at_each_native_parameter
      (J:=Y) N Qe B e er de sep i κ d₀ start kp dp tail
  refine ⟨b,early,small,?_⟩
  intro r₀ rim
  refine ⟨rimC,rimRead,?_⟩
  intro c bcut p θ φ X L A R band P W ss hs par late deep dom rd side tag gap ps prad install kind clock gravity scale low angular
    old terminal K d D C Z D₀ tst pre closed uncut
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  apply pay c bcut p θ φ X L A R band P W ss hs late deep dom rd side tag gap ps prad install kind clock gravity scale angular old terminal
  intro x interior inside
  have xD:x∈D₀:=interior_subset interior
  have isCut:(e i x.val.2.val).1≤c i:=by
    apply le_of_not_gt
    intro beyond
    exact x.val.2.property (Set.mem_iUnion.mpr ⟨i,xD.1,beyond⟩)
  let ε:=4*Real.exp (-c i)
  have ep:0<ε:=mul_pos (by norm_num) (Real.exp_pos _)
  have clipped:X.radius x.val.2.val=min 1 (max 0 (P.gapUnits i*(Real.exp (-((e i) x.val.2.val).1)-Real.exp (-c i)))):=by
    rw [X.exactClippedRadius i _ xD.1,gap]
  have isRange:Real.exp (-((e i) x.val.2.val).1)∈Icc (ε/2) r₀:=by
    have lo:P.gapUnits i*ε/4≤X.radius x.val.2.val:=low ▸ inside
    have lower:=c30rTod5_the_actual_plain_positive_radius_is_in_the_unrounded_height_germ_at_the_entire_genuine_transition_and_retained_side
      (e i) (c i) (P.gapUnits i) ε (P.gapUnitsPos i) ep rfl x.val.2.val xD.1 isCut X.radius clipped lo
    exact ⟨lower.1,Real.exp_le_exp.mpr (neg_le_neg xD.2)⟩
  by_cases shoulder:d x.val.2≤R.hi i
  · have xi:x.val.2∈R.side i:=by rw [side];exact xD.1
    obtain ⟨⟨k,a⟩,key,anchor,insideRoom⟩:=(c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster R i x xi).2.1 inside shoulder
    have ki:k=i:=by rw [tag] at anchor;exact anchor
    subst k
    obtain ⟨m,mp,C₀,lim,chart⟩:=closed x interior a key insideRoom inside shoulder
    obtain ⟨k,center,f,z,σ,G,eps,zp,sign,atR,chartMem,atX,det,op,same,actual,_,prices⟩:=chart
    have hereR:ε*z 1=Real.exp (-((e i) x.val.2.val).1):=atR
    have isActual:ε*z 1∈Icc (ε/2) r₀:=by rw [hereR];exact isRange
    refine ⟨.inr ⟨i,k⟩,G,f,z,ε,σ,0,m,eps,mp,zp,sign,chartMem,atX,det,op,isActual,actual,?_,prices⟩
    simpa only [add_zero] using same
  · obtain ⟨k,f,z,δ,σ,m,written,δp,mp,zp,sign,atR,chartMem,atX,det,op,same,read⟩:=uncut x interior (lt_of_not_ge shoulder)
    obtain ⟨actual,prices⟩:=read ss hs par
    refine ⟨k,written ss,f,z,δ,σ,0,m,δp,mp,zp,sign,chartMem,atX,det,op,by simpa only [atR] using isRange,actual,?_,prices⟩
    simpa only [add_zero] using same
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_installed_positive_cap_and_its_true_closed_and_retained_parts_consume_only_the_actual_two_page_fixed_rim_trace

open Set Function Filter Topology
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe uI
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}{I:Type uI}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
open Tod3.StationaryTransform Tod3.SpinClifford Tod3.SpinWeak
open scoped BoundedContinuousFunction
theorem c30rTod6_the_two_actual_ordinary_end_orientations_give_uniform_true_positive_height_from_only_the_two_boundary_values_of_one_fixed_rim (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 [ChartedSpace Ω (Y i)] (J₀:ℝ→ℝ×Y i→M)(κ σ l η:ℝ)(P:StationaryFlow (Y i))
 (T₀:ℝ)(B:∀m:Y i,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y i→ℝ×ℝ×ℝ)
 (sc:Y i→Ω→Bil)(velocity:Y i→Ω→Ω) 

 (kp:0<κ)(σg:σ^2=1)(ηflight:ℝ)(ep:0<ηflight)
 (flight:∀r∈Ioo (0:ℝ) ηflight,∀v:ℝ×(Y i),∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,(e i).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (room:Y i→Set Ω)
 [CompactSpace (Y i)][IsManifold PC ∞ (Y i)]
 (Ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×(Y i)=>P.eval z.1 z.2))
 (Walls:ActualGraphNativeLogClockCollars Q I)
 (er:∀k,(Walls.room k:Set Q)=(e k).source)(de:∀k,Walls.depth k=fun q=>(e k q).1)
 (sep:Pairwise (Disjoint on (fun k=>(e k).source)))(d₀ start:ℝ)(dp:0<d₀)
 (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
 let angles:=fun k:Y i=>chartAt Ω k
 let domains:Y i→Set E:=fun k:Y i=>(B k).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U 1 (1/2) originalClosedPowerAxisWindow
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U originalClosedPowerAxisWindow
 let raw:=fun (k:Y i)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ)
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet angles (fun k=>(θ i k).source) room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) U 1 (1/2) originalClosedPowerAxisWindow) (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→

    ∃ b:ℝ, max start (Walls.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Y k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(Pcap:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    (letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=Pcap.producesIntrinsicCaps.writtenModel j)→Pcap.kind i=.nondegenerate→
    Pcap.timeUnits i=1→Pcap.κ i=κ→Pcap.scale i=4*Real.exp (-c i)→R.lo i=Pcap.gapUnits i*(4*Real.exp (-c i))/4→R.hi i=3*Pcap.gapUnits i*(4*Real.exp (-c i))/4→
    ∀(θf:∀t:Y i,ContMDiffOn PC PC ∞ (θ i t) (θ i t).source)(θb:∀t:Y i,ContMDiffOn PC PC ∞ (θ i t).symm (θ i t).target)
 (seed:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀y∈z₀.source,O.Γ j (1,z₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,z₀ y) v w=γ y (mfderiv PC PC z₀.symm (z₀ y) v) (mfderiv PC PC z₀.symm (z₀ y) w)) ∧ O.Y j (1,z₀ y)=σ • deriv (fun t:ℝ=>z₀ (P.eval t y)) 0)
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=tr (z₀.symm q)
   let l:=actualAngularCapCanonicalFactor ss (m v v) t.1 t.2.1 t.2.2
   Pcap.Γ j (ss,q)=l*O.Γ j (1,q) ∧ Pcap.γ j (ss,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter ss) ∧ Pcap.Y j (ss,q)=v),
    (∀(a:Y i),let j:Σk,Y k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>Pcap.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>Pcap.γ j (ss,θ))
      let Y':=fun θ:Ω=>Pcap.Y j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,Y k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,Y k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+5*r₀^(1/2:ℝ):=by
  classical
  intro angles domains P₀ J₁ raw cover
  have pc:Continuous (fun u:ℝ×(Y i)=>P.eval u.1 u.2):=Ps.continuous
  have σsigned:σ=1∨σ= -1:=by
    have v:(σ-1)*(σ+1)=0:=by nlinarith only [σg]
    rcases mul_eq_zero.mp v with a|a
    · left;linarith
    · right;linarith
  obtain ⟨δu,dpU,ret⟩:=c30rTod6_each_actual_strictly_retained_ordinary_Gaussian_point_has_its_own_genuine_signed_source_for_both_power_inequalities_uniformly_for_the_entire_parameter_band N Qe e θ i J₀ κ σ l η P T₀ B γ tr sc velocity 1 (1/2) kp σg ηflight ep pc flight event room cover
  have coverSwitch:=(both_actual_power_readers_and_their_same_opening_and_first_jet_can_be_consumed_directly_by_the_unmodified_and_closed_switch_point_theorems cover).2
  obtain ⟨δc,dpC,m,mp,V,Vp,cap⟩:=c30rTod6_the_ordinary_genuine_positive_closed_shoulders_need_only_the_canonical_cap_rows_on_the_true_angular_chart_and_keep_the_same_installed_spacetime_and_power_frames N Qe e θ i J₀ κ σ l η P T₀ B γ tr sc velocity 1 (1/2) Ps σsigned room coverSwitch
  obtain ⟨b,early,small,rimC,rimR,pay⟩:=c30rTod6_the_installed_positive_cap_and_its_true_closed_and_retained_parts_consume_only_the_actual_two_page_fixed_rim_trace
    N Qe Walls e er de sep i κ (min d₀ (min δu δc)) start kp (lt_min dp (lt_min dpU dpC)) tail
  have rb:Real.exp (-b)<d₀:=small.trans_le (min_le_left _ _)
  have both:Real.exp (-b)<min δu δc:=small.trans_le (min_le_right _ _)
  refine ⟨b,early,rb,?_⟩
  intro r₀ rim
  refine ⟨rimC,rimR,?_⟩
  intro c bcut p φ X L A R band O Pcap W ss hs par late deep dom rd native side tag gap ps prad install kind clock gravity scale low hi θf θb seed changeCap angular old terminal K d D C Z₀ D₀ tst pre
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  have εlate:c30rTod5OriginalRatioScale false (c i)<δc:=by
    change 4*Real.exp (-c i)<δc
    rw [show (4:ℝ)*Real.exp (-c i)=Real.exp (Real.log 4-c i) by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]]
    exact (Real.exp_lt_exp.mpr (show Real.log 4-c i< -b by linarith only [late])).trans (both.trans_le (min_le_right _ _))
  apply pay c bcut p θ φ X L A R band Pcap W ss hs par late deep dom rd side tag gap ps prad install kind clock gravity scale low angular old terminal
  · intro x _ k a sw off back
    have data:=cap c p X L A dom rd native a.2 a.1 (Pcap.gapUnits i) (Pcap.gapUnitsPos i) prad 0 ss R tag O Pcap hs W
      (fun j y=>congrFun (congrFun (install j) ss) y) kind rfl clock gravity scale low hi θf θb seed changeCap par k x sw off back εlate rfl old terminal
    exact ⟨m,mp,V,_,data⟩
  · intro x inside above
    have xD:x∈D₀:=interior_subset inside
    obtain ⟨⟨page,q⟩,eq⟩:=x.property
    have literal:actualFillingDoubleIncl d page q=x:=Subtype.ext eq
    have loc:q.val∈(e i).source ∧ b≤(e i q.val).1:=by
      have hq: q=x.val.2:=congrArg Prod.snd eq
      rw [hq];exact xD
    have qeq:q=x.val.2:=congrArg Prod.snd eq
    have retained:R.hi i<X.radius q.val:=by rw [qeq];exact above
    have withinSide:q∈R.side i:=by rw [side];exact loc.1
    have smallQ:Real.exp (-((e i) q.val).1)<δu:=(Real.exp_le_exp.mpr (neg_le_neg loc.2)).trans_lt (both.trans_le (min_le_left _ _))
    rw [←literal]
    exact ret K X.radius L A R W old terminal q page loc.1 withinSide retained smallQ

theorem c30rTod6_both_real_mixed_positive_ends_give_uniform_true_height_from_only_the_same_two_signed_boundary_values_at_one_fixed_rim (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 {Z:Type*}[TopologicalSpace Z](mark:Y i≃ₜ Z)[ChartedSpace Ω (Y i)]
 (G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y i))(Fp:ℝ×Z→Z)
 (B:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(trace:Z→ℝ×ℝ×ℝ) 
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)

 (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
 (event:∀s>l,∀y,(N.product (0,(e i).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (room:Y i→Set Ω)
 [CompactSpace (Y i)][IsManifold PC ∞ (Y i)]
 (Ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×(Y i)=>P.eval z.1 z.2))
 (kp:0<κ)(angleInv:∀k:Y i,let a:=mark.toOpenPartialHomeomorph.trans (B (mark k)).θ;ContMDiffOn PC PC ∞ a.symm a.target)
 (θsmooth:∀y:Y i,ContMDiffOn PC PC ∞ (θ i y) (θ i y).source)
 (Walls:ActualGraphNativeLogClockCollars Q I)
 (er:∀k,(Walls.room k:Set Q)=(e k).source)(de:∀k,Walls.depth k=fun q=>(e k q).1)
 (sep:Pairwise (Disjoint on (fun k=>(e k).source)))(d₀ start:ℝ)(dp:0<d₀)
 (tail:∀s>start,∀y:Y i,(s,y)∈(e i).target):
 let angles:=fun k:Y i=>mark.toOpenPartialHomeomorph.trans (B (mark k)).θ
 let domains:Y i→Set E:=fun k:Y i=>(B (mark k)).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U 1 (1/2) originalClosedPowerAxisWindow γ
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledMixedPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ mark G κ η l P Fp B trace (mark k) U originalClosedPowerAxisWindow γ
 let raw:=fun (k:Y i)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (B (mark k)).X Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape 1 1 κ)
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet angles (fun k=>(θ i k).source) room domains 1 1 κ η l (fun k U=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) U 1 (1/2) originalClosedPowerAxisWindow) (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M)→

    ∃ b:ℝ, max start (Walls.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Y i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
      (φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Y k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
      (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(Pcap:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    (letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=Pcap.producesIntrinsicCaps.writtenModel j)→Pcap.kind i=.nondegenerate→
    Pcap.timeUnits i=1→Pcap.κ i=κ→Pcap.scale i=4*Real.exp (-c i)→R.lo i=Pcap.gapUnits i*(4*Real.exp (-c i))/4→R.hi i=3*Pcap.gapUnits i*(4*Real.exp (-c i))/4→
    ∀(seed:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀y∈z₀.source,O.Γ j (1,z₀ y)=1 ∧ (∀v w:Ω,O.γ j (1,z₀ y) v w=γ y (mfderiv PC PC z₀.symm (z₀ y) v) (mfderiv PC PC z₀.symm (z₀ y) w)) ∧ O.Y j (1,z₀ y)=deriv (fun t:ℝ=>z₀ (P.eval t y)) 0)
 (changeCap:∀(t:Y i),let j:Σ i,Y i:=⟨i,t⟩;let z₀:=θ i t;∀q∈z₀.target,let m:=O.γ j (1,q);let v:=O.Y j (1,q);let t:=trace (mark (z₀.symm q))
   let l:=actualAngularCapCanonicalFactor ss (m v v) t.1 t.2.1 t.2.2
   Pcap.Γ j (ss,q)=l*O.Γ j (1,q) ∧ Pcap.γ j (ss,q)=l • c30rTod5NativeSharpEndScreen m v (actualAngularCapJitter ss) ∧ Pcap.Y j (ss,q)=v),
    (∀(a:Y i),let j:Σk,Y k:=⟨i,a⟩
      let Γ:=fun θ:Ω=>Pcap.Γ j (ss,θ)
      let γ:=c30rTod5WrittenSymmetricPlaneGram (fun θ:Ω=>Pcap.γ j (ss,θ))
      let Y':=fun θ:Ω=>Pcap.Y j (ss,θ)
      ∀z∈Prod.snd '' (A.terminal j).target,
       0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
       DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ Y' z ∧
       fderiv ℝ Γ z (Y' z)=0 ∧
       c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0)→
    ∀(old:Bool×Q)(terminal:Σk,Y k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,Y k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+5*r₀^(1/2:ℝ):=by
  classical
  intro angles domains P₀ J₁ raw cover
  have pc:Continuous (fun u:ℝ×(Y i)=>P.eval u.1 u.2):=Ps.continuous
  obtain ⟨δu,dpU,ret⟩:=c30rTod6_each_actual_strictly_retained_point_of_both_mixed_types_has_one_original_two_axis_source_for_both_power_inequalities_uniformly_for_the_entire_parameter_band N Qe e θ i mark G κ η l P Fp B trace 1 (1/2) γ pc flight event room cover
  have coverSwitch:=(both_actual_power_readers_and_their_same_opening_and_first_jet_can_be_consumed_directly_by_the_unmodified_and_closed_switch_point_theorems cover).2
  obtain ⟨δc,dpC,m,mp,V,Vp,cap⟩:=c30rTod6_both_mixed_genuine_positive_closed_shoulders_need_only_the_canonical_cap_rows_on_the_true_angular_chart_and_keep_the_same_installed_spacetime_and_power_frames N Qe e θ i mark G κ η l P Fp B trace 1 (1/2) γ Ps angleInv θsmooth room coverSwitch
  obtain ⟨b,early,small,rimC,rimR,pay⟩:=c30rTod6_the_installed_positive_cap_and_its_true_closed_and_retained_parts_consume_only_the_actual_two_page_fixed_rim_trace
    N Qe Walls e er de sep i κ (min d₀ (min δu δc)) start kp (lt_min dp (lt_min dpU dpC)) tail
  have rb:Real.exp (-b)<d₀:=small.trans_le (min_le_left _ _)
  have both:Real.exp (-b)<min δu δc:=small.trans_le (min_le_right _ _)
  refine ⟨b,early,rb,?_⟩
  intro r₀ rim
  refine ⟨rimC,rimR,?_⟩
  intro c bcut p φ X L A R band O Pcap W ss hs par late deep dom rd native side tag gap ps prad install kind clock gravity scale low hi seed changeCap angular old terminal K d D C Z₀ D₀ tst pre
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
  letI:T2Space D:=tst
  letI:PreconnectedSpace D:=pre
  have εlate:c30rTod5OriginalRatioScale false (c i)<δc:=by
    change 4*Real.exp (-c i)<δc
    rw [show (4:ℝ)*Real.exp (-c i)=Real.exp (Real.log 4-c i) by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]]
    exact (Real.exp_lt_exp.mpr (show Real.log 4-c i< -b by linarith only [late])).trans (both.trans_le (min_le_right _ _))
  apply pay c bcut p θ φ X L A R band Pcap W ss hs par late deep dom rd side tag gap ps prad install kind clock gravity scale low angular old terminal
  · intro x _ k a sw off back
    have data:=cap c p X L A dom rd native a.2 a.1 (Pcap.gapUnits i) (Pcap.gapUnitsPos i) prad 0 ss R tag O Pcap hs W
      (fun j y=>congrFun (congrFun (install j) ss) y) kind rfl clock gravity scale low hi seed changeCap par k x sw off back εlate rfl old terminal
    exact ⟨m,mp,V,_,data⟩
  · intro x inside above
    have xD:x∈D₀:=interior_subset inside
    obtain ⟨⟨page,q⟩,eq⟩:=x.property
    have literal:actualFillingDoubleIncl d page q=x:=Subtype.ext eq
    have loc:q.val∈(e i).source ∧ b≤(e i q.val).1:=by
      have hq: q=x.val.2:=congrArg Prod.snd eq
      rw [hq];exact xD
    have qeq:q=x.val.2:=congrArg Prod.snd eq
    have retained:R.hi i<X.radius q.val:=by rw [qeq];exact above
    have withinSide:q∈R.side i:=by rw [side];exact loc.1
    have smallQ:Real.exp (-((e i) q.val).1)<δu:=(Real.exp_le_exp.mpr (neg_le_neg loc.2)).trans_lt (both.trans_le (min_le_left _ _))
    rw [←literal]
    exact ret K X.radius L A R W old terminal q page loc.1 withinSide retained smallQ

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_two_actual_ordinary_end_orientations_give_uniform_true_positive_height_from_only_the_two_boundary_values_of_one_fixed_rim
#print axioms EMClassification.C30RSeatEnds.c30rTod6_both_real_mixed_positive_ends_give_uniform_true_height_from_only_the_same_two_signed_boundary_values_at_one_fixed_rim

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds ClassificationInput WedgeEdge ContinuousLinearMap
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {J:Type*}[Fintype J]{Y:J→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option J
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=J))
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "Q" => (C30RBase H)
local instance c30rTod6ActualFillingTraceOrbitChart {C:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase C):=C.actualOrbitChartedSpace

/-- A single compact reference rim of the *same* joined double controls the entire
positive end on both pages of every later physical solve.  The angular input of each
filling is a chart read of its one deformed field G' in the already registered book. -/
def C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(k:J)(κ:ℝ)
    (Walls:ActualGraphNativeLogClockCollars Q Idx)(d₀ start:ℝ)
    (G:letI:=book.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (trace:∀i:Idx,Ang i→ℝ×ℝ×ℝ) : Prop :=
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=book.ch
    letI(j:J):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:J):ChartedSpace Ω (Y j):=book.ch (some j)
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun j:Idx=>j.isSome) trace
    let e:=book.log
    let θ:=book.angle
    let i:Idx:=some k
    ∃ b:ℝ, max start (Walls.start i)<b ∧ Real.exp (-b)<d₀ ∧
    let r₀:=Real.exp (-b)
    let rim:=(e i).symm '' ({b}×ˢ(univ:Set (Ang i)))
    IsCompact rim ∧ (∀a∈(e i).source,(e i a).1=b→a∈rim) ∧
    ∀(c bcut:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)
      (φ:Idx→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σk,Ang k) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(band:Set ℝ)
      (Pcap:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
      (one:1∈band)(ss:ℝ),ss∈band→ss∈Icc (0:ℝ) 1→b+Real.log 4<c i→b≤bcut i→
    (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
    (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
    (letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)→
    R.side i=Subtype.val ⁻¹' (e i).source→R.label=Sigma.fst→
    (∀s,φ i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (p i).source=Ioi (bcut i)→(∀s,p i s=Pcap.gapUnits i*(Real.exp (-s)-Real.exp (-c i)))→
    (∀j,W.model j=Pcap.producesIntrinsicCaps.writtenModel j)→Pcap.kind i=.nondegenerate→
    Pcap.timeUnits i=1→Pcap.κ i=κ→Pcap.scale i=4*Real.exp (-c i)→R.lo i=Pcap.gapUnits i*(4*Real.exp (-c i))/4→R.hi i=3*Pcap.gapUnits i*(4*Real.exp (-c i))/4→
    (∀(x:Y k)(t:ℝ)(v:Ω),v∈(book.angle (some k) x).target→t∈band→
       let j:Aw:=⟨some k,x⟩
       Pcap.Γ j (t,v)=G'.capGamma book.angle j (t,v) ∧ Pcap.γ j (t,v)=G'.capScreen book.angle j (t,v) ∧
          Pcap.Y j (t,v)=G'.capY book.angle j (t,v))→
    ∀(old:Bool×Q)(terminal:Σk,Ang k),
    let K:=c30rTod5SameOriginalCut e c
    let d:=X.radius∘(Subtype.val:K→Q)
    let D:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:=C.sameChartedSpace d
    letI:=C.sameDoubleIsManifold d
    let Z:=W.actualWholePhysicalFill old terminal
    let D₀:Set D:={x|x.val.2.val∈(e i).source ∧ b≤(e i x.val.2.val).1}
    ∀[T2Space D][PreconnectedSpace D],
    ∀(A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')(base:D)(u:D→ᵇℝ),
    C30RTod5ActualNormalizedSharpZero F base ss u→
    (∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
    ∀(j:D→C30RTod5SignedFillIndex H (Σk,Ang k)),
    (∀x,A'.chart x=C.chart (j x))→(∀x y,F.G ss x y=Z.actualTensor ss (j x) y)→
    ∀B₀:ℝ,(∀x∈D₀,(e i x.val.2.val).1=b→|u x|≤B₀)→
    ∀x∈D₀,|u x|≤B₀+5*r₀^(1/2:ℝ)

end
end EMClassification.Tod4
