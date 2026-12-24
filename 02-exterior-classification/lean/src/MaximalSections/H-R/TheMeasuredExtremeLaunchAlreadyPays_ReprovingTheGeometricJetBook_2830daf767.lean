import C30RTod5EveryActualClosedDegenerateShoulderAtEachPhysicalTimeCarriesItsOwnInstalledStationaryMinusBothTravelVelocitiesR3
import C30RTod5TheRealUnroundedDegenerateShoulderRadiusIsAlreadyTheRoundedCapDriftRadiusInItsOwnExactUnitsR2
import C30RSeatEndsEveryActualClosedPointOfTheExtremePhysicalDoubleAtEveryRealClockValueHasAProvedOriginalGaussianLaunchAndTheLiteralInverseOfItsInstalledSwitchR3
import C30RTod5TheOriginalExtremeBodyChoosesOnePhysicalReceivingCoverAndUniformActiveThresholdUsingItsSameUncutTrueMetricJetR4
import C30RTod5TheActualDegenerateClosedShoulderKeepsItsOwnTimeMinusBothAngularDirectionsThroughoutTheTrueSharpFamilyR2

open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "Ω" => (ℝ×ℝ)
set_option maxHeartbeats 0 in
theorem c30rTod5_each_same_true_degenerate_launch_shoulder_pays_the_exact_installed_cap_drift_at_its_own_receiving_chart
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c₀.val=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
  (fun _ _ _ _=>True)
  (fun k U d B=>C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Q₀ A₀ Γ Φ P.eval up tr k (Icc (1/2:ℝ) 1×ˢU) d B ∧
    C30RTod5TheActualExtremeLaunchUniformStationaryCompensation A₀ Γ P.eval up tr k (Icc (1/2:ℝ) 1×ˢU) d B)):
 ∃(Fₗ:Finset ↥c₀.val)(δ m₀ B₀:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B₀ ∧
 ∀ (c:Option ((edgeComponents R₀.sectionSet))→ℝ)(p:Option ((edgeComponents R₀.sectionSet))→OpenPartialHomeomorph ℝ ℝ){φ:Option ((edgeComponents R₀.sectionSet))→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (i₂:↥c₀.val),let j:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i:=⟨some c₀,i₂⟩
    letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
    letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
    ∀(σ:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L (Option ((edgeComponents R₀.sectionSet)))){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (s:ℝ)(sS:s∈Spar)(sI:s∈Icc (0:ℝ) 1)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀k:↥c₀.val,∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
        mfderiv PC PC (chartAt Ω k) x (mfderiv RModel PC (fun t:ℝ=>Φ (x,t)) 0 (1:ℝ))=
        chargedNativePhysicalDriftVector (A₀ k).A (Γ∘(chartAt Ω k).symm) ((chartAt Ω k) x))
    (forward:ContMDiffOn PC PC ∞ (θ j.1 j.2) (θ j.1 j.2).source)
    (back:ContMDiffOn PC PC ∞ (θ j.1 j.2).symm (θ j.1 j.2).target)
  (original:∀y∈(θ j.1 j.2).source,
    O.Γ j (1,(θ j.1 j.2) y)=Γ y ∧
    (∀v w:Ω,O.γ j (1,(θ j.1 j.2) y) v w=actualOriginalChargedTangentGram A₀ y
      (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) v) (mfderiv PC PC (θ j.1 j.2).symm ((θ j.1 j.2) y) w)) ∧
    O.Y j (1,(θ j.1 j.2) y)=σ • deriv (fun t:ℝ=>(θ j.1 j.2) (P.eval t y)) 0 ∧
    O.W j (1,(θ j.1 j.2) y)=σ • mfderiv PC PC (θ j.1 j.2) y (mfderiv RModel PC (fun t:ℝ=>Φ (y,t)) 0 (1:ℝ)))
  (parameter:∀η∈(θ j.1 j.2).target,
    let g:=O.γ j (1,η)
    let v:=O.Y j (1,η)
    let u:=tr ((θ j.1 j.2).symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧
    F.Y j (s,η)=O.Y j (1,η) ∧ F.W j (s,η)=O.W j (1,η))

    (book:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q₀ A L R Spar)
    (installed:∀q x,book.model q s x=F.producesIntrinsicCaps.writtenModel q s x)
    (first:R.lo (R.label j)=g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (last:R.hi (R.label j)=3*g*c30rTod5OriginalRatioScale false (c j.1)/4)
    (fallback:Bool×C30RBase H)(terminal:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i)
    (b:Bool)(p₀:C30RBase H)(point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)))(T:ℝ),
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    point∈R.physicalRoom (.switch j (b,p₀))→R.lo (R.label j)≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi (R.label j)→ε<δ→
    ∃k∈Fₗ,
    let C:=A.closedWrittenDoubleCover.repackNative L
    let w₀:=C.chart (.inr j) point
    let ξ:=(L.symm w₀).1
    let old:=(θ j.1 j.2).symm (L.symm w₀).2
    let side:ℝ:=if ξ<0 then -1 else 1
    let r₀:=c30rTod5NativeSignedAffineRadius false ε g ξ
    let E₀:=chartAt Ω k
    let a:=c30rTod5CanonicalTravelSlots
    let z:=a.symm (σ*ε*T,r₀/ε,E₀ (P.eval (σ*T) old))
    let β:=fun w:E=>(a w).2.2
    let r:=fun w:E=>(a w).2.1
    let y:=fun w:E=>P.eval (-(a w).1/ε) (E₀.symm (β w))
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ j.1 j.2) k
    let Z:=fun w:E=>(actualAxisRepack (h w)).2
    let Fw:=(book.physicalRoomBook (b,p₀) j).physicalFilling
    let loc:C30RTod5ActualFillRoomIndex (C30RBase H) (Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i):=.switch j (b,p₀)
    let u:=actualAxisRepack.symm (1,L (0,-F.producesIntrinsicCaps.drift j (s,w₀)))
    actualAxisRepack (h z)=(T,w₀) ∧ (C.chart (.inr j)).symm (Z z)=point ∧
    old∈(θ j.1 j.2).source ∧ (e j.1) point.val.2.val=(-Real.log r₀,old) ∧
    r₀∈Icc (ε/2) ε ∧
    actualFillingPair4 ((book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) w₀) u u<0:=by
 classical
 letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
 letI:T2Space (C30RBase H):=H.actualOutsideOrbitT2
 obtain ⟨Fₗ,δ,m₀,B₀, dp,mp,bp,pay⟩:=
   c30rTod5_every_actual_closed_degenerate_shoulder_from_the_true_compact_launch_cover_pays_its_own_installed_stationary_minus_both_travel_columns
     τ Q₀ R₀ c₀ V Γ Φ P up A₀ tr l η ηp gs gpos N e θ uniform
 refine ⟨Fₗ,δ,m₀,B₀,dp,mp,bp,?_⟩
 intro c p φ D L A dom read i₂ j
 letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
 letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
 intro σ sign invP invΦ comm flight event g gp shape orient R Spar O F s sS sI kind gunit tunit scale flow smoothW W₀ ti iso wr forward back original parameter book installed first last fallback terminal b p₀ point T ε live below above late
 obtain ⟨k,kf,core⟩:=pay c p (φ:=φ) D L A dom read i₂ σ sign invP invΦ comm flight event g gp shape orient R O F
   s sS sI kind gunit tunit scale flow smoothW W₀ ti iso wr forward back original parameter book installed first last b p₀ point T live below above late
 refine ⟨k,kf,?_⟩
 intro C w₀ ξ old side r₀ E₀ a z β r y h Z Fw loc u
 obtain ⟨clock,identify,oldIn,source,band',neg⟩:=core
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 let Gw:=(book.physicalRoomBook fallback terminal).physicalFilling
 have H₁ : ((book.actualWholePhysicalFill fallback terminal).actualTensor s (.inr j) w₀)=Gw.tensor loc s w₀:=
   Gw.actual_physical_filling_reads_its_written_home s sS loc point live
 have H₀ : Fw.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (Fw.home loc) w₀=Fw.tensor loc s w₀:=
   Fw.actual_physical_filling_reads_its_written_home s sS loc point live
 have same : Gw.tensor loc s w₀=Fw.tensor loc s w₀:=rfl
 have vv:=c30rTod5_the_original_extreme_shoulder_drift_is_its_two_native_motion_columns_with_the_same_actual_unrounded_radius
   F j s w₀ ε g ep gp kind tunit gunit scale band'.1
 refine ⟨clock,identify,oldIn,source,band',?_⟩
 dsimp only [u]
 rw [H₁,same,←H₀,vv]
 exact neg
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_each_same_true_degenerate_launch_shoulder_pays_the_exact_installed_cap_drift_at_its_own_receiving_chart
