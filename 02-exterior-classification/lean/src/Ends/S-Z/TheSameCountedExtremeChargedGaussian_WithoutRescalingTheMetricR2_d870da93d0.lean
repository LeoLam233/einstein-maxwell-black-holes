import C30RSeatEndsEachActualUnmodifiedExtremePowerWindowOnTheOriginalOrbitHasBothCurvatureSignsAndItsOwnSmoothRegularFourDimensionalSpacetimeReaderInTheNativeOldChartWithItsActualOpenSource
import C30RSeatEndsEveryActualInstalledPointOfTheExtremeCanonicalClosedSwitchHasBothTruePowerGraphPressuresAndCurvaturesAndTheFullFirstJetInItsOwnOriginalUnboundedTimeCoordinateR2WithTheActualOpenRadiusR2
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
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "Ω" => (ℝ×ℝ)
open Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 0 in
theorem the_identical_original_extreme_cap_gaussian_clock_and_material_four_tensor_supply_the_cutoff_independent_retained_and_installed_power_curvatures_at_each_actual_spatial_point_and_written_physical_time
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val][CompactSpace ↥c₀.val]
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
 (slopePower slopeSize l η:ℝ)(ηp:0<η)(gs:Continuous Γ)(gpos:∀y,0<Γ y)
 [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
 (σ:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e (some c₀)).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))

 (pc:Continuous (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×↥c₀.val=>P.eval v.1 v.2))
 (es:letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
     let ee:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c₀.val):=e (some c₀)
     ContMDiffOn (RModel.prod PC) CutModel ∞ ee.symm ee.target)
(active:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c₀.val=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
  (fun k U d m=>OriginalEveryActualInstalledCanonicalExtremeClosedTransitionPreservesBothSignedPhysicalPowerGraphCurvatures τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d slopePower slopeSize m)
  (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B))
 (retained:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:(↥c₀.val)=>chartAt Ω k) (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A₀ k).d)
   (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Q₀ s)) (Icc (1/2:ℝ) 1 ×ˢU) slopePower slopeSize d m) (fun k U d B=>OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr (Icc (1/2:ℝ) 1 ×ˢ U) d B)):
 (∃(F:Finset (↥c₀.val))(δ m₀:ℝ),0<δ ∧ 0<m₀ ∧
 ∀(q:(C30RBase H))(qe:q∈(e (some c₀)).source)(O:Set (C30RBase H))(oo:IsOpen O)(qo:q∈O)(T:ℝ),
 Real.exp (-((e (some c₀)) q).1)<δ → ∃k∈F,
 let old:=((e (some c₀)) q).2
 let ε:=Real.exp (-((e (some c₀)) q).1)
 let a:=c30rTod5CanonicalTravelSlots
 let c:=chartAt Ω k
 let z:=a.symm (σ*ε*T,(1:ℝ),c (P.eval (σ*T) old))
 let r:=fun w:E=>ε*(a w).2.1
 let t:=fun w:E=>σ*(a w).1/ε
 let y:=fun w:E=>P.eval (-(σ*t w)) (c.symm (a w).2.2)
 let uri:=fun w:E=>(-Real.log (r w),y w)
 let orbit:=fun w:E=>(e (some c₀)).symm (uri w)
 let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
 let slope:=fun (u:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope slopeSize slopePower u (w 1) else 0
 (∀s∈Icc (0:ℝ) 1,let g:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s);let u:=ε^(1-slopePower)
 (g z).det<0 ∧ 0<stationaryGraphPressure g (slope u) z ∧ 0<stationaryGraphPressure g (slope (-u)) z ∧
 chartVectorDivergence g (stationaryGraphNormalCoord g (slope u)) z≤ -(m₀*u) ∧
 m₀*u≤chartVectorDivergence g (stationaryGraphNormalCoord g (slope (-u))) z) ∧
 t z=T ∧ r z=ε ∧ uri z=(e (some c₀)) q ∧ orbit z=q ∧ X z=(N.product (T,q)).val ∧
 (∀w:E,HasFDerivAt t ((σ/ε) • axisRead 0) w) ∧ (∀w:E,HasFDerivAt r (ε • axisRead 1) w) ∧
 (PhysicalRegularAt X z ∧
 (letI:ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
  ∀base:(C30RBase H),orbit z∈(extChartAt CutModel base).source→
  let F:=fun w:E=>actualAxisRepack.symm (t w,extChartAt CutModel base (orbit w))
  (∃U:Set E,IsOpen U ∧ z∈U ∧ ContDiffOn ℝ ∞ F U) ∧ ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
  (∀w:E,actualAxisRepack (F w)=(t w,extChartAt CutModel base (orbit w))) ∧ X=ᶠ[𝓝 z](c30rSourceRoom N base)∘F ∧
  ∀s:ℝ,(fun w:E=>(actualChartJacobian F w).transpose*c30rGSharpFromOriginal N Q₀ base s (F w)*actualChartJacobian F w)
       =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q₀ s))) ∧
 ∀ᶠ w in 𝓝 z,orbit w∈O ∧ (a w).2.2∈c.target ∧ 0<r w ∧ l < -Real.log (r w) ∧
   ((e (some c₀)) (orbit w))=uri w ∧ X w=(N.product (t w,orbit w)).val) ∧
 (∃(Fₗ:Finset ↥c₀.val)(δ m₀ B₀:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B₀ ∧
 ∀ (c:Option ((edgeComponents R₀.sectionSet))→ℝ)(p:Option ((edgeComponents R₀.sectionSet))→OpenPartialHomeomorph ℝ ℝ){φ:Option ((edgeComponents R₀.sectionSet))→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (i₂:↥c₀.val),let j:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i:=⟨some c₀,i₂⟩
    letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
    letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
    ∀(g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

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
  (parameter:∀η:Ω,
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
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
    let B:=book.physicalRoomBook (b,p₀) j
    let W:=B.physicalFilling
    let location:C30RTod5ActualFillRoomIndex (C30RBase H) (Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i):=.switch j (b,p₀)
    let pts:=fun w:E=>(C.chart (.inr j)).symm (Z w)
    let Jac:=actualChartJacobian h
    let pos:=fun w:E=>C.chart (W.home location) (pts w)
    let pull:=fun (U:SpaceModel→Matrix Ix4 Ix4 ℝ) (w:E)=>(Jac w).transpose * U (pos w) * Jac w
    let active:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location))
    let limiting:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    let slope:=fun (h:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope slopeSize slopePower h (w 1) else 0
    let amplitude:=ε^(1-slopePower)
    (∀w:E,(actualAxisRepack (h w)).1=σ*(axisRead 0 w)/ε ∧ (actualAxisRepack (h w)).2=Z w) ∧
 (∀ᶠ w in 𝓝 z,pts w∈(C.chart (.inr j)).source ∧ C.chart (.inr j) (pts w)=Z w ∧
   c30rTod5PhysicalSignedEndRadius ε ((pts w).val.1/g)=ε*axisRead 1 w ∧
   c30rTod5NativeSignedAffineRadius false ε g (pts w).val.1=ε*axisRead 1 w ∧
   (pts w).val.2.val∈(e j.1).source ∧
   (e j.1) (pts w).val.2.val=(-Real.log (ε*axisRead 1 w),(θ j.1 j.2).symm (L.symm (Z w)).2)) ∧
 pts z=point ∧ actualAxisRepack (h z)=(T,w₀) ∧ (e j.1) point.val.2.val=(-Real.log r₀,old) ∧
    DifferentiableAt ℝ h z ∧ IsUnit (Jac z).det ∧ Jac z 0 0=σ/ε ∧ (∀b:Ix3,Jac z 0 b.succ=0) ∧
    ‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet limiting z‖≤B₀*ε ∧
    (active z).det<0 ∧ 0<stationaryGraphPressure active (slope amplitude) z ∧
      0<stationaryGraphPressure active (slope (-amplitude)) z ∧
      chartVectorDivergence active (stationaryGraphNormalCoord active (slope amplitude)) z≤ -m₀*amplitude ∧
      m₀*amplitude≤chartVectorDivergence active (stationaryGraphNormalCoord active (slope (-amplitude))) z):=by
 classical
 let ee:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c₀.val):=e (some c₀)
 constructor
 · exact the_retained_charged_extreme_power_window_on_every_real_old_end_point_and_at_every_time_reads_the_exact_regular_original_spacetime_tensor_and_clock_in_its_own_true_spatial_chart_with_an_actual_open_C_infinity_domain N Q₀ ee V Γ Φ P σ l η ηp gpos sign gs pc invP invΦ comm flight event ps es slopeSize slopePower _ _ retained
 · obtain ⟨F,δ,m,B,dp,mp,bp,pay⟩:=at_every_real_clock_on_each_actual_point_of_its_installed_closed_extreme_switch_one_original_receiving_window_pays_both_power_graph_pressures_the_two_opposite_curvatures_and_the_whole_metric_first_jet_and_records_the_literal_old_radius_as_a_true_open_germ_on_that_same_installed_page τ Q₀ R₀ c₀ V Γ Φ P up A₀ tr slopePower slopeSize l η ηp gs gpos N e θ active
   refine ⟨F,δ,m,B,dp,mp,bp,?_⟩
   intro c p φ D L A dom read i₂ j
   exact pay c p D L A dom read i₂ σ sign invP invΦ comm flight event
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_identical_original_extreme_cap_gaussian_clock_and_material_four_tensor_supply_the_cutoff_independent_retained_and_installed_power_curvatures_at_each_actual_spatial_point_and_written_physical_time
