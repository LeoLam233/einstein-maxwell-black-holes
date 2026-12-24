import C30RSeatEndsTheCanonicalChargedExtremeSwitchAtEachActualClosedRatioCutHasExactlyTheFourMetricAndFirstJetOfTheSameNonlinearTemporalInterpolationInItsRealSignedReceivingChartR2
import C30RTod5TheActualInnerAndOuterRimPacketsDetermineOneCanonicalHeterogeneousAngularAtlasOnTheirOwnLabelsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
def OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val](k:↥c₀.val)
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
    (K:Set (ℝ×Ω))(δ B₀:ℝ):Prop:=
    ∀ [Fintype ((edgeComponents R₀.sectionSet))] (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i:Option ((edgeComponents R₀.sectionSet)),OpenPartialHomeomorph (C30RBase H) (ℝ×C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i))(c:Option ((edgeComponents R₀.sectionSet))→ℝ)(p:Option ((edgeComponents R₀.sectionSet))→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i→OpenPartialHomeomorph (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω){φ:Option ((edgeComponents R₀.sectionSet))→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (i₂:↥c₀.val),let j:Σi,C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) i:=⟨some c₀,i₂⟩
    letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
    letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
    ∀ (σ l η:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c₀.val,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))

    (side:ℝ)(ss:side^2=1)(orient:∀t,orientedStationaryTime up t=σ*t)
    (R:C30RTod5ActualSameTruncationShellRoster A L (Option ((edgeComponents R₀.sectionSet)))){Spar:Set ℝ}
    (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R Spar)
    (s:ℝ)(sS:s∈Spar)(sI:s∈Icc (0:ℝ) 1)
    (kind:F.kind (R.label j)=.degenerate)(gunit:F.gapUnits (R.label j)=g)(tunit:F.timeUnits (R.label j)=1)
    (scale:F.scale (R.label j)=c30rTod5OriginalRatioScale false (c j.1))
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>P.eval t.1 t.2))
    (smoothW:ContMDiff (RModel.prod PC) PC ∞ (fun t:ℝ×↥c₀.val=>Φ (t.2,t.1)))(W₀:∀x,Φ (x,0)=x)
    (gs:Continuous Γ)(ti:∀t x,tr (P.eval t x)=tr x)
    (iso:∀t x u v,actualOriginalChargedTangentGram A₀ (P.eval t x)
        (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=actualOriginalChargedTangentGram A₀ x u v)
    (wr:∀x∈(chartAt Ω k).source,(chartAt Ω k) x∈Metric.ball (chartAt Ω k k) (A₀ k).d→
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
    (b:Bool)(p₀:C30RBase H)(z:E),
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let E₀:=chartAt Ω k
    let a:=c30rTod5CanonicalTravelSlots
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
    0<ε→β z∈Metric.ball (E₀ k) (A₀ k).d→y z∈(θ j.1 j.2).source→
    Z z∈(C.chart (.inr j)).target→pts z∈W.room location→
    (r z∈Icc (1/2:ℝ) 1)→l < -Real.log (ε*r z)→Γ (y z)*(ε*r z)∈Ioo (0:ℝ) η→
    ε<δ → (axisRead 1 z,chargedGaussianAngleProjection z)∈K →
    let active:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home location))
    let limiting:=originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    ‖actualPhysicalFullMetricJet active z-actualPhysicalFullMetricJet limiting z‖≤B₀*ε

theorem a_single_uniform_native_end_price_holds_simultaneously_on_all_actual_late_closed_switches_of_that_exact_counted_rim_in_its_registered_physical_double
    (τ:ℝ)(Q₀:ActualNormalizedErnstPotentials H)(R₀:OriginalC30RSignedDegreeSection H)
    (c₀:(edgeComponents R₀.sectionSet))[ch₀:ChartedSpace Ω ↥c₀.val][man₀:IsManifold PC ∞ ↥c₀.val](k:↥c₀.val)
    (V:ℝ→ℝ×↥c₀.val→M)(Γ:↥c₀.val→ℝ)(Φ:↥c₀.val×ℝ→↥c₀.val)(P:StationaryFlow ↥c₀.val)
    (up:Bool)(A₀:(i:↥c₀.val)→OriginalNativeChargedHorizonRoom H V i)(tr:↥c₀.val→ℝ×ℝ×ℝ)
    (K:Set (ℝ×Ω))(δ B₀:ℝ)(bp:0≤B₀):
    let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
    let X:=originalChargedScaledCorotatingEvent V k Γ Φ
    let raw:=fun (ε s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Q₀ s)
    let model:=fun s=>originalSharpExtremePhysicalLimit A₀ Γ tr P.eval up k s
    (∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
       ‖actualPhysicalFullMetricJet (fun w=>c30rTod5GenuineNativeTemporalCutoff (raw ε s w) (model s w) (originalPhysicalRatioCutoffProfile false w)) z-actualPhysicalFullMetricJet (model s) z‖≤B₀*ε) →
     OriginalAllActualInstalledCanonicalExtremeSwitchesOfThisSameCofinalRimHaveFirstJetPrice τ Q₀ R₀ c₀ k V Γ Φ P up A₀ tr K δ B₀:=by
   intro π X raw model price inst N e c p θ φ D L A dom read i₂ j σ l η sign invP invΦ comm flight event g gp shape side ss orient R Spar O F s sS sI kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z
   intro C ε E₀ a β r y h Z Xloc B W location pts Jac pos pull ep launch ang tar room band late small ed hz active limiting
   letI : ChartedSpace Ω (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := ch₀
   letI : IsManifold PC ∞ (C30RTod5SharpRimAngle (fun i:edgeComponents R₀.sectionSet=>↥i.val) j.1) := man₀
   have receipt:=the_full_first_jet_of_the_actual_installed_extreme_switch_on_both_pages_of_its_closed_ratio_cut_is_exactly_the_genuine_nonlinear_ADM_interpolation_of_its_original_physical_field_and_its_parameterized_canonical_cap N Q₀ e c p θ D L A dom read j k V Γ Φ P σ l η sign invP invΦ comm flight event g gp shape side ss up orient R O F A₀ tr s sS kind gunit tunit scale flow smoothW W₀ gs ti iso wr forward back original parameter book installed first last b p₀ z ep launch ang tar room band late small
   exact receipt.2.2 B₀ bp (price ε ⟨ep,ed⟩ s sI z hz)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_single_uniform_native_end_price_holds_simultaneously_on_all_actual_late_closed_switches_of_that_exact_counted_rim_in_its_registered_physical_double
