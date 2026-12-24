import C30RTod6TheBareOriginalUnitExteriorCarriesOneSolvedOldBookAndEveryRealPositiveCofinalFillingWithItsOwnMaterialFiniteEndPrices
namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "OrbitQ" => C30RBase H
local instance : ChartedSpace SpaceModel OrbitQ := H.actualOrbitChartedSpace

variable (R:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R.sectionSet
local notation "Labels" => (fun i:Ix=>Subtype i.val)
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle Labels
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Ω" => (ℝ×ℝ)


def C30RTod6TheTrueCofinalPhysicalBandOfSharpFillingsUsesThisSpecifiedOriginalErnstTraceOnAllOfItsCapFields [Fintype Ix]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (D:∀i:Ix,PhysicalReferenceForOneOriginalMark R i)(J₀:∀i:Ix,ℝ→Labels i→M)
    (C:ActualGraphNativeLogClockCollars OrbitQ Idx)(B:C30RTod5ActualSharpFillingRimAtlas (Q:=OrbitQ) Labels)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:Ix→ℝ)
    (X:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles (Labels i))
    (phase:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5ActualCommonCapAngularPhase (X i))
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (mark:Bool×OrbitQ)(terminal:Σi:Idx,Ang i)(δ:ℝ)(tr:∀i:Ix,Labels i→ℝ×ℝ×ℝ):Prop:=
    letI := B.ch
    ∃ m:Idx→ℝ,
      (∀i,a i≤m i) ∧ C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L ∧
      C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ ∧
      (∀i y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr i y))) ∧
      let tre:∀i:Idx,Ang i→ℝ×ℝ×ℝ:=fun i=>i.casesOn (fun _=>0) tr
      (letI (v:Ix):ChartedSpace Ω (Labels v):=B.ch (some v); ∀i:Ix,0<κ i→
        (∀d₀>0,C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace
          N Qe B i (κ i) C d₀ (max (a (some i)) (B.base (some i))) G tre) ∧
        C30RTod6TheActualSelectedPositiveEndHasTheSameRegisteredNativeAngularReaderForAllItsLateMeasuredRoots
          R (Σ j:Idx,Ang j) N Qe B i (D i) (phase i).action (phase i).ang (κ i)) ∧
      let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) tre
      let kind : Idx→C30RTod5OriginalCapType:=fun i=>i.elim .asymptoticallyFlat (fun i=>if κ i=0 then .degenerate else .nondegenerate)
      let kap : Idx→ℝ:=fun i=>i.elim 0 κ
      (∀i y,G'.Γ i 1 y=G.Γ i 1 y ∧ G'.γ i 1 y=G.γ i 1 y ∧ G'.Yfield i 1 y=G.Yfield i 1 y ∧ G'.Wfield i 1 y=G.Wfield i 1 y) ∧
    (    letI:ChartedSpace SpaceModel OrbitQ:=H.actualOrbitChartedSpace
    letI:Fintype Idx:=Fintype.ofFinite Idx
    letI:=B.ch
    let e:=B.log
    let θ:=B.angle
    let b(n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (m i))+(n:ℝ)+1
    let c(n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
    let K(n:ℕ):Set OrbitQ:=c30rTod5SameOriginalCut e (c n)
    ∀n,∃ (φ:Idx→ℝ→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(v:Idx→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e (c n) φ)
      (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:K n→OrbitQ)) OrbitQ (Σi:Idx,Ang i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L Idx)
      (P:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ))),
      (∀i,C.start i≤b n i ∧ m i<b n i ∧ B.base i<b n i) ∧
      (∀i,v i≠0 ∧ (p i).source=Ioi (b n i) ∧
        ∀x,let σ:ℝ:=if c30rTod5IsOriginalAFLabel i then 1 else -1
          p i x=v i*(Real.exp (σ*x)-Real.exp (σ*c n i))) ∧
      (∀i,Continuous (φ i) ∧ StrictAnti (φ i) ∧ φ i (c n i)=0 ∧ φ i (b n i)=1 ∧
        (p i).source=Ioi (b n i) ∧ ∀x,p i x=φ i x) ∧
      (∀i,
        let g := (c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹
        let eps:=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i)
        R.lo i=g*(if c30rTod5IsOriginalAFLabel i then eps else eps/4) ∧
        R.hi i=g*(if c30rTod5IsOriginalAFLabel i then 2*eps else 3*eps/4) ∧
        R.hiOpen i=g*(if c30rTod5IsOriginalAFLabel i then 5*eps/2 else eps)) ∧
      R.label=Sigma.fst ∧ (∀i,R.side i=Subtype.val ⁻¹' (e i).source) ∧
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source) ∧
      (∀j,(A.terminal j).target=(fun z:Ici (0:ℝ)×Ω=>(z.1.val,z.2)) ⁻¹' (c30rTod5PhysicalRimChart e p θ j).target) ∧
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val) ∧
      (∀i,P.kind i=kind i ∧ P.κ i=kap i ∧
        P.scale i=c30rTod5OriginalRatioScale (c30rTod5IsOriginalAFLabel i) (c n i) ∧
        P.gapUnits i=(c30rTod5PhysicalDepthGap (c30rTod5IsOriginalAFLabel i) (c n i) (b n i))⁻¹ ∧ P.timeUnits i=(if c30rTod5IsOriginalAFLabel i then N.a else 1)) ∧
      (∀j z,P.Γ j z=G'.capGamma θ j z ∧ P.γ j z=G'.capScreen θ j z ∧ P.Y j z=G'.capY θ j z ∧ P.W j z=G'.capW θ j z) ∧
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j) ∧
      let Δ:=A.closedWrittenDoubleCover.repackNative L
      let Z:=W.actualWholePhysicalFill mark terminal
      (∀i x,x∈(Δ.chart i).source→∀s∈Icc δ 1,x∈R.actualTemporalEndZone →
        ((Z.actualTensor s i (Δ.chart i x))⁻¹) 0 0<0) ∧
      (∀j x,x∈R.physicalRoom (.cap j)→∀s∈Icc δ 1,Z.actualTensor s (.inr j) (Δ.chart (.inr j) x)=
        P.producesIntrinsicCaps.writtenModel j s (Δ.chart (.inr j) x)) ∧
      ∀ (q:K n),q∉R.baseClosed→∀ b₀ p₀,q.val∈(extChartAt CutModel p₀).source→
        let x:=actualFillingDoubleIncl (X.radius∘(Subtype.val:K n→OrbitQ)) b₀ q
        let i:C30RTod5SignedFillIndex H (Σi:Idx,Ang i):=.inl (b₀,p₀)
        x∈(Δ.chart i).source ∧ Δ.chart i x=(extChartAt CutModel p₀) q.val ∧
        ∀s∈Icc δ 1,∀t:ℝ,Z.actualTensor s i (Δ.chart i x)=
          c30rGSharpFromOriginal N Qe p₀ s (actualAxisRepack.symm (t,(extChartAt CutModel p₀) q.val)))

/-- The native Ernst readings on each actual original marked ray have a unique Hausdorff limit. Thus the terminal data, the smooth marked native positive-end clock and the physical two-sided height law may be fixed once, before varying the lower ends of the compact parameter bands; the cut thresholds and the fillings are still allowed to depend on the band. -/
theorem c30rTod6_one_actual_original_Ernst_trace_and_its_same_marked_angular_germs_and_height_prices_work_for_all_positive_bands_together_before_any_parameter_approaches_zero [Fintype Ix]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (D:∀i:Ix,PhysicalReferenceForOneOriginalMark R i)(J₀:∀i:Ix,ℝ→Labels i→M)
    (C:ActualGraphNativeLogClockCollars OrbitQ Idx)(B:C30RTod5ActualSharpFillingRimAtlas (Q:=OrbitQ) Labels)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:Ix→ℝ)
    (X:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles (Labels i))
    (phase:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5ActualCommonCapAngularPhase (X i))
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (mark:Bool×OrbitQ)(terminal:Σi:Idx,Ang i)
    (bands:∀δ:ℝ,0<δ→δ≤1→C30RTod6TheActualPhysicalCofinalBandAndItsFiniteEndPricesUseTheSingleGivenOriginalCapAndErnstClock R N Qe D J₀ C B a L κ X phase G mark terminal δ):
    letI:=B.ch
    ∃tr:∀i:Ix,Labels i→ℝ×ℝ×ℝ,
      (∀i y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(Qe.a p,Qe.b p,Qe.ψ p)) atTop (𝓝 (tr i y))) ∧
      (let tre:∀i:Idx,Ang i→ℝ×ℝ×ℝ:=fun i=>i.casesOn (fun _=>0) tr
      (letI (v:Ix):ChartedSpace Ω (Labels v):=B.ch (some v); ∀i:Ix,0<κ i→
        (∀d₀>0,C30RTod6TheActualSharpPositiveEndHasItsUniformTwoPageHeightFromOnlyOneTrueRimTrace
          N Qe B i (κ i) C d₀ (max (a (some i)) (B.base (some i))) G tre) ∧
        C30RTod6TheActualSelectedPositiveEndHasTheSameRegisteredNativeAngularReaderForAllItsLateMeasuredRoots
          R (Σ j:Idx,Ang j) N Qe B i (D i) (phase i).action (phase i).ang (κ i))) ∧
      ∀δ:ℝ,0<δ→δ≤1→C30RTod6TheTrueCofinalPhysicalBandOfSharpFillingsUsesThisSpecifiedOriginalErnstTraceOnAllOfItsCapFields R N Qe D J₀ C B a L κ X phase G mark terminal δ tr:=by
  classical
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  obtain ⟨m₀,tr,_,_,_,lim,rest⟩:=bands 1 zero_lt_one le_rfl
  refine ⟨tr,lim,rest.1,?_⟩
  intro δ dp d1
  obtain ⟨m,t,ma,dom,pr,lim',rest'⟩:=bands δ dp d1
  have eqt:t=tr:=by
    funext i y
    exact tendsto_nhds_unique (lim' i y) (lim i y)
  subst t
  exact ⟨m,ma,dom,pr,lim',rest'⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_one_actual_original_Ernst_trace_and_its_same_marked_angular_germs_and_height_prices_work_for_all_positive_bands_together_before_any_parameter_approaches_zero
