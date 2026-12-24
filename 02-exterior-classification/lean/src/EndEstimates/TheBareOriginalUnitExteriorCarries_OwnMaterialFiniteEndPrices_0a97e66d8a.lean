import C30RTod6TheSamePhysicalCofinalSharpFillingsCarryEveryOriginalPositiveEndHeightAndMarkedMaterialClockWithoutReplacingTheirErnstTraceOrInstalledTensors
import C30RSeatSpin.OriginalPhysicalTheBareActualUnitOldBookWithItsOwnTerminalTracesPaysPositiveMassAndTheCanonicalDeformationR3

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


def C30RTod6TheActualPhysicalCofinalBandAndItsFiniteEndPricesUseTheSingleGivenOriginalCapAndErnstClock [Fintype Ix]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (D:∀i:Ix,PhysicalReferenceForOneOriginalMark R i)(J₀:∀i:Ix,ℝ→Labels i→M)
    (C:ActualGraphNativeLogClockCollars OrbitQ Idx)(B:C30RTod5ActualSharpFillingRimAtlas (Q:=OrbitQ) Labels)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(κ:Ix→ℝ)
    (X:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles (Labels i))
    (phase:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5ActualCommonCapAngularPhase (X i))
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (mark:Bool×OrbitQ)(terminal:Σi:Idx,Ang i)(δ:ℝ):Prop:=
    letI := B.ch
    ∃ (m:Idx→ℝ)(tr:∀i:Ix,Labels i→ℝ×ℝ×ℝ),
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
end
end EMClassification.Tod4

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery Tod3.StationaryTransform Tod3.SpinClifford Tod3.SwitchedFlux
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def C30RTod6TheSameActualSolvedOldBookGeneratesEveryCofinalSharpBandBeforeSelectingAnyParameterRoot
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)  : Prop :=
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
      let I:=edgeComponents R.sectionSet
      let Y(i:I):=↥i.val
      let Idx:=Option I
      let Ang:=C30RTod5SharpRimAngle Y
      let Nov:=C30RTod5SharpRimVectorModel (I:=I)
      ∃ fin:Finite I,
      letI:Finite I:=fin
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old:ActualGraphNativeLogClockCollars Q Idx)
        (e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)
        (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
        (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)
        (κ:I→ℝ)(p₀:Bool×Q)(j₀:(Σ j:Idx,Ang j)),
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧ N.a=1 ∧
        (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
          adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
        ContMDiffOn STModel RModel ∞ T H.outside ∧
        (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
        (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
          0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
        0<r ∧ C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
        N.twist=adm.twist ∧ (∀q,N.A.inverseChart q=adm.A.inverseChart q) ∧
        (B.log none).source=eAF.source ∧ (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
        (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
        (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
        (∀i (p:H.actualOutsideOpen),H.actualOrbitProjection p∈(B.log (some i)).source→
          a (some i)<(B.log (some i) (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val](U i).time.t) ∧
        (∀i,(C.room i:Set Q)=(B.log i).source) ∧
        (∀i,C.depth i=fun q=>(B.log i q).1) ∧ (∀i,C.start i≤a i) ∧
        C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
        letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
        letI (i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
        ∃ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
          (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
        (∀i,0≤κ i ∧ (U i).cut≤a (some i)) ∧
        (∀i,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i
          (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X i)) ∧
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
          G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y) ∧
        (∀s y,G.Γ none s y=1 ∧ G.γ none s y=
          @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
          G.Yfield none s y=0 ∧ G.Wfield none s y=0) ∧
        (let Iₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
         let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
         ContMDiff Iₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) Iₙ ∞ lift.symm) ∧
        (letI:Fintype I:=Fintype.ofFinite I
         ∀ δ:ℝ,0<δ→δ≤1→C30RTod6TheActualPhysicalCofinalBandAndItsFiniteEndPricesUseTheSingleGivenOriginalCapAndErnstClock R N Qe D J₀ C B a L κ X phase G p₀ j₀ δ) ∧
        ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
          let K₀:=c30rTod5SameOriginalCut B.log h
          let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
          let b (n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
          let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
          (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
          (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧

          ∃(m:ℕ)(f:ℕ→Q→ℝ),
            (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
              N Qe B L (b (n+m)) (c (n+m)) κ G p₀ j₀ q₀ (f n)) ∧
            (∀n,f n q₀=0) ∧
            (∀L:Set Q,IsCompact L→∃A:ℝ,∀ᶠ n in atTop,∀q∈L,|f n q|≤A) ∧
            (∃r₀ H₀:ℝ,1<r₀ ∧ 0≤H₀ ∧
              ∀ᶠ n in atTop,∀q∈c30rTod5SameOriginalCut B.log (c (n+m)),q∈(B.log none).source→
                ‖k q‖∈Ioo r₀ (2*c30rTod5OriginalRatioScale true (c (n+m) none))→|f n q|≤H₀) ∧
            (∀i:I,∃s₀ B₀:ℝ,C.start (some i)<s₀ ∧
              ∀ᶠ n in atTop,∀q∈c30rTod5SameOriginalCut B.log (c (n+m)),q∈(B.log (some i)).source→
                s₀≤(B.log (some i) q).1→
                |f n q|≤(if κ i=0 then B₀+17*(Real.exp (-(B.log (some i) q).1))^(-(1/2:ℝ))
                  else B₀+5*(Real.exp (-s₀))^(1/2:ℝ))) ∧
            letI:=H.actualOrbitIsManifold
            ∃(sub:ℕ→ℕ)(w:Q→ℝ)(σ:Q→H.actualOutsideOpen),
              StrictMono sub ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
              ContMDiff CutModel STModel ∞ σ ∧
              (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
                Tendsto (fun n=>f (sub n) p) atTop (𝓝 (w p)) ∧
                c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w p)) ∧
              (∀p,
                let v:=c30rNativeHeight H w p
                let y:=c30rModelCenter H p
                let G:=c30rSourceMetric N p
                let z:=c30rHeightPoint v y
                let m:=(σ p).val
                let N₀:=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
                let n:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
                H.g m n n= -1 ∧
                (∀e:SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p v) y e)=0) ∧
                -H.g m n (H.T m)=N₀ ∧ 0<N₀) ∧
              ∃ K : RestMassActualOneGraphNativeADMBook H τ N w k,K.hasNativeWindows ∧
                (∀i,∀ε>0,∃d:ℝ,∀q∈(U i).chart.source,d<((U i).chart q).1→|K.N q|<ε) ∧
                0<N.sameADMMass ∧ Nonempty I ∧
                (∀q,0<K.N q ∧ K.N q<1) ∧
                ∀x∈H.outside,
                  let fₓ:=c30rOriginalF H x
                  let U₀:ℂ:=(1-knActualRawPhysicalMarkedErnst H N x)/2
                  fₓ<1 ∧ 0<U₀.re ∧ (∀l∈Icc (0:ℝ) 1,0<1-l*fₓ) ∧
                    ∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U₀)


/-- The positive families are registered to the same original marked clocks, Ernst fields, and solved unit-clock old graph. Joint continuity of the original angular motion and the bound on f come from that book, not from extra analytical assumptions. -/
theorem c30rTod6_the_solved_unit_old_book_generates_all_actual_cofinal_deformation_bands_and_both_positive_gravity_end_measurements_on_its_very_same_geometric_data
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod2TheSameSolvedUnitOldBookAlreadyOpensItsCanonicalDeformation H core z₀ τ) :
    C30RTod6TheSameActualSolvedOldBookGeneratesEveryCofinalSharpBandBeforeSelectingAnyParameterRoot H core z₀ τ:=by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,solved⟩:=book
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
  refine ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,?_,solved⟩
  intro δ dp d1
  obtain ⟨h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace,mass,inh,bound,deform⟩:=solved
  have pc (i:I):Continuous (fun v:ℝ×Y i=>(D i).P.eval v.1 v.2):=by
    rcases own i with plain|full|part
    · obtain ⟨up,T,u,V,n,model,_⟩:=plain
      letI:ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
      obtain ⟨_,_,_,_,_,_,_,_,ps,_,_,_,_,_⟩:=model
      exact ps.continuous
    · obtain ⟨_,_,_,_,packet⟩:=full
      obtain ⟨_,_,_,_,_,_,_,_,same,_⟩:=packet
      rw [←same]
      exact (phase i).smooth.continuous
    · obtain ⟨_,_,_,_,_,_,_,_,same,_⟩:=part
      rw [←same]
      exact (phase i).smooth.continuous
  have gap(q:Q):c30rOriginalF H (N.product (0,q)).val<1:=(deform _ (N.product (0,q)).property).1
  let p:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
  let ang:Ang none:=ULift.up (eAF p).2
  exact c30rTod6_the_same_fixed_original_cap_roster_generates_its_physical_cofinal_fillings_with_every_genuine_positive_end_height_and_material_clock_on_their_common_Ernst_trace R adm N Qe unit P D old C e U J₀ T tS tRead k eAF r rp AF rad B a L ang
    src rd logs rooms depth (fun i=>(kp i).2) zeroN innerGerm strong pc ae be te tf X G ins out polar gap κ (fun i=>(kp i).1) ne nb nt phase owns own p₀ j₀ δ dp d1

theorem c30rTod6_the_bare_physical_exterior_in_its_actual_ADM_unit_clock_carries_one_solved_old_book_and_every_registered_positive_cofinal_filling_with_its_real_material_end_prices
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod6TheSameActualSolvedOldBookGeneratesEveryCofinalSharpBandBeforeSelectingAnyParameterRoot H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ :=by
  obtain ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,old⟩:=
    c30rTod2_the_bare_original_exterior_in_its_actual_unit_clock_owns_one_completed_old_book_and_pays_its_real_positive_mass_and_the_canonical_deformation H core z₀ τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  let core':H'.OriginalMarkedCofinalCore:=core
  let z':H'.FarLabel:=z₀
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,c30rTod6_the_solved_unit_old_book_generates_all_actual_cofinal_deformation_bands_and_both_positive_gravity_end_measurements_on_its_very_same_geometric_data H' core' z' τ old⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_solved_unit_old_book_generates_all_actual_cofinal_deformation_bands_and_both_positive_gravity_end_measurements_on_its_very_same_geometric_data
#print axioms EMClassification.Tod4.c30rTod6_the_bare_physical_exterior_in_its_actual_ADM_unit_clock_carries_one_solved_old_book_and_every_registered_positive_cofinal_filling_with_its_real_material_end_prices
