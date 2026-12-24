import C30RTod6EveryActualCountedPositiveSharpEndComesWithItsWholeUniformHeightEstimateFromTheHeightsOnOneTrueTwoPageRim
import C30RTod6EveryOriginalCountedPositiveEndKeepsTheTrueSpacetimeFlightAndItsMaterialAngleOnTheActualSameNativeAngularRootOfEachLateFilling
import C30RTod5TheSamePhysicalCofinalSharpFillingsKeepTheirActualHeadClockPriceTogetherWithTheirOwnCanonicalCapData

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


/-- One choice of the original marked clock, all four cap types, and a single Ernst trace now gives both the installed cofinal family and the two independent finite-positive-end estimates on that very family. The chart compactness and separation used below are reconstructed from the actual section and collars. -/
theorem c30rTod6_the_same_fixed_original_cap_roster_generates_its_physical_cofinal_fillings_with_every_genuine_positive_end_height_and_material_clock_on_their_common_Ernst_trace
    [Fintype Ix](adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (D:∀i:Ix,PhysicalReferenceForOneOriginalMark R i)(old C:ActualGraphNativeLogClockCollars OrbitQ Idx)
    (e:∀i:Ix,OpenPartialHomeomorph OrbitQ (ℝ×Labels i))
    (U:∀i:Ix,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Labels i) old (some i))
    (J₀:∀i:Ix,ℝ→Labels i→M)
    (T:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (tRead:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (k:OpenPartialHomeomorph OrbitQ SpaceModel)(eAF:OpenPartialHomeomorph OrbitQ (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (B:C30RTod5ActualSharpFillingRimAtlas (Q:=OrbitQ) Labels)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(z:Ang none)
    (src:(B.log none).source=eAF.source)
    (written:∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2))
    (logs:∀i,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted)
    (rooms:∀i,(C.room i:Set OrbitQ)=(B.log i).source)
    (depth:∀i,C.depth i=fun q=>(B.log i q).1)
    (late:∀i,(U i).cut≤a (some i))
    (event:∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y)
    (germ:∀i (p:H.actualOutsideOpen),H.actualOrbitProjection p∈(B.log (some i)).source→
      a (some i)<(B.log (some i) (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val](U i).time.t)
    (strong:∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
      adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i))
    (pc:∀i,Continuous (fun z:ℝ×Labels i=>(D i).P.eval z.1 z.2))

    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    (timeFuture:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
       0<actualStationaryRealTangent (mfderiv STModel RModel T p v))
    (X:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles (Labels i))
    (G:letI:=B.ch;C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
    (inner:letI:=B.ch;letI (i:Ix):ChartedSpace Ω (Labels i):=B.ch (some i);∀i:Ix,∀s y,
      G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧ G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)
    (outer:letI:=B.ch;∀s y,G.Γ none s y=1 ∧ G.γ none s y=
      @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
      G.Yfield none s y=0 ∧ G.Wfield none s y=0)
    (outerSmooth:letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
      let Iₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
      let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
      ContMDiff Iₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) Iₙ ∞ lift.symm)
    (gap:∀q:OrbitQ,c30rOriginalF H (N.product (0,q)).val<1)
    (κ:Ix→ℝ)(kn:∀i,0≤κ i)
    (ne:N.electric=adm.electric)(nm:N.magnetic=adm.magnetic)(nt:N.twist=adm.twist)
    (phase:∀i:Ix,letI:ChartedSpace Ω (Labels i):=B.ch (some i);C30RTod5ActualCommonCapAngularPhase (X i))
    (owns:letI:=B.ch; letI (i:Ix):ChartedSpace Ω (Labels i):=B.ch (some i);
      ∀i,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Labels) N Qe i
        (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i)))
    (choice:letI:=B.ch; letI (i:Ix):ChartedSpace Ω (Labels i):=B.ch (some i);
      ∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N Qe R P i (D i) (e i)
        (U i).chart (J₀ i) (U i).time.t (a (some i)) (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i)))
    (mark:Bool×OrbitQ)(terminal:Σi:Idx,Ang i)(δ:ℝ)(dp:0<δ)(δ₁:δ≤1):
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
          c30rGSharpFromOriginal N Qe p₀ s (actualAxisRepack.symm (t,(extChartAt CutModel p₀) q.val))) :=by
  classical
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:Ix):ChartedSpace Ω (Labels i):=B.ch (some i)
  obtain ⟨m,tr,md,dom,pr,tlim,rows,filled⟩:=
    c30rTod5_the_same_actual_sharp_fillings_keep_their_original_clock_price_all_the_way_back_to_the_one_early_comparison_head R adm N Qe unit P D old C e U J₀ T Ts tRead k eAF r rp AF rad B a L z src written logs rooms depth late event germ strong pc qa qb qψ timeFuture X G inner outer outerSmooth gap κ kn mark terminal δ dp δ₁
  refine ⟨m,tr,md,dom,pr,tlim,?_,rows,filled⟩
  intro i ip
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  obtain ⟨y,hy⟩:=i.property
  have hc:IsCompact i.val:=hy ▸ ((parts.2.1 y).2.1)
  letI:CompactSpace ↥i.val:=isCompact_iff_compactSpace.mp hc
  have sep:Pairwise (Disjoint on (fun j=>(B.log j).source)):=by
    intro x w neq
    change Disjoint (B.log x).source (B.log w).source
    rw [←rooms x,←rooms w]
    exact C.separate x w neq
  let tre:∀i:Idx,Ang i→ℝ×ℝ×ℝ:=fun i=>i.casesOn (fun _=>0) tr
  constructor
  · exact c30rTod6_every_actual_positive_gravity_cap_in_the_original_counted_roster_has_its_own_closed_parameter_height_bound_from_only_the_true_two_page_rim_trace
      R adm N Qe (ne.trans qa) (nm.trans qb) (nt.trans qψ) P i (D i) (e i) (U i) (J₀ i) (a (some i)) (κ i) ip (late i) B
      (logs i).1 (logs i).2.symm (event i) C rooms depth (X i) (phase i) (choice i) G tre
      (fun y=>⟨(inner i 1 y).1,(inner i 1 y).2.1,(inner i 1 y).2.2.1⟩) (tlim i)
  · exact c30rTod6_every_registered_positive_gravity_end_of_the_actual_physical_cap_roster_gives_its_own_native_regular_page_and_genuine_material_time_observer_on_the_original_filling_root
      R (Σ j:Idx,Ang j) adm N Qe (ne.trans qa) (nm.trans qb) (nt.trans qψ) P i (D i) (e i) (U i) (J₀ i)
      (a (some i)) (κ i) ip (late i) B (logs i).1 (logs i).2.symm (event i) (strong i) sep gap (X i) (phase i) (choice i) (owns i)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_fixed_original_cap_roster_generates_its_physical_cofinal_fillings_with_every_genuine_positive_end_height_and_material_clock_on_their_common_Ernst_trace
