import C30RPublishedAndActualSectionEndAcceptance
/- Additional check for the 2026-12-23 release. One elimination of the Gauss book.
   The two end estimates, the actual measured equality and the identifying
   alternative below use one and the same theta, B, Ef, Zf, G, w, mark, ... .
   Reuses and retypes excerpts of the user-supplied proofs. See combine.py. -/
namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Matrix MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.RestNewton Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.Recovery Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SpinEnd Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SwitchedFlux
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped ContDiff Topology Manifold NNReal ENNReal BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "SM" => SpaceModel
local notation "ST" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace ST M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SM S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
open Tod3.StationaryPrimitive

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def AuditJointGeometry
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}
    (N adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (old:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents R.sectionSet)))
    (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))
    (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (J₀:∀i:edgeComponents R.sectionSet,ℝ→↥i.val→M)
    (angle:∀i:edgeComponents R.sectionSet,↥i.val≃ₜActualEndUnitSphere)
    (eOld:OpenPartialHomeomorph (C30RBase H) SpaceModel)(o:C30RBase H)(r:ℝ)
    (u w No:C30RBase H→ℝ):Prop:=
    let Q:=C30RBase H
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    let Idx:=Option I
    let Ang:=C30RTod5SharpRimAngle Y
    let Nov:=C30RTod5SharpRimVectorModel (I:=I)
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃T:M→ℝ,ContMDiffOn STModel RModel ∞ T H.outside ∧ (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
    ∃(B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(κ:I→ℝ),
      (∀i:I,0≤κ i) ∧ (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI(i:I):ChartedSpace Ω (Ang (some i)):=B.ch (some i)
      letI(i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃(X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i)) (tr:∀i:I,Y i→ℝ×ℝ×ℝ),
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,C30RTod6OriginalZeroClockAndTraceAtOneRim H N Qe (U i).chart (J₀ i) (a (some i)) (tr i)) ∧
        (∀i:I,C30RTod6ActualRimLabelHasAllItsOneCycleFillers (Y i)) ∧
        (∀i:I,0<κ i→C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters H N Qe
            (B.ch (some i)) (B.log (some i)) (U i).chart (D i).P (phase i).action (phase i).ang (κ i) (a (some i)) w) ∧
         (∀i:I,κ i=0→C30RTod6BothActualOriginalClockRoofsAreMeasuredOnOneCountedChargedGaussian H N Qe R P i (D i)
             (U i).chart (J₀ i) (U i).charted (U i).low (a (some i)) u w) ∧
         (∀i:I,κ i=0→C30RTod6BothPhysicalLapsesTheActualChargedCylindricalMetricAndAllOriginalHorizontalFieldsOccupyTheSameTrueEnd H N Qe R i (D i)
             (U i).chart (J₀ i) (U i).charted (U i).low (a (some i)) (tr i) u w No) ∧
        letI : MeasurableSpace Q := borel Q
        letI : BorelSpace Q := ⟨rfl⟩
        letI : Nonempty Q := ⟨o⟩
        letI : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
        ∃fin:Finite I,
          letI : Finite I := fin
          letI : Fintype I := Fintype.ofFinite I
          let J:={i:I//0<κ i}
          let YPos(j:J):=Y j.val
          letI:Fintype J:=Fintype.ofFinite J
          let chPos(j:J):ChartedSpace Ω (YPos j):=B.ch (some j.val)
          let ePos(j:J):OpenPartialHomeomorph Q (ℝ×YPos j):=B.log (some j.val)
          let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
          let z:Q→M:=fun q=>(σ q).val
          let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
          let far:=N.A.toPhysicalChart
          let ra:=max N.cutRadius 0+1
          let eQ:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation ra
          let mQ:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation ra
          let c:=((eQ:ℂ)-Complex.I*(mQ:ℂ))/(N.sameADMMass:ℂ)
          ∃(θ:ℝ)(A:ActualSpatialMetricAtlas Q)(Ef Zf:RestActualSpatialDivergenceField A)
            (P':RestActualNativeSection A H.outside)(η:(m:M)→TVec m)
            (TF:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w YPos chPos ePos),
            Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase c ∧
            eQ=N.sameADMMass*Real.sqrt (Complex.normSq c)*Real.cos θ ∧ mQ=N.sameADMMass*Real.sqrt (Complex.normSq c)*Real.sin θ ∧
            P'.lift=z ∧ (∀p y,A.metric p y=P'.nativeForm met p y) ∧
            (∀q,met (z q) (η (z q)) (η (z q))= -1) ∧
            (∀q v,met (z q) (η (z q)) (mfderiv CutModel STModel z q v)=0) ∧
            (∀q,0< -met (z q) (η (z q)) (N.a⁻¹ • H.T (z q))) ∧
            let pair:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ
            let electric:MetricField M:=fun x=>(pair x).2
            let rotation:MetricField M:=fun x=>(pair x).1
            let shift:((m:M)→TVec m→L[ℝ]ℝ):=fun m=>met m (N.a⁻¹ • H.T m)
            (∀p y i,Ef.vector p y i=restMassActualNativeSectionPointSign H N.orientation (z∘(A.chart p).symm) y *
              restActualSpatialCyclicDensity (P'.nativeForm electric p y) i/actualHorizontalChartDensity (A.metric p) y) ∧
            Zf.vector=knActualPhysicalRaisedSectionCurvatureOnShift P' rotation shift ∧
             (∃(t Scal:Q→ℝ)(G:ActualUnreflectedPhysicalPairedGeometry t Scal Ef Zf)
                 (G₁:ActualHorizontalPairedFirstGeometry G)(F:ActualC30RMarkedSpinLift A),
                 (∀p,Scal p=actualNativeFullScalarCurvature (A.metric p) (A.chart p p)) ∧
                 (∀q,(G.S q).n= -met (z q) (η (z q)) (N.a⁻¹ • H.T (z q)) ∧
                         (G.S q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re) ∧
                 (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H N σ A θ q
                   (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
                 (∀p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (A.metric p y)) ∧
                 C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas A G) ∧
             (let β:=Real.sqrt (Complex.normSq c)
              let p:=knActualPhysicalOriginalRadialPotential H N
              let n:=c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w
              ∃d:ℝ,0≤d ∧ (∀q,p q^2-n q^2=d^2 ∧ 0<p q) ∧
               ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:I,True) ∧
                 ∃k':KNParameters,k'.mass=N.sameADMMass ∧ k'.outerRadius=N.sameADMMass+N.sameADMMass*d ∧
                   (k'.degenerate↔d=0) ∧ k'.electric*Real.cos θ=eQ ∧ k'.electric*Real.sin θ=mQ ∧
                   MatchesElectricKNAt H k' N.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
               ((¬(1-β^2-d^2≠0 ∨ 0<d)) →
                 ∃(k:ℕ)(_mark:Fin k≃I)(P:MPCenters k)(J:ChartDiffeo H.outside (MPregion P))(φ:ℝ),
                   (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P N.a⁻¹ φ J ∧ ExteriorClassificationConclusion H) ∧
               ExteriorClassificationConclusion H) ∧
            C30RTod6TheLiteralFiniteRosterHasOneOriginalAttachedGaussAtlasWithAllItsActualBoundaryData
              N Qe θ w YPos chPos ePos TF (fun j=>angle j.val) A η ∧
            (∀i:I,κ i=0→∃L:ActualTopologicalProductCollar Q (Y i),
              (∀q:Q,q∈L.U↔q∈(U i).chart.source ∧ L.lower<((U i).chart q).1) ∧
              EqOn (actualSpinRawOriginalCollarClock L) (fun q=>((U i).chart q).1) (L.U:Set Q) ∧
              (letI:ChartedSpace SM Q:=A.actualSamePhysicalChartedSpace
               ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock L) (L.U:Set Q)) ∧
              (∀F:ActualC30RMarkedSpinLift A,C30RTod2ActualFiveDiracSlabPrices A F Ef Zf L.U (actualSpinRawOriginalCollarClock L)) ∧
              C30RTod6EveryEscapingCurveGoesInfinitelyFarInItsOriginalGaussCylinderAndEveryFixedSlabHasBoundedVolume
                A L.U (actualSpinRawOriginalCollarClock L)) ∧
            ∃vInf SPre RPre APre:ℝ,1≤SPre ∧ SPre<RPre ∧ 0≤APre ∧
              C30RTod5TrueOriginalHarmonicNewtonRead N
                (fun y=>(N.a⁻¹)⁻¹*(N.product.symm (σ (eOld.symm y))).1-vInf) SPre RPre APre ∧
              C30RTod5OriginalOuterDataInItsGivenGaussChart N A o eOld Ef Zf r

def AuditJointEndData
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ):Prop:=
    let Q:=C30RBase H
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm N:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      let I:=edgeComponents R.sectionSet
      let Y (i:I):=↥i.val
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old C:ActualGraphNativeLogClockCollars Q (Option I))(e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)(k:OpenPartialHomeomorph Q SpaceModel)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)(base:Q)
        (w₁:Q→ℝ)(Ka:RestMassActualOneGraphNativeADMBook H τ N w₁ k)
        (w:Q→ℝ)(σ:Q→H.actualOutsideOpen)
        (n:ℕ)(mark:Fin n≃I)
        (W:∀i:I,ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (D i) C Ka.atlas)
        (eOld:OpenPartialHomeomorph Q SpaceModel)(o:Q)(pADM:NNReal),
        N.a=1 ∧ N.electric=Qe.a ∧ N.magnetic=Qe.b ∧ N.twist=Qe.ψ ∧
        0<N.sameADMMass ∧ (∀p,0<Ka.N p ∧ Ka.N p<1) ∧
        (∀x∈H.outside,c30rOriginalF H x<1) ∧
        ContMDiff CutModel RModel ∞ w₁ ∧ w₁ base=0 ∧
        (∀p,c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w₁ p)) ∧ Ka.hasNativeWindows ∧
        ContMDiff CutModel RModel ∞ w ∧ w base=0 ∧ ContMDiff CutModel STModel ∞ σ ∧
        (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
          c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H w p)) ∧
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧
        (∀i:I,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.depth (some i)=fun p=>((U i).chart p).1) ∧
        (∀i,∀ε>0,∃b:ℝ,∀p∈(C.room (some i):Set Q),b≤C.depth (some i) p→
          |c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w p|<ε) ∧
        C30RTod6TheUncutHeightKeepsItsOwnConvergentSequenceOfActualMarkedSharpFillings H N adm Qe R P D old e U J₀ eAF base w ∧
        C30RTod6TheseTwoNativeSectionsKeepTheirOneCommonOriginalRimRosterAndBothActualSolutionFamilies H N adm Qe R P D old e U J₀ eAF base w₁ w ∧
        adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧ N.twist=adm.twist ∧
        (∀p,N.A.inverseChart p=adm.A.inverseChart p) ∧ Nonempty (Fin n) ∧
        Pairwise (fun i j:Fin n=>Disjoint (W (mark i)).I.source (W (mark j)).I.source) ∧
        (let T:Option (Fin n)→ℕ→Set Q:=fun
          | none,j=>{q|q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
          | some i,j=>{q|q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
         ∀j,IsCompact (⋃i,T i j)ᶜ) ∧
        N.productRadius≤r ∧ N.cutRadius≤r ∧ 0<r ∧
        C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀p∈eAF.source,(eAF p).1=Real.log ‖k p‖ ∧ (eAF p).2.val=‖k p‖⁻¹ • k p) ∧
        eOld.target={y:SpaceModel|r<‖y‖} ∧ eOld.source=(C.room none:Set Q) ∧
        eOld.source={q:Q|q∈k.source ∧ r<‖k q‖} ∧
        (eOld:Q→SpaceModel)=(k:Q→SpaceModel) ∧ (eOld.symm:SpaceModel→Q)=(k.symm:SpaceModel→Q) ∧
        o∈eOld.source ∧ ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target ∧
        (∀y∈eOld.target,(N.product (0,eOld.symm y)).val=
          restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ y)) ∧
        pADM<1 ∧ LipschitzWith pADM (normOriginalRestHarmonicSpatialDisplacement N.u) ∧
        normOriginalRestHarmonicSpatialDisplacement N.u 0=0 ∧
        AuditJointGeometry H N adm Qe R P D old e U J₀
          (fun i=>(W i).angle.symm) eOld o r w₁ w Ka.N


theorem audit_one_elimination
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)
    (solved:C30RTod2SameGaussSpinLimitKeepsTheSharedPhysicalEndRosterAndBothNativeHeights_and_its_original_ADM_ernst_receipt H τ):
    ExteriorClassificationConclusion H ∧ AuditJointEndData H τ:=by
  classical
  let Q:=C30RBase H
  letI:ChartedSpace SM Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:MeasurableSpace Q:=borel Q
  letI:BorelSpace Q:=⟨rfl⟩
  letI:PreconnectedSpace Q:=
    ⟨kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model H⟩
  obtain ⟨Qe,adm,N,R,P,D,old,C,e,U,J₀,k,eAF,r,base,w₁,Ka,w,σ,n,mark,W,eOld,o,pADM,unit,qa,qb,qψ,
    mass,subunit,gap,ws₁,w₁₀,readOld,tag,ws,w₀,σs,graph,raw,phys,regs,trace,saved,shared,oe,ae,be,te,na,nm,ne,nb,nt,ni,
    non,sep,cof,pr,cr,rpos,AF,rad,round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig,gauss⟩:=solved
  letI:Nonempty Q:=⟨o⟩
  let σ₀:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
  have chartLaw(q:Q):c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q):=(graph q).2.2
  have σRead(q:Q):σ₀ q=N.product (w q,q):=rfl
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  have savedBook:=saved
  obtain ⟨fin,cp,Cbase,Bbase,Tbase,abase,Lbase,κbase,pbase,jbase,logsbase,roombase,depbase,outerSrc,outerRead,tsbase,tcbase,zbase,angbase,kpbase,dmbase,mcbase,Xbase,phbase,Gbase,trbase,owbase,ofbase,ntbase,fieldsbase,zGoodsbase,morebase⟩:=
    savedBook
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have shapes(i:I):IsCompact i.val ∧ IsPreconnected i.val ∧ Nonempty (Y i):=by
    obtain ⟨y,hy⟩:=i.property
    have p:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 y
    have cx:connectedComponent y=i.val:=hy
    exact ⟨cx ▸ p.2.1,cx ▸ p.2.2.1.isPreconnected,⟨⟨y,cx ▸ mem_connectedComponent⟩⟩⟩
  letI (i:I):CompactSpace (Y i):=isCompact_iff_compactSpace.mp (shapes i).1
  letI (i:I):PreconnectedSpace (Y i):=isPreconnected_iff_preconnectedSpace.mp (shapes i).2.1
  letI (i:I):Nonempty (Y i):=(shapes i).2.2
  have iRoom(i:I):(Cbase.room (some i):Set Q)=(U i).chart.source:=(roombase (some i)).trans (congrArg (fun j:OpenPartialHomeomorph Q (ℝ×Y i)=>j.source) (logsbase i).1)
  have iDepth(i:I):Cbase.depth (some i)=fun q=>((U i).chart q).1:=by rw [depbase (some i),(logsbase i).1]
  obtain ⟨T,tS,clock,Bκ,a,κ,kp,logs,X,phase,tr,own,clockMark,cycles,positive,extreme⟩:=
    c30rTod6_one_original_marked_roster_controls_each_positive_horizon_and_both_actual_maximal_graphs_in_each_single_charged_extreme_Gaussian
      H N adm Qe R P D old e U J₀ eAF base w₁ w qa qb qψ ae be te ⟨ws₁,readOld⟩ phys gap ws.continuous shared ⟨ws,chartLaw⟩
  let J:={i:I//0<κ i}
  let Jzero:={i:I//κ i=0}
  let Iu:=Option Jzero
  let YPos(j:J):=Y j.val
  let Ang:=C30RTod5SharpRimAngle (fun j:Jzero=>Y j.val)
  letI:Fintype J:=Fintype.ofFinite J
  letI:Fintype Jzero:=Fintype.ofFinite Jzero
  letI (j:J):T2Space (YPos j):=inferInstanceAs (T2Space (Y j.val))
  letI (j:J):CompactSpace (YPos j):=inferInstanceAs (CompactSpace (Y j.val))
  letI (j:J):Nonempty (YPos j):=inferInstanceAs (Nonempty (Y j.val))
  letI (j:J):PreconnectedSpace (YPos j):=inferInstanceAs (PreconnectedSpace (Y j.val))
  letI (j:Iu):CompactSpace (Ang j):=by
    cases j with
    | none => exact inferInstanceAs (CompactSpace (ULift ActualEndUnitSphere))
    | some i => exact inferInstanceAs (CompactSpace (Y i.val))
  let chPos(j:J):ChartedSpace Ω (YPos j):=Bκ.ch (some j.val)
  let ePos(j:J):OpenPartialHomeomorph Q (ℝ×YPos j):=Bκ.log (some j.val)
  have ePoseq (j:J):ePos j=(U j.val).chart:=(logs j.val).1
  have roomPos(j:J):(Cbase.room (some j.val):Set Q)=(ePos j).source:=
    (iRoom j.val).trans (congrArg (fun l:OpenPartialHomeomorph Q (ℝ×YPos j)=>l.source) (ePoseq j).symm)
  have depthPos(j:J):Cbase.depth (some j.val)=fun q=>(ePos j q).1:=by rw [iDepth j.val,ePoseq j]
  have sepPos:Pairwise (fun i j=>Disjoint (ePos i).source (ePos j).source):=by
    intro i j ne
    rw [←roomPos i,←roomPos j]
    exact Cbase.separate (some i.val) (some j.val) (fun eq=>ne (Subtype.ext (Option.some.inj eq)))
  obtain ⟨θ,θphase,qE,qM,A,B,orientedTwo,Ef,Zf,G,G₁,F,mv,vl,view,tg,source,outerDepth,gr,scalar,cc,ci,ct,sc,sympos,
    coframe,frame,slots,dc,wc,hand,reg,cti,ss,sec,nu,ort,hp,np,book,signs,signsq,writes,P',lift,form,
    orient,ef,zf⟩:=gauss
  obtain ⟨TF⟩:=
    c30rTod2_the_actual_positive_finite_roster_installs_its_whole_physical_angular_cover_before_the_single_attachment
      N Qe θ w YPos chPos ePos (fun j=>(U j.val).chart) (fun j=>(D j.val).P) (fun j=>(phase j.val).action)
      (fun j=>(phase j.val).ang) (fun j=>κ j.val) (fun j=>a (some j.val)) sepPos (fun j=>positive j.val j.property)
  have AFsource:eAF.source={q:Q|q∈k.source ∧ r<‖k q‖}:=by
    obtain ⟨_,_,_,_,_,s,_,_,_⟩:=AF
    exact s
  have oldSrc:eOld.source=(Cbase.room none:Set Q):=by
    rw [roombase none,outerSrc]
    exact es.trans AFsource.symm
  obtain ⟨AFCol,afshape,afraw,afs,afnative,⟨r₁,r₁p,afback⟩,_⟩:=
    c30rTod5_the_original_harmonic_log_collar_has_its_own_literal_unshifted_native_clock_and_the_same_cofinal_Gauss_harmonic_inverse
      Cbase none (Bbase.log none) (Bbase.base none) (Bbase.target none) (roombase none) (depbase none) eAF outerSrc outerRead
      k eOld r rpos oldSrc round lit (fun q h=>(rad q h).1) kf B o view ci
  have afPrice (F':ActualC30RMarkedSpinLift B):
      C30RTod2ActualFiveDiracSlabPrices B F' Ef Zf AFCol.U (actualSpinRawOriginalCollarClock AFCol):=by
    exact (c30rTod2_the_given_original_native_Gauss_and_Spin_book_of_the_same_uncut_graph_pays_its_five_measured_outer_Dirac_estimates
      N Qe unit mass qa qb qψ k eAF r AF eOld back round pr zero w gap B F' o θ G G₁.K view AFCol.U AFCol.U.isOpen
      (fun q h=>oldSrc.symm ▸ (afshape q |>.mp h).1)
      (actualSpinRawOriginalCollarClock AFCol)
      (fun q h=>by
        have qC:(q∈(Cbase.room none:Set Q)):=(afshape q |>.mp h).1
        have aQ:q∈eAF.source:=(roombase none).trans outerSrc ▸ qC
        rw [afraw h,congrFun (depbase none) q,congrArg Prod.fst (outerRead q),(rad q aQ).1,congrFun lit q])
      ws chartLaw ss sec (fun q=>(slots q).2.1) book kf kb cc ci
      (fun q z h=>(sympos q z h).1) (fun q z h=>(sympos q z h).2)).2
  let bottom (i:Iu):Option I:=match i with | none=>none | some j=>some j.val
  have extremeCols(j:Jzero):∃A:ActualTopologicalProductCollar Q (Y j.val),
      (∀q:Q,q∈A.U↔q∈(Cbase.room (some j.val):Set Q) ∧ A.lower<Cbase.depth (some j.val) q) ∧
      EqOn (actualSpinRawOriginalCollarClock A) (Cbase.depth (some j.val)) (A.U:Set Q) ∧
      (letI:ChartedSpace SM Q:=B.actualSamePhysicalChartedSpace
       ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock A) (A.U:Set Q)) ∧
      ∀F':ActualC30RMarkedSpinLift B,C30RTod2ActualFiveDiracSlabPrices B F' Ef Zf A.U (actualSpinRawOriginalCollarClock A):=by
    let i:=j.val
    obtain ⟨head,geometry,_,roof⟩:=extreme i j.property
    have limAdm(y:Y i):Tendsto (fun s:ℝ=>let x:=J₀ i s y;(adm.electric x,adm.magnetic x,adm.twist x))
        atTop (𝓝 (tr i y)):=by simpa only [ae,be,te] using (clockMark i).2 y
    letI:ChartedSpace Ω (Y i):=(U i).charted
    have kept:C30RTod6TheSameUncutMeasuredRoofCarriesTheFullChargedGaussianOfItsOwnOriginalCountedEnd H N adm Qe R P i
        (D i) (J₀ i) (U i).charted (U i).chart (U i).low (a (some i)) w:=
      ⟨cycles i,tr i,limAdm,a (some i),le_rfl,head,geometry,(clockMark i).1,roof⟩
    obtain ⟨A,shape,reader,pay⟩:=
      c30rTod6_the_actual_charged_cylinder_of_the_same_uncut_section_keeps_its_original_smooth_log_clock_and_its_five_Dirac_prices_for_every_spin_lift
        N adm Qe R P i (D i) (J₀ i) (U i).charted (U i).chart (U i).low (a (some i)) w ws σ₀ ss σRead
        T clock tS kept Cbase (some i) (iRoom i) (iDepth i) (U i).target (U i).smooth.1 (U i).smooth.2
    have eL(p:Q)(y:SM)(j:Ix3):Ef.vector p y j=
      restMassActualNativeSectionPointSign H N.orientation (P'.lift∘(B.chart p).symm) y*
      restActualSpatialCyclicDensity (P'.nativeForm (fun m=>(knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ₀ θ m).2) p y) j/
        actualHorizontalChartDensity (B.metric p) y:=by
      rw [lift]
      exact ef p y j
    have matrix(p:Q)(y:SM)(hy:y∈(B.chart p).target):(B.metric p y).transpose=B.metric p y:=
      Matrix.ext (fun j k=>(sympos p y hy).1 k j)
    have result:=pay θ B P' Ef Zf lift gr matrix (fun p y hy=>(sympos p y hy).2) eL zf cc ci
    exact ⟨A,shape,(fun q h=>reader q h),result.1,result.2⟩
  -- Fix the actual AF witness itself before selecting the dependent array.
  let Cu (i:Iu):ActualTopologicalProductCollar Q (Ang i) :=
    match i with
    | none => AFCol
    | some j => (extremeCols j).choose
  have cPay(i:Iu):
      (∀q:Q,q∈(Cu i).U↔q∈(Cbase.room (bottom i):Set Q) ∧ (Cu i).lower<Cbase.depth (bottom i) q) ∧
      EqOn (actualSpinRawOriginalCollarClock (Cu i)) (Cbase.depth (bottom i)) ((Cu i).U:Set Q) ∧
      (letI:ChartedSpace SM Q:=B.actualSamePhysicalChartedSpace
       ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (Cu i)) ((Cu i).U:Set Q)) ∧
      ∀F':ActualC30RMarkedSpinLift B,C30RTod2ActualFiveDiracSlabPrices B F' Ef Zf (Cu i).U (actualSpinRawOriginalCollarClock (Cu i)):=by
    cases i with
    | none => exact ⟨afshape,afraw,afs,afPrice⟩
    | some j => exact (extremeCols j).choose_spec
  let f:Iu⊕J→Option I:=Sum.elim bottom (fun j=>some j.val)
  have fs:Surjective f:=by
    intro i
    cases i with
    | none => exact ⟨.inl none,rfl⟩
    | some i =>
      by_cases h:0<κ i
      · exact ⟨.inr ⟨i,h⟩,rfl⟩
      · exact ⟨.inl (some ⟨i,le_antisymm (le_of_not_gt h) (kp i)⟩),rfl⟩
  have leftInj:Injective bottom:=by
    intro i j h
    cases i <;> cases j <;> first | rfl | contradiction | exact congrArg some (Subtype.ext (Option.some.inj h))
  have fi:Injective f:=by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (leftInj h)
      | inr j =>
        cases i with
        | none =>
          change (none:Option I)=some j.val at h
          cases h
        | some i =>
          have eq:i.val=j.val:=Option.some.inj h
          have zx:κ j.val=0:=eq ▸ i.property
          exact False.elim ((ne_of_gt j.property) zx)
    | inr i =>
      cases j with
      | inr j => exact congrArg Sum.inr (Subtype.ext (Option.some.inj h))
      | inl j =>
        cases j with
        | none =>
          change some i.val=(none:Option I) at h
          cases h
        | some j =>
          have eq:i.val=j.val:=Option.some.inj h
          have zx:κ i.val=0:=eq.symm ▸ j.property
          exact False.elim ((ne_of_gt i.property) zx)
  let Cfull:=c30rTod2TheSameRegularAugmentedRimCollars (Q:=Q) Ang YPos Cu TF.W
  let depths:Iu⊕J→ℝ:=Sum.elim (fun i=>max (Cu i).lower 0+1) (fun j=>(TF.W j).lower+1)
  have sub(i:Iu⊕J):((Cfull i).U:Set Q)⊆(Cbase.room (f i):Set Q):=by
    cases i with
    | inl i => exact fun q h=>((cPay i).1 q |>.mp h).1
    | inr j =>
      change ((TF.W j).U:Set Q)⊆(Cbase.room (some j.val):Set Q)
      rw [roomPos j]
      exact TF.Woriginal j
  have allSep:Pairwise (fun i j=>Disjoint ((Cfull i).U:Set Q) ((Cfull j).U:Set Q)):=by
    intro i j ne
    exact (Cbase.separate (f i) (f j) (fun h=>ne (fi h))).mono (sub i) (sub j)
  have far(i:Iu⊕J):
      ∃h:ℝ,(Cbase.above (f i) h:Set Q)⊆actualSpinTrueOpenTailAbovePhysicalHeight (Cfull i) (depths i):=by
    cases i with
    | inl i =>
      refine ⟨depths (.inl i),?_⟩
      intro q hq
      have d₀:(Cu i).lower<depths (.inl i):=(le_max_left _ _).trans_lt (lt_add_one _)
      have ht:q∈(Cu i).U:=((cPay i).1 q).mpr ⟨hq.1,d₀.trans hq.2⟩
      apply (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (Cu i) (depths (.inl i)) q).mpr
      refine ⟨ht,?_⟩
      rw [←actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate (Cu i) q ht,(cPay i).2.1 ht]
      exact hq.2
    | inr j =>
      obtain ⟨s,hs,inside⟩:=TF.cofinal j (depths (.inr j)) (lt_add_one _)
      have whole(d:ℝ)(y:YPos j)(h:Bκ.base (some j.val)<d):(d,y)∈(ePos j).target:=by
        change (d,y)∈(Bκ.log (some j.val)).target
        rw [Bκ.target (some j.val)]
        exact ⟨h,mem_univ _⟩
      have small(h:ℝ):∃K:Set Q,IsCompact K ∧ {q:Q|q∈(ePos j).source ∧ (ePos j q).1≤h}⊆K:=by
        obtain ⟨K,Kc,Kin⟩:=c30rTod2_a_bounded_original_logarithmic_depth_has_one_compact_container Cbase (some j.val) h
        refine ⟨K,Kc,?_⟩
        intro q hq
        exact Kin ⟨(roomPos j).symm ▸ hq.1,(congrFun (depthPos j) q).symm ▸ hq.2⟩
      obtain ⟨z,hz⟩:=c30rTod2_the_same_cofinal_topological_collar_covers_every_sufficiently_deep_original_logarithmic_mark
        (ePos j) (TF.logCollar j) (TF.logSource j) (Bκ.base (some j.val)) whole small s hs
      refine ⟨z,?_⟩
      intro q hq
      have hq':q∈(Cbase.room (some j.val):Set Q) ∧ z<Cbase.depth (some j.val) q:=hq
      exact inside (hz q (roomPos j ▸ hq'.1) (congrFun (depthPos j) q ▸ hq'.2))
  have core:=c30rTod2_the_whole_true_recut_has_compact_original_complement_from_its_same_logarithmic_roster
    Cbase f fs Cfull depths far
  have aMan(j:J):letI:=chPos j;IsManifold PC ∞ (YPos j):=by
    have get:∀χ:ChartedSpace Ω (YPos j),χ=(U j.val).charted→letI:=χ;IsManifold PC ∞ (YPos j):=by
      rintro χ rfl
      exact (U j.val).manifold
    exact get (chPos j) (logs j.val).2
  letI : ∀j,ChartedSpace Ω (YPos j):=chPos
  letI (j:J):IsManifold PC ∞ (YPos j):=aMan j
  have aF(j:J)(y:YPos j):ContMDiffOn PC PC ∞ (chartAt Ω y) (chartAt Ω y).source:=
    contMDiffOn_chart (I:=PC) (n:=∞) (x:=y)
  have aB(j:J)(y:YPos j):ContMDiffOn PC PC ∞ (chartAt Ω y).symm (chartAt Ω y).target:=
    contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=y)
  obtain ⟨tailSpin⟩:=frame
  obtain ⟨η,ηread,uη,oη,_ηq,pη⟩:=
    c30rTod2_both_original_Dirac_branches_read_the_same_physical_zero_graph_normal_in_the_ambient_tensor N Qe unit qa qb qψ w gap ws chartLaw
  let j₀:I:=mark (Classical.choice non)
  let y₀:Y j₀:=Classical.choice inferInstance
  let depth(n:ℕ):ℝ:=(U j₀).low+(n:ℝ)+1
  let qₙ(n:ℕ):Q:=(U j₀).chart.symm (depth n,y₀)
  have target(n:ℕ):(depth n,y₀)∈(U j₀).chart.target:=by
    rw [(U j₀).target]
    refine ⟨?_,mem_univ _⟩
    have h:0≤(n:ℝ):=Nat.cast_nonneg n
    change (U j₀).low<(U j₀).low+(n:ℝ)+1
    linarith only [h]
  have slow:Tendsto (fun n=>(G.S (qₙ n)).n) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨b,bound⟩:=trace j₀ ε ep
    obtain ⟨n₀,h₀⟩:=exists_nat_ge (b-(U j₀).low)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hC:qₙ n∈(C.room (some j₀):Set Q):=(regs j₀).1.symm ▸ (U j₀).chart.map_target (target n)
    have hq:C.depth (some j₀) (qₙ n)=depth n:=by
      rw [(regs j₀).2]
      exact congrArg Prod.fst ((U j₀).chart.right_inv (target n))
    have hn₁:(n₀:ℝ)≤n:=Nat.cast_le.mpr hn
    have bz:b≤depth n:=by dsimp only [depth];linarith only [h₀,hn₁]
    have price:=bound (qₙ n) hC (hq.symm ▸ bz)
    rw [Real.dist_eq,sub_zero,(slots (qₙ n)).2.1]
    exact price
  have eHand(q:Q):restMassActualNativeSectionPointSign H N.orientation (P'.lift∘(B.chart q).symm) (B.chart q q)=G.sigma q:=
    (orient q _).symm.trans (signs q)
  have erRead(q:Q)(i:Ix3):
      Ef.vector q (B.chart q q) i=G.sigma q*
      restActualSpatialCyclicDensity (P'.nativeForm (fun m=>(knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ₀ θ m).2) q (B.chart q q)) i/
        actualHorizontalChartDensity (B.metric q) (B.chart q q):=by
    rw [lift] at eHand
    simpa only [eHand q] using ef q (B.chart q q) i
  have lap(q:Q):(G.S q).n= -(knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ₀ (σ₀ q).val)
        (η (σ₀ q).val) (N.a⁻¹ • H.T (σ₀ q).val):=by rw [ηread q];exact (slots q).2.1
  have outer:=c30rTod5_the_given_actual_Gauss_fields_on_the_same_uncut_graph_keep_its_full_Newton_and_its_four_outerdata_rows_in_their_literal_original_harmonic_restriction
    N Qe unit mass qa qb qψ k eAF r AF eOld back round pr zero w gap B o θ G G₁.K view
    ws chartLaw ss sec (fun q=>(slots q).2.1) book kf kb cc ci (fun q y hy=>(sympos q y hy).1) (fun q y hy=>(sympos q y hy).2)
  have outerCopy:=outer
  obtain ⟨vInf,SPre,RPre,APre,_,_,Ap,newton,_⟩:=outerCopy
  obtain ⟨defect,_,bound,improved⟩:=
    c30rTod2_the_same_actual_finite_attachment_and_all_its_remaining_original_logarithmic_ends_pay_the_full_measured_dirac_equality
      N Qe unit qa qb qψ mass θ w gap YPos Ang chPos ePos TF (fun j=>(W j.val).angle.symm)
      (fun j=>cycles j.val) Cu depths (fun _=>lt_add_one _) (fun _=>(le_max_left _ _).trans_lt (lt_add_one _))
      (fun _=>(le_max_right _ _).trans (le_of_lt (lt_add_one _))) allSep core
      B orientedTwo P' F o tailSpin G G₁ (fun q y hy=>(sympos q y hy).1) (fun q y hy=>(sympos q y hy).2)
      coframe sc cti signs signsq wc dc (fun q=>(slots q).1) none r₁ afnative afback
      (fun i=>(cPay i).2.2.1) (fun F' i=>(cPay i).2.2.2 F')
      eOld view round pr zero vInf SPre (2*RPre) APre Ap 4 η aF aB sec ss lift (fun q y _=>form q y)
      book cc ci uη oη pη lap ⟨qₙ,slow⟩ erRead zf kf kb newton.2.1 newton.1 newton.2.2.1
  have pot(q:Q):(G.S q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ₀ q).re:=by
    have real:=kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H N σ₀ sec mass
    exact (slots q).1.trans (congrFun real.1 q).symm
  have attachment:=c30rTod2_the_same_original_positive_finite_roster_and_gauss_book_produce_one_actual_attached_metric_atlas_and_its_own_measured_signed_cutoff
    N Qe unit qa qb qψ θ w gap YPos chPos ePos TF (fun j=>(W j.val).angle.symm) (fun j=>cycles j.val) B orientedTwo P' F o tailSpin G G₁
      (fun q y hy=>(sympos q y hy).1) (fun q y hy=>(sympos q y hy).2) coframe sc signs signsq aF aB sec ss lift (fun q y _=>form q y) cc ci
  have faces:=c30rTod6_every_positive_label_of_this_one_attached_original_Gauss_atlas_keeps_its_actual_sphere_its_reflections_its_zero_lapse_and_its_true_normal_and_tangent_fields
     N Qe θ w YPos chPos ePos TF (fun j=>(W j.val).angle.symm) B attachment unit qa qb qψ gap η G.S sec ss uη oη (fun q=>⟨lap q,pot q,pη q⟩)
  have measured : C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas B G :=
    ⟨defect,bound,improved⟩
  obtain ⟨d,d0,commonGap,kn,mp,done⟩:=
    c30rTod5_the_same_already_measured_positive_Gauss_Dirac_equality_and_the_literal_old_roster_recognize_both_original_physical_models_without_reselecting_a_chart_or_a_section
      N Qe unit qa qb qψ k eOld r rpos round lit es zero R n non mark D C w₁ w Ka tag mass subunit W sep cof
      pADM pP pLip gap B o θ G G₁ view measured ws₁ ws (fun q=>(graph q).2.2)
      hand reg θphase cc ci kb gr (fun q=>(slots q).1) (fun q=>(slots q).2.1) cti trace
  refine ⟨done,?_⟩
  refine ⟨Qe,adm,N,R,P,D,old,C,e,U,J₀,k,eAF,r,base,w₁,Ka,w,σ,n,mark,W,eOld,o,pADM,unit,qa,qb,qψ,
    mass,subunit,gap,ws₁,w₁₀,readOld,tag,ws,w₀,σs,graph,raw,phys,regs,trace,saved,shared,oe,ae,be,te,na,nm,ne,nb,nt,ni,
    non,sep,cof,pr,cr,rpos,AF,rad,round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig,?_⟩
  refine ⟨T,tS,clock,Bκ,a,κ,kp,logs,X,phase,tr,own,clockMark,cycles,positive,extreme,?_,?_⟩
  · intro i zi
    have limAdm(y:Y i):Tendsto (fun t:ℝ=>let x:=J₀ i t y;(adm.electric x,adm.magnetic x,adm.twist x)) atTop (𝓝 (tr i y)):=by
      simpa only [ae,be,te] using (clockMark i).2 y
    have ss₁:ContMDiff CutModel STModel ∞ (restMassActualOriginalGraphSection H τ N w₁):=
      contMDiff_subtype_val.comp (N.productSmooth.comp (ws₁.prodMk contMDiff_id))
    exact c30rTod6_the_same_charged_measurement_on_the_two_original_graphs_carries_their_lapses_the_Gauss_cylinder_and_every_spatial_jet_of_the_final_pulled_back_fields
      adm N Qe ae be te R P i (D i) (U i).charted (U i).manifold (U i).chart (J₀ i) (tr i) (a (some i)) (cycles i) limAdm gap unit qa qb qψ
      Ka tag (fun q=>(subunit q).1) (U i).low (U i).target ⟨ws₁,ss₁⟩ ⟨ws,chartLaw⟩ (extreme i zi)
  · refine ⟨fin,θ,B,Ef,Zf,P',η,TF,θphase,qE,qM,lift,form,uη,oη,pη,ef,zf,?_,?_,faces,?_,outer⟩
    · exact ⟨_,_,G,G₁,F,scalar,fun q=>⟨lap q,pot q⟩,book,coframe,measured⟩
    · refine ⟨d,d0,commonGap,?_,?_,done⟩
      · intro hd
        obtain ⟨⟨v,_,one⟩,matchedModel⟩:=kn hd
        refine ⟨⟨mark v,trivial,?_⟩,matchedModel⟩
        intro i _
        exact (mark.apply_symm_apply i).symm.trans (congrArg mark (one (mark.symm i) trivial))
      · intro hd
        obtain ⟨cent,iso,angle,price⟩:=mp hd
        exact ⟨n,mark,cent,iso,angle,price⟩
    intro i zi
    obtain ⟨L,shape,reader,sm,pay⟩:=extremeCols ⟨i,zi⟩
    refine ⟨L,?_,?_,sm,pay,?_⟩
    · intro q;simpa only [iRoom i,iDepth i] using shape q
    · intro q hq;simpa only [iDepth i] using reader hq
    · exact c30rTod6_the_actual_smooth_logarithmic_depth_on_the_selected_uncut_Gauss_end_has_infinite_escape_length_and_every_fixed_width_slab_has_bounded_volume
        B F Ef Zf L.U L.U.isOpen (actualSpinRawOriginalCollarClock L) sm (pay F)

theorem audit_joint_from_original
    (H:ClassificationInput (M:=M) (S:=S))(closedAF:H.HasOneOriginalClosedPhysicalAFDecomposition)(τ:ℝ) :
    ExteriorClassificationConclusion H ∧
    ∃(z₀:H.FarLabel)(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      AuditJointEndData H' τ:=by
  obtain ⟨z₀,Qe,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,book⟩:=
    c30rTod2_the_original_closed_AF_exterior_owns_its_Gauss_Spin_limit_and_the_literal_roster_of_its_two_solved_sections_and_its_original_ADM_ernst_receipt H closedAF τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  obtain ⟨classified,joint⟩:=audit_one_elimination H' τ book
  have recovered:=c30rTod5_the_actual_complete_exterior_classification_in_its_positive_ADM_clock_returns_to_the_same_original_spacetime_with_the_same_mass_charges_and_end_count
     H D.a⁻¹ (inv_pos.mpr D.a0) classified
  exact ⟨recovered,z₀,Qe,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,joint⟩

#print axioms audit_one_elimination
#print axioms audit_joint_from_original
#check audit_joint_from_original
end
end EMClassification.Tod4
