import C30RTod6TheTwoOriginalLapsesTheActualChargedGaussCylinderAndTheFullHorizontalFieldsShareTheirOnePhysicalEndMeasurement
import C30RTod6TheActualUncutCylindricalDepthHasInfiniteEscapeLengthAndItsEveryFixedWidthSlabHasBoundedVolume
import C30RTod6OneOriginalAttachedFiniteBoundaryHasItsMeasuredSphereReflectionLapseAndAllSevenFieldDirectionsOnTheVerySameAtlas
import C30RTod6TheOneTrueDeepLogarithmicDiracCollarOfTheSameExtremeGaussianReceivesItsSmoothHeightAndAllFivePhysicalPricesBeforeAnySpinChoice
import C30RTod5TheSameGivenGaussSpinFieldsAndLiteralHarmonicRestrictionCarryTheCompleteOriginalOuterData
import C30RSeatSpin.OriginalPhysicalTheSameGaussSpinLimitRetainsItsWholeSharedPhysicalEndRosterAndBothNativeHeightsR2

/-! All boundaries of the original horizontal section, including the true old
and final lapses, are evaluated on one actual exterior, one phase and one
physical Gauss metric, using one counted family for both gravity branches. -/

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


def C30RTod6AllMeasuredBoundaryRegimesLiveOnOneAndTheSameOriginalGaussSectionAndOneRimRoster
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

def C30RTod6TheActualExteriorPossessesEveryOriginalHorizontalEndEstimateAtOnce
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
        C30RTod6AllMeasuredBoundaryRegimesLiveOnOneAndTheSameOriginalGaussSectionAndOneRimRoster H N adm Qe R P D old e U J₀
          (fun i=>(W i).angle.symm) eOld o r w₁ w Ka.N

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem c30rTod6_the_same_actual_uncut_gauss_section_and_original_roster_pay_every_finite_face_signed_boundary_row_every_charged_cylinder_and_the_complete_harmonic_outer_data
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)
    (solved:C30RTod2SameGaussSpinLimitKeepsTheSharedPhysicalEndRosterAndBothNativeHeights_and_its_original_ADM_ernst_receipt H τ):
    C30RTod6TheActualExteriorPossessesEveryOriginalHorizontalEndEstimateAtOnce H τ:=by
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
  have σRead(q:Q):σ₀ q=N.product (w q,q):=rfl
  have chartLaw(q:Q):c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q):=(graph q).2.2
  refine ⟨Qe,adm,N,R,P,D,old,C,e,U,J₀,k,eAF,r,base,w₁,Ka,w,σ,n,mark,W,eOld,o,pADM,unit,qa,qb,qψ,
    mass,subunit,gap,ws₁,w₁₀,readOld,tag,ws,w₀,σs,graph,raw,phys,regs,trace,saved,shared,oe,ae,be,te,na,nm,ne,nb,nt,ni,non,sep,cof,pr,cr,rpos,AF,rad,
    round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig,?_⟩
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
  letI:Fintype J:=Fintype.ofFinite J
  letI:Fintype Jzero:=Fintype.ofFinite Jzero
  letI (j:J):T2Space (YPos j):=inferInstanceAs (T2Space (Y j.val))
  letI (j:J):CompactSpace (YPos j):=inferInstanceAs (CompactSpace (Y j.val))
  letI (j:J):Nonempty (YPos j):=inferInstanceAs (Nonempty (Y j.val))
  letI (j:J):PreconnectedSpace (YPos j):=inferInstanceAs (PreconnectedSpace (Y j.val))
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
  have lap(q:Q):(G.S q).n= -(knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ₀ (σ₀ q).val)
        (η (σ₀ q).val) (N.a⁻¹ • H.T (σ₀ q).val):=by rw [ηread q];exact (slots q).2.1
  have outer:=c30rTod5_the_given_actual_Gauss_fields_on_the_same_uncut_graph_keep_its_full_Newton_and_its_four_outerdata_rows_in_their_literal_original_harmonic_restriction
    N Qe unit mass qa qb qψ k eAF r AF eOld back round pr zero w gap B o θ G G₁.K view
    ws chartLaw ss sec (fun q=>(slots q).2.1) book kf kb cc ci (fun q y hy=>(sympos q y hy).1) (fun q y hy=>(sympos q y hy).2)
  have pot(q:Q):(G.S q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ₀ q).re:=by
    have real:=kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H N σ₀ sec mass
    exact (slots q).1.trans (congrFun real.1 q).symm
  have attachment:=c30rTod2_the_same_original_positive_finite_roster_and_gauss_book_produce_one_actual_attached_metric_atlas_and_its_own_measured_signed_cutoff
    N Qe unit qa qb qψ θ w gap YPos chPos ePos TF (fun j=>(W j.val).angle.symm) (fun j=>cycles j.val) B orientedTwo P' F o tailSpin G G₁
      (fun q y hy=>(sympos q y hy).1) (fun q y hy=>(sympos q y hy).2) coframe sc signs signsq aF aB sec ss lift (fun q y _=>form q y) cc ci
  have faces:=c30rTod6_every_positive_label_of_this_one_attached_original_Gauss_atlas_keeps_its_actual_sphere_its_reflections_its_zero_lapse_and_its_true_normal_and_tangent_fields
     N Qe θ w YPos chPos ePos TF (fun j=>(W j.val).angle.symm) B attachment unit qa qb qψ gap η G.S sec ss uη oη (fun q=>⟨lap q,pot q,pη q⟩)
  refine ⟨T,tS,clock,Bκ,a,κ,kp,logs,X,phase,tr,own,clockMark,cycles,positive,extreme,?_,?_⟩
  · intro i zi
    have limAdm(y:Y i):Tendsto (fun t:ℝ=>let x:=J₀ i t y;(adm.electric x,adm.magnetic x,adm.twist x)) atTop (𝓝 (tr i y)):=by
      simpa only [ae,be,te] using (clockMark i).2 y
    have ss₁:ContMDiff CutModel STModel ∞ (restMassActualOriginalGraphSection H τ N w₁):=
      contMDiff_subtype_val.comp (N.productSmooth.comp (ws₁.prodMk contMDiff_id))
    exact c30rTod6_the_same_charged_measurement_on_the_two_original_graphs_carries_their_lapses_the_Gauss_cylinder_and_every_spatial_jet_of_the_final_pulled_back_fields
      adm N Qe ae be te R P i (D i) (U i).charted (U i).manifold (U i).chart (J₀ i) (tr i) (a (some i)) (cycles i) limAdm gap unit qa qb qψ
      Ka tag (fun q=>(subunit q).1) (U i).low (U i).target ⟨ws₁,ss₁⟩ ⟨ws,chartLaw⟩ (extreme i zi)
  · refine ⟨fin,θ,B,Ef,Zf,P',η,TF,θphase,qE,qM,lift,form,uη,oη,pη,ef,zf,faces,?_,outer⟩
    intro i zi
    obtain ⟨L,shape,reader,sm,pay⟩:=extremeCols ⟨i,zi⟩
    refine ⟨L,?_,?_,sm,pay,?_⟩
    · intro q;simpa only [iRoom i,iDepth i] using shape q
    · intro q hq;simpa only [iDepth i] using reader hq
    · exact c30rTod6_the_actual_smooth_logarithmic_depth_on_the_selected_uncut_Gauss_end_has_infinite_escape_length_and_every_fixed_width_slab_has_bounded_volume
        B F Ef Zf L.U L.U.isOpen (actualSpinRawOriginalCollarClock L) sm (pay F)


theorem c30rTod6_the_original_closed_AF_exterior_itself_pays_all_the_inner_and_outer_estimates_of_its_one_uncut_horizontal_section_on_the_same_actual_marked_roster
    (H:ClassificationInput (M:=M) (S:=S))(closedAF:H.HasOneOriginalClosedPhysicalAFDecomposition)(τ:ℝ) :
    ∃(z₀:H.FarLabel)(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod6TheActualExteriorPossessesEveryOriginalHorizontalEndEstimateAtOnce H' τ:=by
  obtain ⟨z₀,Qe,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,book⟩:=
    c30rTod2_the_original_closed_AF_exterior_owns_its_Gauss_Spin_limit_and_the_literal_roster_of_its_two_solved_sections_and_its_original_ADM_ernst_receipt H closedAF τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  exact ⟨z₀,Qe,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,c30rTod6_the_same_actual_uncut_gauss_section_and_original_roster_pay_every_finite_face_signed_boundary_row_every_charged_cylinder_and_the_complete_harmonic_outer_data H' τ book⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_actual_uncut_gauss_section_and_original_roster_pay_every_finite_face_signed_boundary_row_every_charged_cylinder_and_the_complete_harmonic_outer_data
#print axioms EMClassification.Tod4.c30rTod6_the_original_closed_AF_exterior_itself_pays_all_the_inner_and_outer_estimates_of_its_one_uncut_horizontal_section_on_the_same_actual_marked_roster
