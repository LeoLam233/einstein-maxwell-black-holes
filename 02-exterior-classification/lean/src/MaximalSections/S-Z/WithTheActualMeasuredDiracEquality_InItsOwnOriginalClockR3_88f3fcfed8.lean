import C30RTod5TheSameActualMeasuredDiracEqualityOnTheChosenOriginalGaussRosterRecognizesBothExteriorModelsR3
import C30RTod5TheSameCompleteOriginalExteriorClassificationIsUnchangedByOnlyItsPositiveADMClockRescaling
import C30RSeatSpin.OriginalPhysicalThePublishedC30RRootKeepsTheLiteralOriginalCutAndBothNativeModelRealizations

/-! The forward theorem on the actual data of the proof: the finite or
all-cylindrical Dirac construction adds its own equality to the actual
Gauss witness, not to a second atlas. Everything after that equality is
read from the same original measured paper roster, including the physical
unscaled exterior. The Dirac equality itself is supplied by its separate
geometric and analytic construction. -/
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap MeasureTheory
open C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.RestNewton Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.Recovery Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SpinEnd Tod3.SpinObstruction.C30RSeatSpin Tod3.SwitchedFlux
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped ContDiff Topology Manifold NNReal BoundedContinuousFunction BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The actual §16 equality concerns the very B and G in the same
physical Gauss--Spin existential, not an independent witness. -/
def C30RTod5OriginalGaussSpinWitnessWithItsActualMeasuredDiracEqualityAndOuterData
    {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:C30RBase H→ℝ)(outer:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))
    (eOld:OpenPartialHomeomorph (C30RBase H) SpaceModel)(q₀:C30RBase H)(r:ℝ):Prop:=
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    letI : MeasurableSpace (C30RBase H) := borel _
    letI : BorelSpace (C30RBase H) := ⟨rfl⟩
    letI : Nonempty (C30RBase H) := ⟨q₀⟩
    letI := H.actualOutsideOrbitSecondCountable
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ν := c30rTod5SamePhysicalCanonicalFinalNormal D Qe u
    let V := knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let po := fun q=> -(V q).re
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let ra := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let qE := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation ra
    let qM := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation ra
    let c := ((qE:ℂ)-Complex.I*(qM:ℂ))/(D.sameADMMass:ℂ)
    ∃ θ : ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase c ∧
      qE=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.cos θ ∧
      qM=D.sameADMMass*Real.sqrt (Complex.normSq c)*Real.sin θ ∧
      ∃ (A B : ActualSpatialMetricAtlas (C30RBase H)) (o : RestActualSpatialClosedOrientedTwo B)
        (E Z : RestActualSpatialDivergenceField B)
        (G : ActualUnreflectedPhysicalPairedGeometry (fun q=>(4/5:ℝ)*(N q/(po q+2)))
          (fun q=>actualNativeFullScalarCurvature (A.metric q) (A.chart q q)) E Z)
        (G₁ : ActualHorizontalPairedFirstGeometry G) (F : ActualC30RMarkedSpinLift B),
      B.metric=A.metric ∧ B.volume=A.volume ∧
      (B.chart q₀=eOld ∨ B.chart q₀=knActualReflectedPhysicalOrbitChart eOld) ∧
      (B.chart q₀).target={y : SpaceModel | r<‖y‖} ∧ outer.source⊆(B.chart q₀).source ∧
      (∀q∈outer.source,(outer q).1=Real.log ‖B.chart q₀ q‖) ∧
      (∀p y,B.metric p y=knActualOriginalSectionIntrinsicMetric B κ met p y) ∧
      (∀p,actualNativeFullScalarCurvature (A.metric p) (A.chart p p)=
        actualNativeFullScalarCurvature (B.metric p) (B.chart p p)) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p) (B.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (B.chart p).symm (B.chart p).target) ∧
      (∀p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) ∧
      (∀p,SimplyConnectedSpace (B.chart p).source) ∧
      (∀p y,y∈(B.chart p).target→(∀i j,B.metric p y i j=B.metric p y j i) ∧
        ∀v : Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p y) v) ∧
      (∀p y,y∈(B.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (B.metric p y)) ∧
      Nonempty (EMClassification.Tod3.SpinObstruction.ActualGenuineWholeTailSpinFrame F (B.chart q₀)) ∧
      (∀q,(G.S q).p=knActualPhysicalOriginalRadialPotential H D q ∧ (G.S q).n=N q ∧ G.sigma q=1) ∧
      Continuous (fun q=>defectQuadratic (G.S q)) ∧ Continuous (fun q=>commonDefectWeight (G.S q)) ∧
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ B ∧
      (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ B θ q
        (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀p q x,x∈(B.chart p).source∩(B.chart q).source→
        ContDiffAt ℝ ∞ (B.transition p q) (B.chart p x)) ∧
      ContMDiff CutModel STModel ∞ σ ∧ (∀q,H.actualOrbitProjection (σ q)=q) ∧
      (∀q,met (κ q) (ν q) (ν q)= -1) ∧
      (∀q v,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) ∧
      (∀q v,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) ∧
      (∀q,0<N q) ∧
      (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ B θ q
        (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀p,o.sign p (B.chart p p)=G.sigma p) ∧
      (∀p y,y∈(B.chart p).target → o.sign p y*o.sign p y=1) ∧
      (∀φ:C30RBase H→ℝ,ContMDiff CutModel RModel ∞ φ → restActualSpatialWrittenSmooth B φ) ∧
      ∃P:RestActualNativeSection B H.outside,P.lift=κ ∧
      (∀p y,B.metric p y=P.nativeForm met p y) ∧
      (∀p y,o.sign p y=restMassActualNativeSectionPointSign H D.orientation (P.lift∘(B.chart p).symm) y) ∧
      let Rθ:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
      let electric:MetricField M:=fun z=>(Rθ z).2
      let rotation:MetricField M:=fun z=>(Rθ z).1
      let shift:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
      (∀p y i,E.vector p y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(B.chart p).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm electric p y) i/actualHorizontalChartDensity (B.metric p) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P rotation shift ∧
      C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas B G ∧
      ∃ vInf SPre RPre APre:ℝ,1≤SPre ∧ SPre<RPre ∧ 0≤APre ∧
        C30RTod5TrueOriginalHarmonicNewtonRead D
          (fun y:SpaceModel=>(D.a⁻¹)⁻¹*(D.product.symm (σ (eOld.symm y))).1-vInf) SPre RPre APre ∧
        C30RTod5OriginalOuterDataInItsGivenGaussChart D B q₀ eOld E Z r

/-- The same true native roster and both physical sections as in the
original marked decomposition, after the measured Dirac equality on its
own positive Gauss half. -/
def C30RTod5TheSameOriginalMeasuredRosterAfterItsNativeDiracEquality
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
        C30RTod5OriginalGaussSpinWitnessWithItsActualMeasuredDiracEqualityAndOuterData N Qe w eAF eOld o r

theorem c30rTod5_the_original_closed_end_book_after_its_actual_measured_Dirac_equality_classifies_the_same_native_exterior
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)
    (ready:C30RTod5TheSameOriginalMeasuredRosterAfterItsNativeDiracEquality H τ):
    ExteriorClassificationConclusion H:=by
  let Q:=C30RBase H
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  obtain ⟨Qe,adm,N,R,P,D,old,C,e,U,J₀,k,eAF,r,base,w₁,Ka,w,σ,n,mark,W,eOld,o,pADM,unit,qa,qb,qψ,
    mass,subunit,gap,ws₁,w₁₀,readOld,tag,ws,w₀,σs,graph,raw,phys,regs,trace,saved,shared,oe,ae,be,te,na,nm,ne,nb,nt,ni,
    non,sep,cof,pr,cr,rpos,AF,rad,round,er,es,lit,back,ho,kf,kb,zero,pP,pLip,pOrig,gauss⟩:=ready
  letI:MeasurableSpace Q:=borel _
  letI:BorelSpace Q:=⟨rfl⟩
  letI:Nonempty Q:=⟨o⟩
  letI:=H.actualOutsideOrbitSecondCountable
  obtain ⟨θ,phase,qE,qM,A,B,orientedTwo,E,Z,G,G₁,F,mv,vl,view,tg,source,depth,gr,scalar,cc,ci,ct,sc,sympos,
    coframe,frame,slots,dd,dc,hand,reg,cti,ss,sec,nu,ort,hp,np,book,signs,signsq,writes,P',lift,form,
    orient,ef,zf,measured,outer⟩:=gauss
  obtain ⟨d,d0,commonGap,kn,mp,done⟩:=
    c30rTod5_the_same_already_measured_positive_Gauss_Dirac_equality_and_the_literal_old_roster_recognize_both_original_physical_models_without_reselecting_a_chart_or_a_section
      N Qe unit qa qb qψ k eOld r rpos round lit es zero R n non mark D C w₁ w Ka tag mass subunit W sep cof
      pADM pP pLip gap B o θ G G₁ view measured ws₁ ws (fun q=>(graph q).2.2)
      hand reg phase cc ci kb gr (fun q=>(slots q).1) (fun q=>(slots q).2.1) cti trace
  exact done

theorem c30rTod5_the_same_true_bare_exterior_classifies_in_its_original_clock_once_its_own_unit_roster_has_its_native_measured_Dirac_equality
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)
    (ready:∃D:RestActualOriginalPhysicalEndReceipt H τ,
      C30RTod5TheSameOriginalMeasuredRosterAfterItsNativeDiracEquality
        (knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)) τ):
    ExteriorClassificationConclusion H:=by
  obtain ⟨D,native⟩:=ready
  let a:=D.a⁻¹
  let positive:0<a:=inv_pos.mpr D.a0
  let H':=knActualInputAtPositiveMarkedStationaryClock H a positive
  exact c30rTod5_the_actual_complete_exterior_classification_in_its_positive_ADM_clock_returns_to_the_same_original_spacetime_with_the_same_mass_charges_and_end_count
    H a positive (c30rTod5_the_original_closed_end_book_after_its_actual_measured_Dirac_equality_classifies_the_same_native_exterior H' τ native)

/-- Assemble the pre-existing literal published target. The sole
producer still to be applied is the native measured Dirac roster on
each genuine compact-with-AF-ends cut. The reverse witnesses are the
original compiled ambient ones and already carry that cut on the same
realization (by the strict closed-AF/cofinal-core equivalence). -/
theorem c30rTod5_the_actual_native_measured_roster_on_each_original_closed_cut_completes_the_literal_published_classification_target
    (τ:ℝ)
    (build:∀(M:Type uM)(S:Type uS)[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
      [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
      (H:ClassificationInput (M:=M) (S:=S)),
      H.HasOneOriginalClosedPhysicalAFDecomposition→
      letI:T2Space M:=H.hausdorff
      letI:SecondCountableTopology M:=H.secondCountable
      letI:MeasurableSpace M:=borel _
      letI:BorelSpace M:=⟨rfl⟩
      ∃D:RestActualOriginalPhysicalEndReceipt H τ,
        C30RTod5TheSameOriginalMeasuredRosterAfterItsNativeDiracEquality
          (knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)) τ):
    LiteralC30RPublishedClassificationWithOriginalCuts.{uM,uS}:=by
  refine ⟨?_,actual_C30R_reverse_realization_on_the_same_original_ambient_with_the_late_compact_cut⟩
  intro MM SS topM topS chartM chartS manM manS H closedAF
  letI:T2Space MM:=H.hausdorff
  letI:SecondCountableTopology MM:=H.secondCountable
  letI:MeasurableSpace MM:=borel _
  letI:BorelSpace MM:=⟨rfl⟩
  exact c30rTod5_the_same_true_bare_exterior_classifies_in_its_original_clock_once_its_own_unit_roster_has_its_native_measured_Dirac_equality
    H τ (build MM SS H closedAF)

#print axioms c30rTod5_the_original_closed_end_book_after_its_actual_measured_Dirac_equality_classifies_the_same_native_exterior
#print axioms c30rTod5_the_same_true_bare_exterior_classifies_in_its_original_clock_once_its_own_unit_roster_has_its_native_measured_Dirac_equality
#print axioms c30rTod5_the_actual_native_measured_roster_on_each_original_closed_cut_completes_the_literal_published_classification_target
end
end EMClassification.Tod4
