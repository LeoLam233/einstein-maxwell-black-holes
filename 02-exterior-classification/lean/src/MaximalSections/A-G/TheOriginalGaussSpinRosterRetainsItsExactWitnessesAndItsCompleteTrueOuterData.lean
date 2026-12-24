import C30RSeatSpin.OriginalPhysicalTheSameGaussSpinLimitRetainsItsWholeSharedPhysicalEndRosterAndBothNativeHeightsR2
import C30RTod5TheSameGivenGaussSpinFieldsAndLiteralHarmonicRestrictionCarryTheCompleteOriginalOuterData

/-! The original selected Gauss--Spin atlas may be used verbatim for the
complete AF proof. In the strengthened existential, the original A, B,
phase, actual E/Z, section P and spin lift are retained, not selected
separately from the already registered Gauss witness. -/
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
set_option maxHeartbeats 1800000
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The entire actual original Gauss--Spin witness, with two new analytic
conclusions evaluated on its very own original uncut graph and B, E, Z. -/
def C30RTod5OriginalGaussSpinOnTheGivenUncutSectionWithItsActualOuterData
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
      ∃ vInf SPre RPre APre:ℝ,1≤SPre ∧ SPre<RPre ∧ 0≤APre ∧
        C30RTod5TrueOriginalHarmonicNewtonRead D
          (fun y:SpaceModel=>(D.a⁻¹)⁻¹*(D.product.symm (σ (eOld.symm y))).1-vInf) SPre RPre APre ∧
        C30RTod5OriginalOuterDataInItsGivenGaussChart D B q₀ eOld E Z r

theorem c30rTod5_the_actual_Gauss_Spin_witness_from_the_original_roster_keeps_all_its_own_fields_and_acquires_its_complete_harmonic_outer_data
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(mp:0<D.sameADMMass)(qa:D.electric=Qe.a)(qb:D.magnetic=Qe.b)(qψ:D.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (outer:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(r:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains D k outer r)
    (eOld:OpenPartialHomeomorph (C30RBase H) SpaceModel)(q₀:C30RBase H)
    (literal:(eOld.symm:SpaceModel→C30RBase H)=(k.symm:SpaceModel→C30RBase H))
    (domain:eOld.target={y:SpaceModel|r<‖y‖})(rad:D.productRadius≤r)
    (cut:∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (w:C30RBase H→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (gauss:C30RTod2ActualPositiveGaussSpinWithTheSameFullPhysicalElectricAndShiftCurvature D Qe w outer eOld q₀ r):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ContMDiff CutModel RModel ∞ w→
    (∀q,c30rZeroPhysicalGraphLaw D Qe q (c30rNativeHeight H w q))→
    ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source→
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target→
    C30RTod5OriginalGaussSpinOnTheGivenUncutSectionWithItsActualOuterData D Qe w outer eOld q₀ r:=by
  let Q:=C30RBase H
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:MeasurableSpace Q:=borel _
  letI:BorelSpace Q:=⟨rfl⟩
  letI:Nonempty Q:=⟨q₀⟩
  letI:=H.actualOutsideOrbitSecondCountable
  intro ws law ec ei
  obtain ⟨θ,phase,qE,qM,A,B,o,E,Z,G,G₁,F,mv,vl,view,tg,source,depth,gr,scalar,cc,ci,ct,sc,sympos,
    coframe,frame,slots,dd,dc,hand,reg,cti,ss,sec,nu,ort,hp,np,book,signs,signsq,writes,P,lift,form,
    orient,ef,zf⟩:=gauss
  have paid :=
    c30rTod5_the_given_actual_Gauss_fields_on_the_same_uncut_graph_keep_its_full_Newton_and_its_four_outerdata_rows_in_their_literal_original_harmonic_restriction
      D Qe unit mp qa qb qψ k outer r AF eOld literal domain rad cut w gap B q₀ θ G G₁.K view
      ws law ss sec (fun q=>(slots q).2.1) book ec ei cc ci
      (fun q y hy=>(sympos q y hy).1) (fun q y hy=>(sympos q y hy).2)
  exact ⟨θ,phase,qE,qM,A,B,o,E,Z,G,G₁,F,mv,vl,view,tg,source,depth,gr,scalar,cc,ci,ct,sc,sympos,coframe,
    frame,slots,dd,dc,hand,reg,cti,ss,sec,nu,ort,hp,np,book,signs,signsq,writes,P,lift,form,orient,ef,zf,paid⟩

#print axioms c30rTod2_the_original_closed_AF_exterior_owns_its_Gauss_Spin_limit_and_the_literal_roster_of_its_two_solved_sections_and_its_original_ADM_ernst_receipt
#print axioms c30rTod5_the_given_actual_Gauss_fields_on_the_same_uncut_graph_keep_its_full_Newton_and_its_four_outerdata_rows_in_their_literal_original_harmonic_restriction
#print axioms c30rTod5_the_actual_Gauss_Spin_witness_from_the_original_roster_keeps_all_its_own_fields_and_acquires_its_complete_harmonic_outer_data
end
end EMClassification.Tod4
