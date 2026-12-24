import C30RTod5TheSameOriginalUncutHorizontalSectionAndGaussBookPayBothActualSignedMaxwellOuterDataRowsR2
import C30RTod5TheSameGaussHarmonicRestrictionRetainsTheFullUncutNewtonOpticalPriceAndItsLiteralCoefficientR2

/-! Read the complete original infinity estimate in the literal restriction
used by the already registered Gauss and Spin book. The restriction does not
select a new graph, a new Maxwell pair, or a new normalization constant. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory C30RSeatEnds
open Tod3.RestHarmonic Tod3.RestNewton Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open Tod3.PairedGeometry Tod3.SpinEnd Tod3.Recovery Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local notation "E" => SpaceModel
local notation "SV" => C30RTod5TrueWeightedVector

/-- The four original outerdata rows in the fixed chosen physical fields. -/
def C30RTod5OriginalOuterDataInItsGivenGaussChart
    (D:RestActualOriginalPhysicalEndReceipt H τ)(C:ActualSpatialMetricAtlas Q)(o:Q)
    (eOld:OpenPartialHomeomorph Q E)(Ef Zf:RestActualSpatialDivergenceField C)(r:ℝ):Prop:=
  let A:=D.A.toPhysicalChart
  let Z:=restTimeWrittenSlice τ
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let Er:=fun y=>A.ernst ψ (Z y)
  let Λ:=fun y=>Real.sqrt (-A.metric (Z y) 0 0/Complex.normSq (actualWeakErnstU Er y))
  let h:=originalSelectedHarmonicMetric C eOld
  ∃ (U:E≃L[ℝ]E), (∀x:E,‖U x‖=‖x‖) ∧
    (∀q∈eOld.source,C.chart o q=U (eOld q)) ∧
    ∃ R≥r,1≤R ∧
    (∀i j,actualOuterAllCartesianWeightedRates
      (fun y=>‖y‖^2*h y i j-D.sameADMMass^2*(1:SpinRealMatrix) i j) 1 c30rTod5TruePhysicalLogSquareWeight) ∧
    (∀i j,actualOuterAllCartesianWeightedRates
      (fun y=>(Λ y)^2*h y i j-(1:SpinRealMatrix) i j) 2 c30rTod5TruePhysicalLogSquareWeight) ∧
    (∀i:Ix3,actualOuterAllCartesianWeightedRates
      (fun y=>graphDir (endUnitAxis i) (fun z=>Real.log (Λ z)) y-
        graphDir (endUnitAxis i) (fun z=>Real.log ‖z‖) y) 2 c30rTod5TruePhysicalLogSquareWeight) ∧
    ∀s:ℝ,SV R 2 2 (fun y=>
      (actualSpinCoframe (h y) *ᵥ (U.symm (Ef.vector o (U y))).ofLp)-
      (s/2) • (actualSpinCoframe (h y) *ᵥ (U.symm (Zf.vector o (U y))).ofLp)-
      actualNativeFrameD h (fun z=>Real.log (Λ z)) y)

/-- The same ADM height, with unchanged constant and monopole coefficient,
as read by both Dirac branches in this given harmonic restriction. -/
def C30RTod5TrueOriginalHarmonicNewtonRead
    (D:RestActualOriginalPhysicalEndReceipt H τ)(v:E→ℝ)(S R A:ℝ):Prop:=
  let c:=actualRestCriticalCoefficient (restOuterFilledTail R v)
  let C:=D.A.toPhysicalChart
  let Z:=restTimeWrittenSlice τ
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let Λ:=fun x=>Real.sqrt ((-C.metric (Z x) 0 0) /
    Complex.normSq (actualWeakErnstU (fun y=>C.ernst ψ (Z y)) x))
  let s:=fun x=>(-C.metric (Z x) 0 0)/((1-(-C.metric (Z x) 0 0))*Λ x)
  let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
  RestActualExteriorFirstJetRate v (1/2:ℝ) ∧
  ContDiffOn ℝ ∞ v (restActualExteriorOpen S) ∧
  (∀x:E,2*R<‖x‖→
    |graphCoreLaplacian v x|≤A*((1+Real.log ‖x‖)^4*‖x‖^(-(7/2):ℝ)) ∧
    ∀i j,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) x|≤A*‖x‖^(-(5/2:ℝ)+1/24)) ∧
  (∀n:ℕ,∃T≥1,∃A'≥0,∀x:E,T<‖x‖→
    ‖iteratedFDeriv ℝ n v x‖≤A'*‖x‖^(-(1/2:ℝ)-(n:ℝ))) ∧
  (∀n:ℕ,∃T≥1,∃A'≥0,∀x:E,T<‖x‖→
    ‖iteratedFDeriv ℝ n (fun y=>v y-restActualPureMonopole c y) x‖≤A'*‖x‖^(-(4/3:ℝ)-(n:ℝ))) ∧
  (∀i:Ix3,actualOuterAllCartesianWeightedRates
    (fun x=>s x*(normCutSpatialPartial v x i+θ x i)) 2 actualOuterLogWeight)

theorem c30rTod5_the_given_actual_Gauss_fields_on_the_same_uncut_graph_keep_its_full_Newton_and_its_four_outerdata_rows_in_their_literal_original_harmonic_restriction
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(mp:0<D.sameADMMass)(qa:D.electric=Qe.a)(qb:D.magnetic=Qe.b)(qψ:D.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q E)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(r:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains D k e r)
    (eOld:OpenPartialHomeomorph Q E)(literal:(eOld.symm:E→Q)=(k.symm:E→Q))
    (domain:eOld.target={y:E|r<‖y‖})(rad:D.productRadius≤r)
    (cut:∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (C:ActualSpatialMetricAtlas Q)(o:Q)(θ:ℝ)
    {t Rb:Q→ℝ}{Ef Zf:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t Rb Ef Zf)(K:Q→M3)
    (view:C.chart o=eOld∨C.chart o=knActualReflectedPhysicalOrbitChart eOld):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let ν:=c30rTod5SamePhysicalCanonicalFinalNormal D Qe w
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    ContMDiff CutModel RModel ∞ w→(∀q,c30rZeroPhysicalGraphLaw D Qe q (c30rNativeHeight H w q))→
    ContMDiff CutModel STModel ∞ σ→(∀q,H.actualOrbitProjection (σ q)=q)→(∀q,(G.S q).n=N q)→
    (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q
      (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))→
    ContMDiffOn CutModel NativeSpaceModel ∞ eOld eOld.source→
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target→
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source)→
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)→
    (∀q y,y∈(C.chart q).target→∀i j,C.metric q y i j=C.metric q y j i)→
    (∀q y,y∈(C.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q y) v)→
    ∃vInf S R A:ℝ,1≤S ∧ S<R ∧ 0≤A ∧
      C30RTod5TrueOriginalHarmonicNewtonRead D
        (fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (eOld.symm y))).1-vInf) S R A ∧
      C30RTod5OriginalOuterDataInItsGivenGaussChart D C o eOld Ef Zf r:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ ν met N ws law ss sec nslot book ec ei cc ci hs hp
  let mark:JointOriginalHarmonicMark H D r eOld:=
    the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D eOld rad domain cut ec ei
  obtain ⟨vInf,S,R,A,S1,SR,A0,first,cv,finite,half,newton,slope⟩:=
    c30rTod5_the_same_literal_Gauss_restriction_keeps_the_entire_final_Newton_jet_and_its_original_optical_slope_without_reselecting_the_height_or_coefficient
      D Qe unit mp qa qb qψ k e r AF eOld literal w gap ws law
  obtain ⟨η,same,unitη,orth,_read,np⟩:=
    c30rTod2_both_original_Dirac_branches_read_the_same_physical_zero_graph_normal_in_the_ambient_tensor
      D Qe unit qa qb qψ w gap ws law
  have nη (q:Q):(G.S q).n= -(met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))):=
    (nslot q).trans (congrArg (fun z:TVec (κ q)=> -(met (κ q) z (D.a⁻¹ • H.T (κ q)))) (same q).symm)
  refine ⟨vInf,S,R,A,S1,SR,A0,⟨first,cv,finite,half,newton,slope⟩,?_⟩
  exact
    c30rTod5_the_same_original_uncut_horizontal_section_and_its_actual_Gauss_book_pay_both_signed_Maxwell_outerdata_rows_in_the_literal_harmonic_chart
      D mp σ sec C o θ G K η book r eOld mark view cut vInf S (2*R) A A0 4
      ss cc ci hs hp unitη orth np nη cv first finite slope

#print axioms c30rTod5_the_given_actual_Gauss_fields_on_the_same_uncut_graph_keep_its_full_Newton_and_its_four_outerdata_rows_in_their_literal_original_harmonic_restriction
end
end EMClassification.Tod4
