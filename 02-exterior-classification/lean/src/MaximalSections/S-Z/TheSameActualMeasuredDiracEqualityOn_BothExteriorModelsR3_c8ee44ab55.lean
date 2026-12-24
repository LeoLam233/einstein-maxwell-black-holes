import C30RSeatSpin.OriginalPhysicalTheSameSolvedOldBookAndItsNarrowMeasuredHarmonicRoomJoinTheActualGaussAndRawEndProofsWithoutOldEnergy
import C30RTod5TheOriginalGaussSpinRosterRetainsItsExactWitnessesAndItsCompleteTrueOuterData

/-! The forward recognition reads the result of the measured Dirac proof
on the already chosen, original positive Gauss half. There is no second Gauss
construction, no alternate exterior chart and no assumed old cutoff energy.
The exact §16 output needed in §17 is named separately so that the finite
and the cylindrical measured proofs can pay it on their own given atlas. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.RestHarmonic Tod3.RestNewton Tod3.PairedGeometry Tod3.SpinClifford Tod3.SpinEnd Tod3.SwitchedFlux
open Tod3.Recovery Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.SpatialChartCovariance EMClassification.KNConverse
open EMClassification.PairedFlux EMClassification.C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped ContDiff Topology Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- The exact rigidity information on the same original positive half. -/
def C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas
    {Q:Type*}[TopologicalSpace Q](C:ActualSpatialMetricAtlas Q)
    {t Scal:Q→ℝ}{E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t Scal E Z):Prop:=
  (∀q,defectQuadratic (G.S q)=0) ∧
  (∃B:ℝ,0≤B ∧ ∀q,|Scal q|≤B) ∧
  ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_the_same_already_measured_positive_Gauss_Dirac_equality_and_the_literal_old_roster_recognize_both_original_physical_models_without_reselecting_a_chart_or_a_section
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:D.a=1)(qa:D.electric=Qe.a)(qb:D.magnetic=Qe.b)(qψ:D.twist=Qe.ψ)
    (k eOld:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)(rpos:0<r)
    (target:eOld.target={y:SpaceModel|r<‖y‖})
    (read:(eOld:Q→SpaceModel)=(k:Q→SpaceModel))
    (source:eOld.source={q:Q|q∈k.source ∧ r<‖k q‖})
    (cut:∀y∈eOld.target,(D.product (0,eOld.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (R:OriginalC30RSignedDegreeSection H)(n:ℕ)(nonempty:Nonempty (Fin n))
    (mark:Fin n≃edgeComponents R.sectionSet)
    (material:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (clock:ActualGraphNativeLogClockCollars Q (Option (edgeComponents R.sectionSet)))
    (uOld w:Q→ℝ)(Ka:RestMassActualOneGraphNativeADMBook H τ D uOld k)(tag:Ka.hasNativeWindows)
    (mass:0<D.sameADMMass)(subunit:∀q,0<Ka.N q ∧ Ka.N q<1)
    (W:∀i:edgeComponents R.sectionSet,
      ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock R i (material i) clock Ka.atlas)
    (sep:Pairwise (fun i j:Fin n=>Disjoint (W (mark i)).I.source (W (mark j)).I.source))
    (common : let T : Option (Fin n)→ℕ→Set Q := fun
      | none, j => {q:Q | q∈k.source ∧ Real.exp (j:ℝ)<‖k q‖}
      | some i, j => {q:Q | q∈(W (mark i)).I.source ∧ (j:ℝ)<((W (mark i)).I q).1}
      ∀j,IsCompact (⋃i,T i j)ᶜ)
    (pLip:NNReal)(pp:pLip<1)(lip:LipschitzWith pLip (normOriginalRestHarmonicSpatialDisplacement D.u))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)
    (C:ActualSpatialMetricAtlas Q)(o:Q)(θ:ℝ)
    {t Scal:Q→ℝ}{E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t Scal E Z)(G₁:ActualHorizontalPairedFirstGeometry G)
    (view:C.chart o=eOld ∨ C.chart o=knActualReflectedPhysicalOrbitChart eOld)
    (measured:C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas C G):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>D.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ν:=c30rTod5SamePhysicalCanonicalFinalNormal D Qe w
    let N:=c30rTod2ActualFinalCanonicalGaussKillingLapse D Qe w
    let p:=knActualPhysicalOriginalRadialPotential H D
    let s:=max D.cutRadius 0+1
    let far:=D.A.toPhysicalChart
    let QE:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let QM:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge:=((QE:ℂ)-Complex.I*(QM:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    ContMDiff CutModel RModel ∞ uOld→ContMDiff CutModel RModel ∞ w→
    (∀q,c30rZeroPhysicalGraphLaw D Qe q (c30rNativeHeight H w q))→
    KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C→
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q
      (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q))→
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge→
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source)→
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)→
    ContMDiffOn NativeSpaceModel CutModel ∞ eOld.symm eOld.target→
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ met q y)→
    (∀q,(G.S q).p=p q)→(∀q,(G.S q).n=N q)→
    (∀a b x,x∈(C.chart a).source∩(C.chart b).source→ContDiffAt ℝ ∞ (C.transition a b) (C.chart a x))→
    (∀i:edgeComponents R.sectionSet,∀ε:ℝ,0<ε→∃d:ℝ,∀x∈(clock.room (some i):Set Q),
      d≤clock.depth (some i) x→|N x|<ε)→
    ∃d:ℝ,0≤d ∧ (∀q,p q^2-N q^2=d^2 ∧ 0<p q) ∧
      ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:Fin n,True) ∧
        ∃k':KNParameters,k'.mass=D.sameADMMass ∧ k'.outerRadius=D.sameADMMass+D.sameADMMass*d ∧
          (k'.degenerate↔d=0) ∧ k'.electric*Real.cos θ=QE ∧ k'.electric*Real.sin θ=QM ∧
          MatchesElectricKNAt H k' D.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
      ((¬(1-β^2-d^2≠0 ∨ 0<d)) →
        ∃(P:MPCenters n) (J:ChartDiffeo H.outside (MPregion P)) (φ:ℝ),
          (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ J ∧ ExteriorClassificationConclusion H) ∧
      ExteriorClassificationConclusion H:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ met ν N p s far QE QM charge β oldSmooth ws law orient physical phase cc ci ei cm pr nr transitions trace
  obtain ⟨ss,sec,normal,orth,space,lapse⟩:=
    c30rTod2_the_same_final_Gauss_normal_reads_the_exact_scaled_native_lapse_of_its_original_zero_graph
      D Qe unit qa qb qψ w gap ws law
  exact
    the_same_old_measured_ADM_section_and_its_actual_raw_end_roster_use_the_measured_final_section_to_recognize_either_model_without_an_old_energy_price
      D Ka tag mass nonempty subunit cut R mark material clock W r rpos target read source sep
      (Filter.Eventually.of_forall common) pLip pp lip σ sec ν C o view orient θ G G₁ physical
      measured.1 measured.2.1 measured.2.2 oldSmooth phase normal orth
      (fun q=>(lapse q).2.1) ss space cc ci ei cm pr nr transitions trace

#print axioms c30rTod5_the_same_already_measured_positive_Gauss_Dirac_equality_and_the_literal_old_roster_recognize_both_original_physical_models_without_reselecting_a_chart_or_a_section
end
end EMClassification.Tod4
