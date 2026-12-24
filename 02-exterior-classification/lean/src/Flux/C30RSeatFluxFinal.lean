import _native_ldh_flux_15.C30RSeatFluxGeometricMain
import _native_ldh_flux_15.C30RSeatFluxPhysicalInput
import _native_ldh_flux_15.C30RSeatFluxSameADM
import _native_ldh_flux_15.C30RSeatFluxPhysicalOuterRows

/-! One original spacetime and one original ADM receipt throughout §7:
the scalar comparison/rigidity on its two actual maximal graphs, the
paper-signed flux on the selected original positive-mass end, and each
actual double-axis face with its registered one-sided approach.  The
remaining section/end hypotheses are exposed, not asserted here. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinEnd SpatialChartCovariance
open Recovery EMClassification.PairedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 0
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

def AllOriginalScalarSections (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ):Prop:=
  ∀(σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source) (θ:ℝ),
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel _
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    letI:SecondCountableTopology (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitSecondCountable
    letI:Nonempty (OrbitSpace H.flow H.outside):=actual_original_orbit_inhabited_for_signed_flux H
    let κ:=fun q=>(σ q).val
    let κo:=fun q=>(σo q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let po:=fun q=> -(V q).re
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let m:=knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀u:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q u)=0) →
    (∀q,0<N q ∧ N q≤m q) →
    (∀q,let p:=κ q
      let ch:=extChartAt STModel p
      let g:=coordTensor met p
      let e:=charts q
      let j:=ch∘(κ∘e.symm)
      let f:=fun v:SpaceModel=>chartForward p (κ (e.symm v)) (ν (e.symm v))
      actualGraphImmersionMaximalGauge g j f (e q)=0) →
    ContMDiff CutModel STModel ∞ σo → ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (charts q) (charts q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (charts q).symm (charts q).target) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<H.g (κo q) (mfderiv CutModel STModel κo q v) (mfderiv CutModel STModel κo q v)) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    ∃ (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (P:RestActualNativeSection C H.outside)
      (E₀ Z:RestActualSpatialDivergenceField C)
      (G:ActualUnreflectedPhysicalPairedGeometry (fun q=>(4/5:ℝ)*(N q/(po q+2))) (fun q=>actualNativeFullScalarCurvature (C.metric q) (C.chart q q)) E₀ Z)
      (K:OrbitSpace H.flow H.outside→M3),
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C ∧ P.lift=κ ∧ (∀q,C.chart q=charts q ∨ C.chart q=knActualReflectedPhysicalOrbitChart (charts q)) ∧
      (∀q v,C.metric q v=knActualOriginalSectionIntrinsicMetric C κ met q v) ∧
      (∀q y i,E₀.vector q y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(C.chart q).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm B q y) i/actualHorizontalChartDensity (C.metric q) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b ∧
      (∀q,(G.S q).p=po q ∧ (G.S q).n=N q ∧ G.sigma q=1) ∧
      (∀q i j,K q i j=K q j i) ∧ (∀q,(∑i:Ix3,K q i i)=0) ∧
      (∀q,matrixSq (K q)=(G.S q).K₂) ∧
      (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      OriginalScalarComparison G K ∧ OriginalCompactLaw G K ∧ GeometricallySignedEndLaws G ∧
      ∀J:Set (OrbitSpace H.flow H.outside),IsCompact J →
        ∃c:ℝ,0<c ∧ ∀(v w:OrbitSpace H.flow H.outside→ℝ)(q:OrbitSpace H.flow H.outside),
          q∈J → 0<(v q)^2+(w q)^2 →
          c*((v q)^2+(w q)^2)*defectQuadratic (G.S q)≤scalarBulk G v w q

def AllPhysicalPositiveADMRims (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ):Prop:=
  ∀(mp:0<D.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1)
    {V:Type*}{f:Filter V}(y:V→SpaceModel)(g:SpatialCov2)(TV ZV:SpaceModel→Tangent)
    (S:V→ActualPairSlot)(e X ν:V→V3)(ell:SpaceModel→ℝ)(v w:V→ℝ)(A:ℝ)
    (far:Tendsto (fun j=>‖y j‖) f atTop)
    (geom:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧
      (∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (y j)) x) ∧
      0<ell (y j) ∧ DifferentiableAt ℝ ell (y j))
    (conf:Tendsto (fun j=>(ell (y j))^2 • g (y j)) f (𝓝 1))
    (v0:Tendsto (fun j=>(v j)^2-ell (y j)) f (𝓝 0))(w0:Tendsto (fun j=>(w j)^2) f (𝓝 0))
    (nrm:∀ᶠj in f,sq3 (ν j)=1),
    let μ:=D.sameADMMass
    let C:=D.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let Φ:=fun p=>phase*C.complexPotential (restTimeWrittenSlice τ p)
    (∀ᶠj in f,PhysicalSignedOriginalRimRegistration
      g TV ZV Er Φ ell (S j) (e j) (X j) (y j) A μ) →
    (∀ᶠj in f,(S j).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
    Tendsto (fun j=>testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j)-
      (2:ℝ) • actualNativeFrameD g ell (y j)) f (𝓝 0) ∧
    Tendsto (fun j=>dot3 (ν j) (testCurrent (S j) (e j) (X j) (-(actualWeakErnstP Er (y j)).im) (v j) (w j))-
      2*dot3 (ν j) (actualNativeFrameD g ell (y j))) f (𝓝 0)

def AllActualDoubleFaceTraces (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (Dbase:RestActualOriginalPhysicalEndReceipt H τ):Prop:=
  ∀(R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet) (both:l.val.point∈H.HplusClosed∩H.HminusClosed) (θ:ℝ),
    let p:=l.val.point
    let χ:=extChartAt STModel p
    let z:=χ p
    let α:=Dbase.a⁻¹
    let ap:=inv_pos.mpr Dbase.a0
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion reg Dbase.orientation
    let ar:=fun q=>α*Dbase.electric q
    let br:=fun q=>α*Dbase.magnetic q
    let Fθ:=actualRecoveryUnrotateTensor H.F (actualOrientedDual Dbase.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Dθ:=actualOrientedDual Dbase.orientation H.g Fθ
    let KR:=knActualPhysicalCorrectedRealTwo H' o' ar br
    let KI:=actualCorrectedTwistTwo H' o' ar br
    ∃mark:H.ActualDoubleAxisMark l.val, mark.room.samePhysicalRegularMaximalSectionMarkedFaceRead mark.side ∧
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (U Φ:E→ℂ) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ 𝓝[mark.side] p=𝓝[side] p ∧ l.val.germ=𝓝[side] p ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<(D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧
      (∀y∈W,1/4<(U y).re ∧ (1/2:ℝ)<1-(-(α^2*H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y))))) ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ Φ W ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>B y i j) W ∧
        ContDiffOn ℝ ∞ (fun y=>L y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>Li y i j) W) ∧
      (∀ᶠ q in 𝓝 p,q∈side → χ q∈W →
        U (χ q)=(1-knActualRawPhysicalMarkedErnst H Dbase q)/2 ∧
        Φ (χ q)=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H Dbase q ∧
        F (χ q)=coordTensor Fθ p (χ q) ∧ B (χ q)=coordTensor Dθ p (χ q) ∧
        L (χ q)=coordTensor KR p (χ q) ∧
        Li (χ q)=coordTensor KI p (χ q)) ∧
      CanonicalConormalSectionLaw H p D α (U z) (Φ z) ![F,B,L,Li] ∧
      OneSidedPhysicalScalarLaw H p D α (U z) (Φ z) ![F,B,L,Li]

theorem one_original_ADM_receipt_controls_all_three_genuine_geometric_scalar_comparison_and_trace_statements
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ):
    AllOriginalScalarSections H D ∧ AllPhysicalPositiveADMRims H D ∧ AllActualDoubleFaceTraces H D :=
  ⟨two_genuine_original_sections_produce_the_scalar_comparison_equality_and_all_paper_signed_trace_laws H D,
   physical_original_H_ADM_and_the_paper_signed_graph_pay_both_scalar_rim_limits H τ D,
   with_one_specified_original_ADM_receipt_each_actual_R20_double_edge_has_its_registered_current_and_one_sided_limit H D⟩

theorem original_input_produces_one_receipt_for_the_paper_signed_comparison_and_all_actual_end_traces
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ):
    ∃D:RestActualOriginalPhysicalEndReceipt H τ,
      AllOriginalScalarSections H D ∧ AllPhysicalPositiveADMRims H D ∧ AllActualDoubleFaceTraces H D := by
  obtain ⟨D⟩:=rest_mass_actual_original_input_has_one_physical_ADM_twist_and_product H τ
  exact ⟨D,one_original_ADM_receipt_controls_all_three_genuine_geometric_scalar_comparison_and_trace_statements H D⟩

#print axioms one_original_ADM_receipt_controls_all_three_genuine_geometric_scalar_comparison_and_trace_statements
#print axioms original_input_produces_one_receipt_for_the_paper_signed_comparison_and_all_actual_end_traces
end
end EMClassification.Tod3.C30RSeatFlux
