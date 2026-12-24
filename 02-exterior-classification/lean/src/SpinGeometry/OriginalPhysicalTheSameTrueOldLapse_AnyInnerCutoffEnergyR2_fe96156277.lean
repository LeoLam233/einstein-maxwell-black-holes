import C30RSeatSpin.OriginalPhysicalTheSameTwoSlicesKeepOneOrientedGaussBookWithItsKillingFirstGeometryAndEveryTrueHarmonicMaxwellRowR2
import C30RSeatSpin.OriginalPhysicalTheSameActualFinalGraphHasItsOriginalMaximalGaugeInEveryM177RoomWithoutAGivenShapeR4
import C30RSeatSpin.OriginalPhysicalTheSameCanonicalRankNormalIsTheActualM177ContactNormalOnTheUncutZeroGraphR5
import C30RSeatSpin.OriginalPhysicalTheActualCofinalOldPressureMakesItsOwnUncutSectionSpacelikeForTheNativeADMMassBookR3
import C30RSeatSpin.OriginalPhysicalTheSameUnitOldGraphOnlyNeedsItsNativeNormalizedInnerLapseTraceToStartTheWholeCanonicalDeformation
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INPUT_ITSELF_CALIBRATES_ONE_ANGLE_TWO_PHYSICAL_CHARGES_THE_REAL_PHI_OVER_U_LIMIT_AND_THE_MASS_ON_THE_SAME_ORIGINAL_INFINITY_M39

/-! Feed the original Gauss construction with the real old lapse trace
at the same normalized ends. The old native Jacobi law and cofinality
give the original positive mass and stationary gap; the same chosen
unit normal and final graph give the genuine Komar and Maxwell rows.
No original-inner-cutoff energy book is required. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery
  Tod3.StationaryTransform Tod3.StationaryRicci Tod3.PairedGeometry Tod3.SpinEnd Tod3.SpinClifford
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open C30RSeatEnds EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem the_same_normalized_old_lapse_trace_and_the_actual_final_maximal_graph_supply_one_original_oriented_Gauss_book_with_both_ADM_charges_and_no_old_inner_cutoff_energy
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (a1 : D.a=1) (ea : D.electric=Q.a) (eb : D.magnetic=Q.b) (eps : D.twist=Q.ψ)
    {uₒ u : C30RBase H→ℝ} {k : ℕ}
    {e : OpenPartialHomeomorph (C30RBase H) SpaceModel}
    (Ka : RestMassActualOneGraphNativeADMBook H τ D uₒ e) (tag : Ka.hasNativeWindows)
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val =
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (Rsec:OriginalC30RSignedDegreeSection H)
    (material:∀i:edgeComponents Rsec.sectionSet,PhysicalReferenceForOneOriginalMark Rsec i)
    (Cnative:ActualGraphNativeLogClockCollars (C30RBase H) (Option (edgeComponents Rsec.sectionSet)))
    (mark:Fin k≃edgeComponents Rsec.sectionSet)
    (W:∀i:edgeComponents Rsec.sectionSet,
      ActualOriginalOldCutoffAndMaterialSphereForItsSameNormalizedClock Rsec i (material i) Cnative Ka.atlas)
    (small:∀i ε,0<ε→∃t:ℝ,∀q∈(Cnative.room (some i):Set (C30RBase H)),
      t<Cnative.depth (some i) q→Ka.N q<ε)
    :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let charts := Ka.atlas.chart
    let σo : C30RBase H→H.actualOutsideOpen := fun q=>D.product (uₒ q,q)
    let σ : C30RBase H→H.actualOutsideOpen := fun q=>D.product (u q,q)
    let κ : C30RBase H→M := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let ν := c30rTod5SamePhysicalCanonicalFinalNormal D Q u
    let V := knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let po := fun q=> -(V q).re
    let N := fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let r := max D.cutRadius 0+1
    let far := D.A.toPhysicalChart
    let I:=fun i:Fin k=>(W (mark i)).I
    let T:Option (Fin k)→ℕ→Set (C30RBase H):=fun
      | none,j=>{q|q∈e.source ∧ Real.exp (j:ℝ)<‖e q‖}
      | some i,j=>{q|q∈(I i).source ∧ (j:ℝ)<(I i q).1}
    let qE := restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let qM := restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let C₀ := ((qE:ℂ)-Complex.I*(qM:ℂ))/(D.sameADMMass:ℂ)
    ContMDiff CutModel RModel ∞ uₒ →
    (∀j:ℕ,IsCompact (⋃i,T i j)ᶜ) →
    (∀q,c30rTod5CofinalNativeMaximalAt D Q 1 q (c30rNativeHeight H uₒ q)) →
    ContMDiff CutModel RModel ∞ u →
    (∀q,c30rZeroPhysicalGraphLaw D Q q (c30rNativeHeight H u q)) →
    Nonempty (Fin k) ∧ 0<D.sameADMMass ∧
    ∃ θ : ℝ,Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase C₀ ∧
      qE=D.sameADMMass*Real.sqrt (Complex.normSq C₀)*Real.cos θ ∧
      qM=D.sameADMMass*Real.sqrt (Complex.normSq C₀)*Real.sin θ ∧
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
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
      (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      (∀q y,y∈(C.chart q).target→(∀i j,C.metric q y i j=C.metric q y j i) ∧
        ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q y) v) ∧
      (∀q,let e:=C.chart q
        let h:=C.metric q
        let y:=e q
        let S:=G.S q
        let X:=G.X q
        let E₁:=G.fE q
        let β:=G.b q
        ContDiffAt ℝ ∞ (po∘e.symm) y ∧ ContDiffAt ℝ ∞ (N∘e.symm) y ∧
          actualNativeFrameD h (po∘e.symm) y=S.n • E₁-cross3 X S.magnetic ∧
          actualNativeFrameD h (N∘e.symm) y=S.p • E₁-matrixAt (K q) X-β • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-(S.n/2) • cross3 X S.c
      ) ∧ Continuous (fun q=>defectQuadratic (G.S q)) ∧ Continuous (fun q=>commonDefectWeight (G.S q)) ∧
      (∀q,0<(G.S q).n) ∧
      (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) ∧
      ∃ J : ActualHorizontalPairedFirstGeometry G, J.K=K ∧
        ∃ o : RestActualSpatialClosedOrientedTwo C,
          (∀q y,o.sign q y=restMassActualNativeSectionPointSign H D.orientation (P.lift∘(C.chart q).symm) y) ∧
          (∀q y,y∈(C.chart q).target → o.sign q y*o.sign q y=1) ∧
          (∀q,o.sign q (C.chart q q)=G.sigma q) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold

  intro charts σo σ κ met ν V po N r far I T qE qM C₀ uoc compact oldlaw uc law
  have mem : ∀q,q∈(charts q).source:=Ka.atlas.memSource
  have cc : ∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (charts q) (charts q).source:=Ka.smoothCharts.1
  have ci : ∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (charts q).symm (charts q).target:=Ka.smoothCharts.2
  obtain ⟨mp,inh,subunit,⟨n,nun,nlap,_⟩,gap⟩ :=
    the_same_actual_unit_old_ADM_graph_starts_the_original_canonical_deformation_once_its_own_normalized_inner_lapse_tends_to_zero
      D a1 Ka tag cut Rsec material Cnative mark W small uoc compact
  have os (q:C30RBase H) : H.actualOrbitProjection (σo q)=q:=D.orbit _ _
  have so : ContMDiff CutModel STModel ∞ σo:=D.productSmooth.comp (uoc.prodMk contMDiff_id)
  have la (q : C30RBase H) : -(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1 := by
    rw [a1,inv_one,one_smul,nlap q]
    exact subunit q
  have f0 (x : M) (hx : x∈H.outside) : c30rOriginalF H x<1 := (gap x hx).1
  have sc : D.cutRadius<r:=(le_max_left ..).trans_lt (lt_add_one _)
  have sp : 0<r:=(le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨θ,co,si,qea,qma,_⟩ :=
    kn_actual_a_single_original_H_controls_its_physical_infinity_signed_dyonic_charges_and_the_constant_electromagnetic_potential_ratio
      H τ D mp r sc sp
  have phase : Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase C₀ :=
    Complex.ext co si
  have oldPos := c30rTod5_the_actual_original_old_cofinal_maximal_germs_make_their_same_uncut_graph_spacelike_in_the_real_native_ADM_section
    D Q uₒ uoc oldlaw
  obtain ⟨ss,hs,un,ort,pos,cap⟩ :=
    c30rTod5_the_same_original_rank_normal_is_the_actual_positive_contact_normal_and_pays_the_M177_spacelike_Gram
      D Q a1 ea eb eps u f0 uc law
  have ma (q : C30RBase H) :
      let p := κ q
      let ch := extChartAt STModel p
      actualGraphImmersionMaximalGauge (coordTensor met p) (ch ∘ (κ ∘ (charts q).symm))
        (fun y=>chartForward p (κ ((charts q).symm y)) (ν ((charts q).symm y))) ((charts q) q)=0 :=
    (c30rTod5_the_actual_zero_parameter_graph_and_its_own_contact_normal_already_pay_the_exact_M177_maximality_premise_in_every_genuine_orbit_room
      D Q a1 ea eb eps u f0 uc law q (charts q) (mem q) (cc q) (ci q)).2
  refine ⟨inh,mp,θ,phase,qea,qma,?_⟩
  exact the_same_two_actual_original_slices_supply_the_one_komar_oriented_Gauss_book_its_Killing_first_geometry_and_all_four_original_harmonic_Maxwell_rows_together
    H D σo σ os hs n nun la ν charts mem θ un ort (fun q=>(cap q).2) ma so ss cc ci oldPos pos

#print axioms the_same_normalized_old_lapse_trace_and_the_actual_final_maximal_graph_supply_one_original_oriented_Gauss_book_with_both_ADM_charges_and_no_old_inner_cutoff_energy
end
end EMClassification.Tod4


