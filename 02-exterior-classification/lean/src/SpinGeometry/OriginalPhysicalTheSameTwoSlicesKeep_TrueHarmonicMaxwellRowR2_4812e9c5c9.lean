import TOD2_FORWARD_KN_ACTUAL_THE_SAME_SPACELIKE_SECTION_AND_ITS_EXACT_INTRINSIC_GRAM_PAY_THE_FULL_WRITTEN_METRIC_POSITIVITY_SYMMETRY_AND_ALL_TRUE_SCALAR_JET_COORDINATE_REGISTRATION_RAW_M115
import _native_ldh_flux_15.C30RSeatFluxGaussBook
import _native_ldh_flux_15.C30RSeatFluxMarkedGeometry
import _native_ldh_flux_15.C30RSeatFluxMarkedRoom
import integration_tod3.SpinActualTheSameOriginalGaussBookAndItsExactMarkedKillingRowsSupplyItsOwnGlobalFirstGeometry
import integration_tod3.SpinActualTheSameOriginalGaussSectionConstructsItsOwnKomarOrientationWithExactlyTheNativeMeasuredCenterSignR3

/-! The actual two sections determine a single Gauss book. Preserve the
registered scalar values and four physical Maxwell derivatives through
the selection of each native point source, while constructing the two
Killing rows and the Komar orientation of that very book. The outgoing
Dirac prices and the two classification branches may therefore consume
one witness rather than separately choosing a Gauss source. -/

namespace EMClassification.Tod3.Recovery
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
  SpinEnd ChartCovariance StationaryRicci StationaryRotation StationaryTransform
open EMClassification.PairedFlux EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 6500
local notation "E" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem the_same_two_actual_original_slices_supply_the_one_komar_oriented_Gauss_book_its_Killing_first_geometry_and_all_four_original_harmonic_Maxwell_rows_together
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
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
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  classical
  intro κ κo met R Ω B b V po N m unit orth contact maxc so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,markedRooms,jets⟩ :=
    flux_maximal_graphs_keep_the_actual_chosen_p_a_j_sources_in_the_native_paired_geometry
      H D σo σ os hs n un la ν charts mem θ unit orth contact maxc so ss cc ci p₀ p₁
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  have sm (q:OrbitSpace H.flow H.outside) :
      ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target := by
    rcases marks q with h|h
    · rw [h]
      exact ⟨cc q,ci q⟩
    · have read := kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product
        H W (charts q) D.a⁻¹ (cc q) (ci q)
      rw [h]
      exact ⟨read.2.2.1,read.2.2.2.1⟩
  obtain ⟨_,gram⟩ :=
    kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
      H D σ C ss (fun q=>(sm q).1) (fun q=>(sm q).2) p₁ cm
  have rooms (q : OrbitSpace H.flow H.outside) :
      KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q) := by
    obtain ⟨src,eq,rd,mark,rot,safe,mg,jet,_,_,_⟩ := markedRooms q
    exact ⟨src,eq,rd,mark,rot,safe,mg,jet⟩
  let normal : OrbitSpace H.flow H.outside→SpaceTimeModel := fun q=>ν q
  let normOn : H.actualOutsideOpen→SpaceTimeModel := fun z=>normal (H.actualOrbitProjection z)
  let η : (z : M)→TVec z := actualRecoveryExtendDOC H (0:SpaceTimeModel) normOn
  have readN (q : OrbitSpace H.flow H.outside) : η (κ q)=ν q :=
    (actual_recovery_extended_DOC_read_on_its_physical_source H (0:SpaceTimeModel) normOn (σ q)).trans
      (congrArg normal (hs q))
  have uη(q:OrbitSpace H.flow H.outside):met (κ q) (η (κ q)) (η (κ q))= -1 := by
    rw [readN];exact unit q
  have oη(q:OrbitSpace H.flow H.outside)(v:TangentSpace CutModel q):met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0 := by
    rw [readN];exact orth q v
  have lη(q:OrbitSpace H.flow H.outside):0< -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q)) := by
    rw [readN];exact (contact q).1
  have book (q : OrbitSpace H.flow H.outside) :
      ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q) := by
    apply true_original_marked_field_components_and_four_correct_derivatives_share_the_same_chamber H D σ hs C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q) η
      (markedRooms q) ss (sm q).1 (sm q).2 uη oη lη
    · change (G.S q).n= -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
      rw [readN];exact (vals q).2.1
    · exact (gram q (C.chart q q) ((C.chart q).map_source (C.memSource q))).2
  have pv(q:OrbitSpace H.flow H.outside) :
      ContinuousAt ((fun p=>(G.S p).p)∘(C.chart q).symm) (C.chart q q) ∧
        ContinuousAt ((fun p=>(G.S p).n)∘(C.chart q).symm) (C.chart q q) := by
    have hp : (fun p=>(G.S p).p)=po := funext (fun p=>(vals p).1)
    have hn : (fun p=>(G.S p).n)=N := funext (fun p=>(vals p).2.1)
    rw [hp,hn]
    exact ⟨(jets q).1.continuousAt,(jets q).2.1.continuousAt⟩
  obtain ⟨dc,wc⟩ :=
    actual_Gauss_the_very_same_real_dirac_geometry_from_its_two_original_sections_is_continuous_in_its_measured_defect_and_coercivity_without_any_choice_of_a_smooth_slot
      H D σo σ os hs n un la C ori θ _ _ E₀ Z G K rooms ss
        (fun r=>(sm r).1) (fun r=>(sm r).2) C.metricPositive cm pv
  let J := actual_Gauss_the_same_original_measured_book_with_its_two_marked_scalar_jets_constructs_its_own_global_first_geometry
    C (fun q=>(sm q).1) (fun q=>(sm q).2) G K ks kt k2 po N
    (fun q=>⟨(vals q).1,(vals q).2.1⟩) jets
  obtain ⟨o,signRead,signUnit,signCenter⟩ :=
    actual_spin_the_same_original_Gauss_section_itself_constructs_its_oriented_Komar_book_with_the_literal_Gauss_coframe_sign_at_every_marked_center
      H D σo σ os hs n un la C P pl θ ori G (fun q=>(vals q).2.2) ss
      (fun q=>(sm q).1) (fun q=>(sm q).2) cm
  have np (q:OrbitSpace H.flow H.outside) : 0<(G.S q).n := by
    rw [(vals q).2.1]
    exact (contact q).1
  exact ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,book,gram,jets,dc,wc,np,sm,J.val,J.property,o,signRead,signUnit,signCenter⟩

#print axioms the_same_two_actual_original_slices_supply_the_one_komar_oriented_Gauss_book_its_Killing_first_geometry_and_all_four_original_harmonic_Maxwell_rows_together
end
end EMClassification.Tod3.Recovery
