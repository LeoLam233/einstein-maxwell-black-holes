import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_TRUE_FINAL_SECTION_NORMAL_AND_ORIGINAL_ADM_ERNS_T_MASS_REGISTER_THE_CONTACT_BOUND_AND_LAPSE_DERIVATIVES_ON_A_H34E87E1B1A_M154
import TOD2_FORWARD_KN_ACTUAL_FROM_THE_SAME_PHYSICAL_SPACELIKE_SECTION_AND_NORMAL_ITS_IMMERSION_MAXIMAL_SCALAR_IN_THE_PAPER_CHART_AND_THE_TRUE_SIGNED_DIRAC_ORBIT_CHART_ARE_IDENTICAL_AT_EACH_POINT_M117
import TOD2_FORWARD_KN_ACTUAL_ANY_GENUINE_ADM_ERNS_T_ROOM_ON_ONE_FIXED_TRUE_SECTION_PAYS_THE_ORIGINAL_AMBIENT_CONNECTION_AND_METRIC_SYMMETRY_AT_ITS_ACTUAL_ZERO_CLOCK_POINT_IN_THE_NATIVE_MANIFOLD_CHART_M112
import TOD2_FORWARD_KN_ACTUAL_FROM_THE_TWO_ORIGINAL_SECTIONS_THE_TRUE_PHYSICAL_GLOBAL_DIRAC_FIELDS_RECEIVE_THEIR_FULL_NATIVE_PAIRED_GAUSS_AND_KILLING_H11AF68A095_M151
import TOD2_FORWARD_KN_ACTUAL_THE_CANONICAL_HORIZONTAL_GAUSS_SLOTS_FROM_THE_REAL_ERNS_T_ROOM_ARE_EXACTLY_ONE_GLOBAL_UNREFLECTED_DIRAC_GEOMETRY_AND_RE_HD9B5BD39AD_M150
namespace EMClassification.Tod3.Recovery
open PairedGeometry SpinEnd EMClassification.PairedFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_two_genuine_original_sections_with_only_the_original_geometric_positive_lapse_bound_and_the_true_maximal_scalar_construct_the_entire_unreflected_physical_paired_Dirac_Gauss_book_and_its_Killing_threshold_first_jet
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
      ∀q,let e:=C.chart q
        let h:=C.metric q
        let y:=e q
        let S:=G.S q
        let X:=G.X q
        let E₁:=G.fE q
        let β:=G.b q
        ContDiffAt ℝ ∞ (po∘e.symm) y ∧ ContDiffAt ℝ ∞ (N∘e.symm) y ∧
          actualNativeFrameD h (po∘e.symm) y=S.n • E₁-cross3 X S.magnetic ∧
          actualNativeFrameD h (N∘e.symm) y=S.p • E₁-matrixAt (K q) X-β • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-(S.n/2) • cross3 X S.c:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  classical
  intro κ κo met R Ω B b V po N m unit orth contact maxc so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,originalOrientation,pl,marks,cm,er,zr,_,_,rooms⟩:=
    kn_actual_the_two_original_sections_already_pay_all_native_scalar_curvature_and_Dirac_fields_in_the_same_global_Gauss_book_whenever_their_true_lapse_and_mean_curvature_conditions_hold H D σo σ os hs n un la charts mem θ so ss cc ci p₀ p₁
  let slot(q:OrbitSpace H.flow H.outside):=KnActualPairedDiracSectionPoint (C.metric q (C.chart q q)) (E₀.vector q (C.chart q q)).ofLp
    (Z.vector q (C.chart q q)).ofLp (E₀.divergence q) (Z.divergence q) (actualNativeFullScalarCurvature (C.metric q) (C.chart q q)) (po q) (N q)
  let rows(q:OrbitSpace H.flow H.outside)(d:slot q):Prop:=
    let e:=C.chart q
    let h:=C.metric q
    let y:=e q
    ContDiffAt ℝ ∞ (po∘e.symm) y ∧ ContDiffAt ℝ ∞ (N∘e.symm) y ∧
      actualNativeFrameD h (po∘e.symm) y=d.S.n • d.Ef-cross3 d.X d.S.magnetic ∧
      actualNativeFrameD h (N∘e.symm) y=d.S.p • d.Ef-matrixAt d.K d.X-d.b • d.S.magnetic-pRaw d.S.a d.S.j d.S.E₁ d.S.B₁-(d.S.n/2) • cross3 d.X d.S.c
  have one(q:OrbitSpace H.flow H.outside):∃d:slot q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q d.S d.K d.Ef d.X d.db d.b ∧ rows q d:=by
    let e:=C.chart q
    let y₀:=e q
    let ι:=restTimeWrittenSlice 0
    let y:=ι y₀
    let α:=D.a⁻¹
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun v:E=>(restMassActualProductChartRead W e α v).val
    have ec:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target:=by
      rcases marks q with a|a
      · change ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target
        rw [a];exact ⟨cc q,ci q⟩
      · have zz:=kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product H W (charts q) α (cc q) (ci q)
        change ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target
        rw [a];exact ⟨zz.2.2.1,zz.2.2.2.1⟩
    obtain ⟨N₀,_,read,ctr,src,safe,pos,_,_,_,_,get⟩:=rooms q
    have ht:y₀∈e.target:=e.map_source (C.memSource q)
    have eq:e.symm y₀=q:=e.left_inv (C.memSource q)
    have gen:=( kn_actual_the_scalar_lapse_and_mass_of_the_same_true_normalized_section_are_the_native_lapse_and_mass_on_an_entire_original_Ernst_room_germ_before_differentiation H D σ hs ν e ss ec.1 ec.2 unit orth contact _ N₀ read _ _ _ src safe pos y₀ ht ctr)
    obtain ⟨ng,_,_,bound,imp⟩:=gen
    obtain ⟨sb,conn⟩:=( kn_actual_one_given_Ernst_room_produces_the_native_physical_ambient_metric_connection_at_the_event_of_the_original_section_and_the_same_chart_point_without_geometric_certificates H D σ hs e ss ec.1 ec.2 _ N₀ read _ _ _ src safe)
    have conn₀:=conn y₀ ht ctr
    rw [eq] at conn₀
    have cs:ContMDiff CutModel STModel ∞ κ:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
    have trans:=( kn_actual_the_single_physical_horizontal_immersion_keeps_its_true_maximal_gauge_when_its_spatial_mark_is_chosen_to_register_the_same_original_Hodge_orientation met sb κ cs ν orth p₁ (charts q) e q (mem q) (marks q) (cc q) (ci q) conn₀)
    have mx:=trans.trans (maxc q)
    have native:=imp (by
      change actualGraphImmersionMaximalGauge (coordTensor met (κ (e.symm y₀))) ((extChartAt STModel (κ (e.symm y₀)))∘κ∘e.symm) (fun a:SpaceModel=>chartForward (κ (e.symm y₀)) (κ (e.symm a)) (ν (e.symm a))) y₀=0
      rw [eq];exact mx)
    obtain ⟨d,rep,ps,ns,dp,dn⟩:=get bound native
    have value:=(ng.self_of_nhds.trans (congrArg N eq))
    have pov:(po∘e.symm) y₀=po q:=congrArg po eq
    let U₀:=originalU (knActualRawPhysicalMarkedErnst H D∘s)
    let G₀:=registeredAngleMetric N₀.metric U₀ (fun _=>actualRecoveryNativeGaugeFromOldMetric N₀.metric (registeredAngleD U₀ (Real.pi/2))) (Real.pi/2)
    have dg : fderiv ℝ ((restMassTrueGraphLapse G₀)∘ι) y₀=fderiv ℝ (N∘e.symm) y₀ := ng.fderiv_eq
    have first:actualNativeFrameD (C.metric q) ((restMassTrueGraphLapse G₀)∘ι) y₀=actualNativeFrameD (C.metric q) (N∘e.symm) y₀:=by
      simp only [actualNativeFrameD,actualNativeFrameCovector,actualNativeScalarAxisDifferential,normCutSpatialPartial,dg]
    rw [first] at dn
    let u : slot q := {
      S := d.S
      Ef := d.Ef
      X := d.X
      db := d.db
      b := d.b
      divE := d.divE
      divc := d.divc
      K := d.K
      oldPotential := d.oldPotential.trans pov
      oldLapse := d.oldLapse.trans value
      electric := d.electric
      rotation := d.rotation
      mix := d.mix
      dbExact := d.dbExact
      divExact := d.divExact
      divCurvatureZero := d.divCurvatureZero
      electricStarDiv := d.electricStarDiv
      gauss := d.gauss
      Ksym := d.Ksym
      Ktrace := d.Ktrace
      Ksq := d.Ksq }
    exact ⟨u,rep,ps,ns.congr_of_eventuallyEq ng.symm,dp,dn⟩
  choose ds found using one
  let G:=knActualTheWholeUnreflectedSpinGeometryOfTheNativeOriginalSection E₀ Z po N ds
  let K:=fun q=>(ds q).K
  obtain ⟨vals,sy,tr,sq⟩:=kn_actual_the_one_original_unreflected_Dirac_geometry_retains_its_actual_mass_potential_lapse_and_the_full_symmetric_trace_free_Killing_second_fundamental_form_before_any_spin_rigidity E₀ Z po N ds
  exact ⟨C,P,E₀,Z,G,K,originalOrientation,pl,marks,cm,er,zr,vals,sy,tr,sq,fun q=>(found q).1,fun q=>(found q).2⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_genuine_original_sections_with_only_the_original_geometric_positive_lapse_bound_and_the_true_maximal_scalar_construct_the_entire_unreflected_physical_paired_Dirac_Gauss_book_and_its_Killing_threshold_first_jet
