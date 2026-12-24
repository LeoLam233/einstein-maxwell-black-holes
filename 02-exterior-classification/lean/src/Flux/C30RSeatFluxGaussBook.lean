import TOD2_FORWARD_KN_ACTUAL_TWO_REAL_C30R_SECTIONS_WITH_THEIR_OWN_TRUE_NORMAL_MAXIMALITY_AND_CONTACT_BOUND_CONSTRUCT_ONE_FULL_UNREFLECTED_PAIRED_DIRAC_GEOMETRY_AND_ACTUAL_KILLING_DERIVATIVES_M177
import _native_ldh_flux_15.C30RSeatFluxGaussProduct
import _native_ldh_flux_15.C30RSeatFluxGaussRaw
import TOD2_FORWARD_KN_ACTUAL_THE_SINGLE_TRUE_FINAL_SECTION_NORMAL_AND_ORIGINAL_ADM_ERNS_T_MASS_REGISTER_THE_CONTACT_BOUND_AND_LAPSE_DERIVATIVES_ON_A_H34E87E1B1A_M154

/-!
The actual pre-rigidity section register of M177 pays the closed
geometric and coercivity scalars used by the compactness proof.
Each possible pointwise source room is accepted with its original
normal and both old fields; no smooth selection of witnesses and
no separate geometry or means of normalizing a new Maxwell field
enter here.
-/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
  SpinEnd ChartCovariance StationaryRicci StationaryRotation StationaryTransform
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel
local notation "GMat" => Matrix Ix3 Ix3 ℝ

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_Gauss_the_one_original_selected_point_slot_produces_its_true_native_physical_room_and_registers_its_own_mass_without_reselecting_the_slot
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os : ∀q,H.actualOrbitProjection (σo q)=q) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (no : (q:OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un : ∀q,H.g (σo q).val (no q) (no q)= -1)
    (lap : ∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (no q))∈Ioo (0:ℝ) 1)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (ori : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (q : OrbitSpace H.flow H.outside) (θ : ℝ)
    (S₀ : ActualPairSlot) (K₀ : GMat) (Ef X db : V3) (β : ℝ)
    (point : KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q S₀ K₀ Ef X db β) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let α:=D.a⁻¹
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun z:E=>(restMassActualProductChartRead W e α z).val
    let κ:=fun p=>(σ p).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let Z:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let Ω₀:=fun x=>(knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ x).1
    let m:=knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ met q y) →
    Nonempty (ActualGaussOnePhysicalProductRoom C q s met (fun x=>(Z x).1) (fun x=>(Z x).2) Ω₀ m S₀) ∧
      S₀.m=m q := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e α W s κ met Z Ω₀ m ss ec ei cm
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
  let r:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
  let pt:H'.outside:=⟨(σ q).val,r.symm ▸ (σ q).property⟩
  obtain ⟨P,pq,pr,hy,rot,safe,_,book⟩:=point
  let Er:=knActualRawPhysicalMarkedErnst H D∘s
  let U:=originalU Er
  let t:=Real.pi/2
  let a:=fun x=>α*D.electric x
  let b:=fun x=>α*D.magnetic x
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Φ:=fun z:E=>c*P.originalPhi a b z
  let F:=actualRecoveryNativeOriginalComplexTensor s T (actualOrientedDual D.orientation H.g T)
  let K:=P.originalCorrected a b
  let w:=actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U t)
  let G:=registeredAngleMetric P.metric U (fun _=>w) t
  let First:=registeredAngleFirst U Φ F K (fun _=>w) t
  let Second:=readRealTwo (registeredAngleSecond U K (fun _=>w) t)
  let Ω:=actualRecoveryPrescribedNativeSpatialCurvature w U K
  let μ:=fun z:E=>(1+P.metric z 0 0)/(2*registeredAngleD U t z)
  let ι:=restTimeWrittenSlice 0
  let y:=e q
  let z:=ι y
  let V:=P.dom∩restActualGraphProjection ⁻¹' e.target
  have op:IsOpen V:=rot.ernst.isOpen.inter (e.open_target.preimage restActualGraphProjection.continuous)
  have zV:z∈V:=by
    refine ⟨hy,?_⟩
    change restActualGraphProjection (restTimeWrittenSlice 0 y)∈e.target
    rw [rest_actual_graph_projection_slice]
    exact e.map_source (C.memSource q)
  have cert(v:E)(hv:v∈V) :=
    actual_Gauss_every_registered_original_room_of_the_same_G_before_any_zero_cost_has_the_literal_physical_metric_both_first_Maxwell_forms_and_the_same_curvature_and_mass
      H D σo σ os no un lap C ori q θ ss ec ei P pq pr rot safe v hv.1 hv.2
  have prices:=actual_Gauss_the_true_original_Ernst_room_pays_its_full_smooth_pre_rigidity_metric_first_Hodge_pair_curvature_and_mass
    P.dom P.metric Er Φ F K rot safe
  have conn:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart
    P.dom P.metric Er Φ F K rot safe
  let sc:=fun p:OrbitSpace H.flow H.outside=>(D.product.symm (σ p)).1
  have sw:= (rest_mass_actual_original_graph_global_product_smooth_both_ways D.product sc
    (contMDiff_fst.comp (D.productInverseSmooth.comp ss)) D.productSmooth D.productInverseSmooth).1
  have vread (x : SpaceModel) (hx : ι x∈V) :=
    kn_actual_on_the_original_zero_section_all_three_spatial_product_columns_are_the_derivatives_of_the_same_given_section_itself H D σ sec e x
      ((((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
        (rest_mass_actual_product_chart_read_smooth W e α sw ei) (ι x) hx.2).contMDiffAt
          ((e.open_target.preimage restActualGraphProjection.continuous).mem_nhds hx.2)).mdifferentiableAt (by simp))
  have μvalue (x : SpaceModel) (hx : ι x∈V) : μ (ι x)=m (e.symm x) := by
    have same:s (ι x)=(κ∘e.symm) x:=(vread x hx).1
    have e := (cert (ι x) hx).2.2.2.2.2
    change μ (ι x)=
      (1+H.g (s (ι x)) (α • H.T (s (ι x))) (α • H.T (s (ι x))))/
        (2*Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D (s (ι x)))/2) t)) at e
    rw [same] at e
    exact e
  have grams (x:SpaceModel) (hx:ι x∈V) : C.metric q x=restMassPhysicalSpatialBlock G (ι x) := by
    obtain ⟨p,leg⟩:=vread x hx
    change s (ι x)=(κ∘e.symm) x at p
    rw [cm x]
    ext i j
    calc
      _=restMassActualNativeSpacetimeTensorPull s met (ι x) i.succ j.succ := by
        change met ((κ∘e.symm) x) (mfderiv NativeSpaceModel STModel (κ∘e.symm) x (endUnitAxis i))
          (mfderiv NativeSpaceModel STModel (κ∘e.symm) x (endUnitAxis j))=
            met (s (ι x)) (mfderiv NativeSpaceTimeModel STModel s (ι x) (eAxis i.succ))
              (mfderiv NativeSpaceTimeModel STModel s (ι x) (eAxis j.succ))
        rw [leg i,leg j,p]
        rfl
      _=_ := congrArg (fun Q : FourMatrix=>Q i.succ j.succ) (cert (ι x) hx).1
  have measured : KnActualAllPhysicalDiracRowsInTheSameTrueOriginalSource S₀ K₀ Ef X db β (μ z)
      G (readRealTwo First) Second Ω (knActualOriginalReducedSecondPotential Er) z := book
  have chosen := actual_Gauss_the_same_pre_rigidity_native_slot_reads_all_four_covariant_tensor_norms_with_its_own_real_normal_and_shape_correction
    S₀ K₀ Ef X db β (μ z) G (readRealTwo First) Second Ω (knActualOriginalReducedSecondPotential Er) z measured
    (cert z zV).2.2.2.2.1
  have mZ : S₀.m=μ z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,mrow,_⟩:=measured
    exact mrow
  have mQ : μ z=m q := (μvalue y zV).trans (congrArg m (e.left_inv (C.memSource q)))
  refine ⟨⟨{
    roomDomain:=V,openRoom:=op,mark:=zV,within:=inter_subset_right,
    g:=G,F:=readRealTwo First,B:=readImagTwo First,C:=Ω,μ:=μ,
    metric:=fun v hv=>(cert v hv).1,electric:=fun v hv=>(cert v hv).2.1,
    magnetic:=fun v hv=>(cert v hv).2.2.1.1,curvature:=fun v hv=>(cert v hv).2.2.2.1,
    mass:=μvalue,roomGram:=grams,
    gSmooth:=fun i j=>(prices.1 i j).mono inter_subset_left,
    FSmooth:=fun i j=>(prices.2.2.1 i j).mono inter_subset_left,
    BSmooth:=fun i j=>(prices.2.2.2.1 i j).mono inter_subset_left,
    CSmooth:=fun i j=>(prices.2.2.2.2.1 i j).mono inter_subset_left,
    μSmooth:=prices.2.2.2.2.2.mono inter_subset_left,
    lorentz:=fun v hv=>prices.2.1 v hv.1,
    connection:=fun v hv=>conn.2.2 v hv.1,
    skew:=fun v hv=>(cert v hv).2.2.2.2.1,
    atMark:=?_ }⟩,mZ.trans mQ⟩
  let L:=actualRecoveryNativeSpatialFrameBlock (knActualNativeHorizontalSpinTetrad G z)
  have star : physicalPointDual (G z) (readRealTwo First z) 1=readImagTwo First z :=
    ((cert z zV).2.2.1.2).symm.trans (cert z zV).2.2.1.1
  exact ⟨L,chosen.1,chosen.2.1,chosen.2.2.1,by simpa only [star] using chosen.2.2.2.1,chosen.2.2.2.2⟩

theorem actual_Gauss_the_very_same_real_dirac_geometry_from_its_two_original_sections_is_continuous_in_its_measured_defect_and_coercivity_without_any_choice_of_a_smooth_slot
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os : ∀q,H.actualOrbitProjection (σo q)=q) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (no : (q:OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un : ∀q,H.g (σo q).val (no q) (no q)= -1)
    (lap : ∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (no q))∈Ioo (0:ℝ) 1)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (ori : KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ : ℝ) (t R : OrbitSpace H.flow H.outside→ℝ) (E₁ Z : RestActualSpatialDivergenceField C)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E₁ Z) (K : OrbitSpace H.flow H.outside→GMat)
    (rooms : ∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun p=>(σ p).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀ q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀ q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀ q y,y∈(C.chart q).target→0<(C.metric q y).det) →
    (∀ q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C κ met q y) →
    (∀ q,let e:=C.chart q; let y:=e q
      ContinuousAt ((fun p=>(G.S p).p)∘e.symm) y ∧ ContinuousAt ((fun p=>(G.S p).n)∘e.symm) y) →
    Continuous (fun q=>defectQuadratic (G.S q)) ∧ Continuous (fun q=>commonDefectWeight (G.S q)) := by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met ss sc si positive cm scalar
  let m:=knActualOriginalCanonicalMassOfTheTrueHorizontalSection H D σ
  let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
  let sc₀:=fun q:OrbitSpace H.flow H.outside=>(D.product.symm (σ q)).1
  have ws:ContMDiff (RModel.prod CutModel) STModel ∞ W :=
    (rest_mass_actual_original_graph_global_product_smooth_both_ways D.product sc₀
      (contMDiff_fst.comp (D.productInverseSmooth.comp ss)) D.productSmooth D.productInverseSmooth).1
  let F0:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
  let Ω0:=fun x=>(knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ x).1
  have e (q:OrbitSpace H.flow H.outside) :=
    actual_Gauss_the_one_original_selected_point_slot_produces_its_true_native_physical_room_and_registers_its_own_mass_without_reselecting_the_slot
      H D σo σ os sec no un lap C ori q θ (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q) (rooms q) ss (sc q) (si q) (cm q)
  exact actual_Gauss_the_same_genuine_stationary_product_and_its_original_rooms_force_one_continuous_geometric_defect_and_coercivity_on_the_native_orbit
    H W D.a⁻¹ ws C sc si positive met (fun x=>(F0 x).1) (fun x=>(F0 x).2) Ω0 m G.S
    (fun q=>(e q).2) scalar (fun q=>Classical.choice (e q).1)

theorem actual_Gauss_the_two_real_original_sections_produce_one_true_physical_book_with_continuous_defect_and_weight_and_every_registered_field_of_the_same_Killing_first_jet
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
      ) ∧ Continuous (fun q=>defectQuadratic (G.S q)) ∧ Continuous (fun q=>commonDefectWeight (G.S q)) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  classical
  intro κ κo met R Ω B b V po N m unit orth contact maxc so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,jets⟩ :=
    kn_actual_two_genuine_original_sections_with_only_the_original_geometric_positive_lapse_bound_and_the_true_maximal_scalar_construct_the_entire_unreflected_physical_paired_Dirac_Gauss_book_and_its_Killing_threshold_first_jet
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
  have hp : (fun q=>(G.S q).p)=po := funext (fun q=>(vals q).1)
  have hn : (fun q=>(G.S q).n)=N := funext (fun q=>(vals q).2.1)
  have pv (q:OrbitSpace H.flow H.outside) :
      ContinuousAt ((fun p=>(G.S p).p)∘(C.chart q).symm) (C.chart q q) ∧
        ContinuousAt ((fun p=>(G.S p).n)∘(C.chart q).symm) (C.chart q q) := by
    rw [hp,hn]
    exact ⟨(jets q).1.continuousAt,(jets q).2.1.continuousAt⟩
  have cont :=
    actual_Gauss_the_very_same_real_dirac_geometry_from_its_two_original_sections_is_continuous_in_its_measured_defect_and_coercivity_without_any_choice_of_a_smooth_slot
      H D σo σ os hs n un la C ori θ _ _ E₀ Z G K rooms ss
        (fun q=>(sm q).1) (fun q=>(sm q).2) C.metricPositive cm pv
  exact ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,jets,cont.1,cont.2⟩

#print axioms actual_Gauss_the_two_real_original_sections_produce_one_true_physical_book_with_continuous_defect_and_weight_and_every_registered_field_of_the_same_Killing_first_jet

#print axioms actual_Gauss_the_one_original_selected_point_slot_produces_its_true_native_physical_room_and_registers_its_own_mass_without_reselecting_the_slot
#print axioms actual_Gauss_the_very_same_real_dirac_geometry_from_its_two_original_sections_is_continuous_in_its_measured_defect_and_coercivity_without_any_choice_of_a_smooth_slot
end
end EMClassification.Tod3.Recovery

