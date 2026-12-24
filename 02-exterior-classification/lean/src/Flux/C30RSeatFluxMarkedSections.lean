import _native_ldh_flux_15.C30RSeatFluxMarkedGeometry
import _native_ldh_flux_15.C30RSeatFluxGeometricMain
import _native_ldh_flux_15.C30RSeatFluxActualSlot

/-! All four measured Maxwell derivatives are now outputs of both true graphs on every actual local source, alongside the global scalar comparison and equality. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinEnd SpatialChartCovariance
open PairedGeometry SpinEnd Recovery EMClassification.PairedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem two_genuine_maximal_sections_give_one_global_comparison_with_the_actual_values_and_all_four_derivatives_in_every_chosen_source
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source) (θ:ℝ):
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
      (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
      OriginalScalarComparison G K ∧ OriginalCompactLaw G K ∧ GeometricallySignedEndLaws G ∧
      ∀J:Set (OrbitSpace H.flow H.outside),IsCompact J →
        ∃c:ℝ,0<c ∧ ∀(v w:OrbitSpace H.flow H.outside→ℝ)(q:OrbitSpace H.flow H.outside),
          q∈J → 0<(v q)^2+(w q)^2 →
          c*((v q)^2+(w q)^2)*defectQuadratic (G.S q)≤scalarBulk G v w q := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel _
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  let _:T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  let _:SecondCountableTopology (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitSecondCountable
  let _:Nonempty (OrbitSpace H.flow H.outside):=actual_original_orbit_inhabited_for_signed_flux H
  let _:LocallyCompactSpace (OrbitSpace H.flow H.outside):=ChartedSpace.locallyCompactSpace SpaceModel _
  intro κ κo met R Ω B b V po N m unit orth contact maximal so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,jets⟩ :=
    flux_maximal_graphs_keep_the_actual_chosen_p_a_j_sources_in_the_native_paired_geometry
      H D σo σ os hs n un la ν charts mem θ unit orth contact maximal so ss cc ci p₀ p₁
  have point:=original_scalar_comparison_of_its_registered_jets po N G K
    (fun q=>⟨(vals q).1,(vals q).2.1⟩) ks kt k2 jets
  let Vp:=actualRecoveryNativeSectionAdaptedProduct H D σ
  have sm (q:OrbitSpace H.flow H.outside) :
      ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source ∧
        ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target := by
    rcases marks q with h|h
    · rw [h]
      exact ⟨cc q,ci q⟩
    · have read:=kn_actual_the_reflected_spatial_orbit_chart_has_the_identical_smooth_native_source_and_is_the_physical_four_dimensional_clock_preserving_reflection_on_the_entire_product
        H Vp (charts q) D.a⁻¹ (cc q) (ci q)
      rw [h]
      exact ⟨read.2.2.1,read.2.2.2.1⟩
  obtain ⟨compat,gram⟩ :=
    kn_actual_every_single_genuine_spacelike_horizontal_section_with_its_registered_intrinsic_metric_already_pays_native_positive_quadratic_Gram_symmetry_and_smooth_scalar_reading_on_every_whole_physical_chart
      H D σ C ss (fun q=>(sm q).1) (fun q=>(sm q).2) p₁ cm
  have sym (q:OrbitSpace H.flow H.outside) (y:SpaceModel) (hy:y∈(C.chart q).target) :
      (C.metric q y).transpose=C.metric q y:=Matrix.ext (fun i j=>(gram q y hy).1 j i)
  have smooth (p q:OrbitSpace H.flow H.outside) :
      ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q) := by
    let U:Set SpaceModel:=C.spinOverlap p q
    have sub:U⊆(C.chart p).target:=fun _ a=>a.1
    have map:MapsTo (C.chart p).symm U (C.chart q).source:=fun _ a=>a.2
    exact contMDiffOn_iff_contDiffOn.mp ((sm q).1.comp (((sm p).2).mono sub) map)
  have ps:=smooth_from_own_center po smooth (fun q=>(jets q).1)
  have ns:=smooth_from_own_center N smooth (fun q=>(jets q).2.1)
  let t:=fun q:OrbitSpace H.flow H.outside=>(4/5:ℝ)*(N q/(po q+2))
  have ts:restActualSpatialWrittenSmooth C t := by
    intro p
    have nz (y:SpaceModel) (_:y∈(C.chart p).target) : po ((C.chart p).symm y)+2≠0 := by
      let q:=(C.chart p).symm y
      change po q+2≠0
      have pq : (G.S q).p=po q := (vals q).1
      rw [←pq]
      exact (zero_lt_one.trans (G.S q).denominator).ne'
    exact contDiffOn_const.mul ((ns p).div ((ps p).add contDiffOn_const) nz)
  let normal:OrbitSpace H.flow H.outside→SpaceTimeModel:=fun q=>ν q
  let normOn:H.actualOutsideOpen→SpaceTimeModel:=fun z=>normal (H.actualOrbitProjection z)
  let η:(z:M)→TVec z:=actualRecoveryExtendDOC H (0:SpaceTimeModel) normOn
  have en(q:OrbitSpace H.flow H.outside):η (κ q)=ν q:=
    (actual_recovery_extended_DOC_read_on_its_physical_source H (0:SpaceTimeModel) normOn (σ q)).trans (congrArg normal (hs q))
  have uη(q:OrbitSpace H.flow H.outside):met (κ q) (η (κ q)) (η (κ q))= -1:=by rw [en];exact unit q
  have oη(q:OrbitSpace H.flow H.outside)(v:TangentSpace CutModel q):met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0:=by rw [en];exact orth q v
  have lη(q:OrbitSpace H.flow H.outside):0< -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q)):=by rw [en];exact (contact q).1
  have measured(q:OrbitSpace H.flow H.outside):
      ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q):=by
    apply true_original_marked_field_components_and_four_correct_derivatives_share_the_same_chamber H D σ hs C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q) η (rooms q) ss (sm q).1 (sm q).2 uη oη lη
    · change (G.S q).n= -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
      rw [en];exact (vals q).2.1
    · exact (gram q (C.chart q q) ((C.chart q).map_source (C.memSource q))).2
  refine ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,measured,point,?_,geometrically_signed_end_laws_for_the_same_book G,?_⟩
  · intro v w vs ws pair χ χs χK χn
    exact compact_weak_comparison G K point sym (fun p y hy=>(gram p y hy).2)
      smooth compat ts v w vs ws pair χ χs χK χn
  · intro J Jc
    have pEq:(fun q=>(G.S q).p)=po:=funext (fun q=>(vals q).1)
    have nEq:(fun q=>(G.S q).n)=N:=funext (fun q=>(vals q).2.1)
    have pc:Continuous (fun q=>(G.S q).p):=pEq.symm ▸ rest_mass_actual_written_lapse_continuous C po ps
    have nc:Continuous (fun q=>(G.S q).n):=nEq.symm ▸ rest_mass_actual_written_lapse_continuous C N ns
    exact scalar_lower_on_every_actual_compact G K point pc nc J Jc
      (fun q _=>(contact q).1.trans_eq (vals q).2.1.symm)


#print axioms two_genuine_maximal_sections_give_one_global_comparison_with_the_actual_values_and_all_four_derivatives_in_every_chosen_source
end
end EMClassification.Tod3.C30RSeatFlux
