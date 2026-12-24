import _native_ldh_flux_15.C30RSeatFluxParitySurface
import _native_ldh_flux_15.C30RSeatFluxMarkedSections
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix SpatialChartCovariance Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


def ActualSelectedSectionHasItsOrientationFreeMeasuredOutgoingScalarLaw
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot)(e X:OrbitSpace H.flow H.outside→V3)(b:OrbitSpace H.flow H.outside→ℝ):Prop:=
  ∀(mp:0<D.sameADMMass){R₀:ℝ}{k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k),
  ∀{I U:Type*}[MeasurableSpace U](m:Measure U)[IsFiniteMeasure m]{base:Filter I}
    (y:I×U→SpaceModel)(ν:I×U→V3)(frame:I×U→SpinRealMatrix)(v w:I×U→ℝ)(A:ℝ),
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let f:=base ×ˢ (⊤:Filter U)
    let q:=fun j=>k.symm (y j)
    let g:=originalSelectedHarmonicMetric C k
    let Q:=fun j=>(originalSelectedHarmonicTriad C k (y j)).transpose
    let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let F₀:=fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU E₀ z))
    let γ:=fun z=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z)
    let area:=fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (frame j)
    let err:=fun j=>dot3 (ν j) (testCurrent (S₀ (q j)) (e (q j)) (X (q j)) (b (q j)) (v j) (w j))-
      2*dot3 (Q j *ᵥ ν j) (actualNativeFrameD g L (y j))
    Tendsto (fun j=>‖y j‖) f atTop →
    (∀ᶠj in f,ActualGraphOnMeasuredOpticalMetric (γ (y j)) (g (y j)) (L (y j)) (S₀ (q j)).n
       (Q j *ᵥ X (q j)) A ‖D.sameADMMass⁻¹ • y j‖) →
    (∀ᶠj in f,(frame j).transpose*(frame j)=1) → (∀ᶠj in f,sq3 (ν j)=1) →
    Tendsto (fun j=>(v j)^2-L (y j)) f (𝓝 0) → Tendsto (fun j=>(w j)^2) f (𝓝 0) →
    (∀ᶠi in base,AEStronglyMeasurable (fun a=>area (i,a)*err (i,a)) m) →
    (∀ᶠj in f,(S₀ (q j)).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
      Tendsto err f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun a=>area (i,a)*err (i,a)) m) ∧
      Tendsto (fun i=>∫a,area (i,a)*err (i,a) ∂m) base (𝓝 0) 

theorem actual_common_section_identifications_imply_its_entire_orientation_free_outgoing_law
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot)(K:OrbitSpace H.flow H.outside→M3)
    (e X db:OrbitSpace H.flow H.outside→V3)(b:OrbitSpace H.flow H.outside→ℝ)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (S₀ q) (K q) (e q) (X q) (db q) (b q)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p, let h:=C.metric p (C.chart p p)
      (∀i j,h i j=h j i) ∧ (∀z:Tangent,z≠0→0<spinPhysicalQuadratic h z)) →
    ActualSelectedSectionHasItsOrientationFreeMeasuredOutgoingScalarLaw H D C θ S₀ e X b :=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro sm si gram mp R₀ k mark I U _ m _ base y ν frame v w A
  exact the_same_original_geometry_gives_its_integrated_outgoing_scalar_law_in_every_genuine_ADM_chart_orientation
    H D mp mark σ sec C θ S₀ K e X db b book m y ν frame v w A sm si gram

theorem two_original_genuine_maximal_graphs_give_their_same_scalar_comparison_and_outgoing_flux_in_any_actual_ADM_orientation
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
      ActualSelectedSectionHasItsOrientationFreeMeasuredOutgoingScalarLaw H D C θ G.S G.fE G.X G.b ∧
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
  refine ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,measured,point,?_,geometrically_signed_end_laws_for_the_same_book G,
    actual_common_section_identifications_imply_its_entire_orientation_free_outgoing_law H D σ hs C θ G.S K G.fE G.X G.db G.b measured
      (fun q=>(sm q).1) (fun q=>(sm q).2) (fun q=>gram q (C.chart q q) ((C.chart q).map_source (C.memSource q))),?_⟩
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


#print axioms two_original_genuine_maximal_graphs_give_their_same_scalar_comparison_and_outgoing_flux_in_any_actual_ADM_orientation
end
end EMClassification.Tod3.C30RSeatFlux
