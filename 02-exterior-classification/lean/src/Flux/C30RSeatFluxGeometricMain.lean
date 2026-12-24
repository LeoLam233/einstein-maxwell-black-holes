import _native_ldh_flux_15.C30RSeatFluxPhysicalSign
import _native_ldh_flux_15.C30RSeatFluxCoercivity
import _native_ldh_flux_15.C30RSeatFluxFaceLimit
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_SPACELIKE_SECTION_AND_ITS_EXACT_INTRINSIC_GRAM_PAY_THE_FULL_WRITTEN_METRIC_POSITIVITY_SYMMETRY_AND_ALL_TRUE_SCALAR_JET_COORDINATE_REGISTRATION_RAW_M115

/-! Full scalar comparison on a given actual C30R maximal-section pair:
the same original intrinsic energy, nonnegative weak remainder, its two
equality branches, compact coercivity without smooth frames, and actual
face/ADM trace registration. The genuine sections and boundary approach
jets are not asserted to have already been produced by this module. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinEnd SpatialChartCovariance
open PairedGeometry SpinEnd Recovery EMClassification.PairedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Both ends of §7 use the original points q and the very same physical
slots. Inner limits are one-sided limits through q, not a zero-lapse point
inside the orbit manifold. The marked ADM asymptotics are ordinary geometric
jets and a uniform small-tilt estimate, never a flux-limit premise. -/
def GeometricallySignedEndLaws {Q:Type*} [TopologicalSpace Q] {C:ActualSpatialMetricAtlas Q}
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) : Prop :=
  (∀(F:Filter Q)(ν:Q→V3)(v w:Q→ℝ)(ν₀ e₀ X₀:V3)(m a j e₁ b₁ mag b₀ u:ℝ),
    0<m → Tendsto (fun q=>(G.S q).m) F (𝓝 m) →
    Tendsto (fun q=>(G.S q).a) F (𝓝 a) → Tendsto (fun q=>(G.S q).j) F (𝓝 j) →
    Tendsto (fun q=>(G.S q).n) F (𝓝 0) →
    Tendsto (fun q=>(G.S q).E₁) F (𝓝 (e₁ • ν₀)) →
    Tendsto (fun q=>(G.S q).B₁) F (𝓝 (b₁ • ν₀)) →
    Tendsto (fun q=>(G.S q).magnetic) F (𝓝 (mag • ν₀)) →
    Tendsto G.fE F (𝓝 e₀) → Tendsto G.X F (𝓝 X₀) → Tendsto G.b F (𝓝 b₀) →
    Tendsto ν F (𝓝 ν₀) → Tendsto v F (𝓝 u) → Tendsto w F (𝓝 u) →
    Tendsto (fun q=>dot3 (ν q) (testCurrent (G.S q) (G.fE q) (G.X q) (G.b q) (v q) (w q))) F (𝓝 0)) ∧
  (let d:=fun (f:Q→ℝ) (q:Q)=>actualNativeFrameD (C.metric q) (f ∘ (C.chart q).symm) (C.chart q q)
   ∀(F:Filter Q)(Λ η v w:Q→ℝ)(ν:Q→V3)(H:ℝ),1≤H →
    Tendsto Λ F atTop → Tendsto (fun q=>Λ q*(η q)^2) F (𝓝 0) →
    (∀ᶠq in F,PhysicalPotGradSmallTiltAt (G.S q) (G.fE q) (G.X q)
      (d Λ q) (d (fun y=>(G.S y).p) q) (d G.b q) (d (fun y=>(G.S y).a) q)
      (d (fun y=>(G.S y).j) q) (Λ q) (G.b q) (η q) H) →
    Tendsto (fun q=>(v q)^2-Λ q) F (𝓝 0) → Tendsto (fun q=>(w q)^2) F (𝓝 0) →
    (∀ᶠq in F,sq3 (ν q)=1) →
    (∀ᶠq in F,(G.S q).t*((v q)^2+(w q)^2)≤(v q)^2-(w q)^2) ∧
    Tendsto (fun q=>testCurrent (G.S q) (G.fE q) (G.X q) (G.b q) (v q) (w q)-
        (2:ℝ) • d Λ q) F (𝓝 0) ∧
    Tendsto (fun q=>dot3 (ν q) (testCurrent (G.S q) (G.fE q) (G.X q) (G.b q) (v q) (w q))-
        2*dot3 (ν q) (d Λ q)) F (𝓝 0))

theorem geometrically_signed_end_laws_for_the_same_book {Q:Type*} [TopologicalSpace Q] {C:ActualSpatialMetricAtlas Q}
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) : GeometricallySignedEndLaws G := by
  constructor
  · intro F ν v w ν₀ e₀ X₀ m a j e₁ b₁ mag b₀ u mpos ml al jl nl e1l b1l m2l el xl bl nul vl wl
    exact (inward_face_trace_from_genuine_fields (F:=F) G.S G.fE G.X ν G.b v w
      ν₀ e₀ X₀ m a j e₁ b₁ mag b₀ u mpos ml al jl nl e1l b1l m2l el xl bl nul vl wl).2.2.2
  · intro d F Λ η v w ν H h far rate raw vl wl unit
    exact physical_potgrad_gives_the_two_switched_outer_fluxes (F:=F) G.S G.fE G.X (d Λ) (d (fun y=>(G.S y).p)) (d G.b)
      (d (fun y=>(G.S y).a)) (d (fun y=>(G.S y).j)) ν Λ G.b η v w H h far rate raw vl wl unit

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_original_orbit_inhabited_for_signed_flux (H:ClassificationInput (M:=M) (S:=S)) :
    Nonempty (OrbitSpace H.flow H.outside) := by
  obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  exact ⟨H.actualTailQuotient ⟨x,hx⟩⟩

theorem two_genuine_original_sections_produce_the_scalar_comparison_equality_and_all_paper_signed_trace_laws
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
      (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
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
    kn_actual_two_genuine_original_sections_with_only_the_original_geometric_positive_lapse_bound_and_the_true_maximal_scalar_construct_the_entire_unreflected_physical_paired_Dirac_Gauss_book_and_its_Killing_threshold_first_jet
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
  refine ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,point,?_,geometrically_signed_end_laws_for_the_same_book G,?_⟩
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

#print axioms geometrically_signed_end_laws_for_the_same_book
#print axioms two_genuine_original_sections_produce_the_scalar_comparison_equality_and_all_paper_signed_trace_laws
end
end EMClassification.Tod3.C30RSeatFlux
