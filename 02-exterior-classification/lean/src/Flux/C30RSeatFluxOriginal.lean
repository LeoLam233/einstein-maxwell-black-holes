import _native_ldh_flux_15.C30RSeatFluxIngress

/-! C30R §7 eqs. scalar-energy, scalar-lower, including the pointwise equality
cases, with the actual intrinsic metric, raised curvature, and both real
electromagnetic fields. Source assumptions are M177's geometric conditions on
the original and transformed sections, not a free Gauss or positivity book. -/
namespace EMClassification.Tod3.C30RSeatFlux
open PairedGeometry SpinEnd Recovery EMClassification.PairedFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Actual equation, coercivity and saturation of the same scalar current, on its
native center with arbitrary real scalar tests (the comparison needs no spin).
No estimate, sign, defect vanishing or Maxwell/differentiation row appears
as a premise of the C30R source theorem below. -/
def OriginalScalarComparison {Q:Type*} [TopologicalSpace Q]
    {C:ActualSpatialMetricAtlas Q} {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (K:Q→M3) : Prop :=
  ∀ (v w:Q→ℝ) (q:Q), 0<(v q)^2+(w q)^2 →
    let y:=C.chart q q
    let d:=fun f:Q→ℝ=>actualNativeFrameD (C.metric q) (f ∘ (C.chart q).symm) y
    let s:=G.S q
    let e:=G.fE q
    let X:=G.X q
    let b:=G.b q
    let mass:=(v q)^2+(w q)^2
    let bulk:=Ractual s e X (d t) b (v q) (w q) (d v) (d w)
    let div:=switchedDivergence s e X (d t) (d v) (d w) b (v q) (w q)
      (E.divergence q) (Z.divergence q)
    4*(sq3 (d v)+sq3 (d w))+(R q)/2*mass=div+bulk ∧ 0≤bulk ∧
      scalarGradError (v q) (d v) (EPlus s e X b)≤150*bulk ∧
      mass*defectQuadratic s≤(195*commonDefectWeight s)*bulk ∧
      (bulk=0 ↔ K q=0 ∧ s.E₁=0 ∧ s.B₁=0 ∧ s.c=0 ∧
        (if s.t*mass≤(v q)^2-(w q)^2 then
          (2:ℝ) • (d v)=(v q) • e ∧ (2:ℝ) • (d w)=(w q) • (-e)
         else e=0 ∧ d v=0 ∧ d w=0))

/-- Passing from real physical first jets to the native density costs no new
threshold derivative, current, spinor or additional test of the divergence. -/
theorem original_scalar_comparison_of_its_registered_jets
    {Q:Type*} [TopologicalSpace Q] {C:ActualSpatialMetricAtlas Q}
    (p N:Q→ℝ) {R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry (fun q=>(4/5:ℝ)*(N q/(p q+2))) R E Z)
    (K:Q→M3)
    (same : ∀q,(G.S q).p=p q ∧ (G.S q).n=N q)
    (ks : ∀q i j,K q i j=K q j i) (kt : ∀q,(∑i:Ix3,K q i i)=0)
    (k2 : ∀q,matrixSq (K q)=(G.S q).K₂)
    (jets : ∀q,let a:=C.chart q
      let h:=C.metric q
      let y:=a q
      let s:=G.S q
      let X:=G.X q
      let e:=G.fE q
      let b:=G.b q
      ContDiffAt ℝ ∞ (p∘a.symm) y ∧ ContDiffAt ℝ ∞ (N∘a.symm) y ∧
      actualNativeFrameD h (p∘a.symm) y=s.n • e-cross3 X s.magnetic ∧
      actualNativeFrameD h (N∘a.symm) y=s.p • e-matrixAt (K q) X-b • s.magnetic-
        pRaw s.a s.j s.E₁ s.B₁-(s.n/2) • cross3 X s.c) :
    OriginalScalarComparison G K := by
  intro v w q massPos
  let s:=G.S q
  let a:=C.chart q
  let h:=C.metric q
  let y:=a q
  let d:=fun f:Q→ℝ=>actualNativeFrameD h (f∘a.symm) y
  let t:=fun x:Q=>(4/5:ℝ)*(N x/(p x+2))
  let e:=G.fE q
  let X:=G.X q
  let b:=G.b q
  have pval : (p∘a.symm) y=s.p := by
    change p ((C.chart q).symm (C.chart q q))=_
    rw [(C.chart q).left_inv (C.memSource q)]
    exact (same q).1.symm
  have nval : (N∘a.symm) y=s.n := by
    change N ((C.chart q).symm (C.chart q q))=_
    rw [(C.chart q).left_inv (C.memSource q)]
    exact (same q).2.symm
  obtain ⟨pd,nd,dp,dn⟩ := jets q
  have p0 : (p∘a.symm) y+2≠0 := by
    rw [pval]
    exact (zero_lt_one.trans s.denominator).ne'
  have derivative := actual_true_threshold_differential_from_lapse_and_potential h
    (p∘a.symm) (N∘a.symm) (t∘a.symm) y (pd.differentiableAt (by simp))
    (nd.differentiableAt (by simp)) p0 (Filter.Eventually.of_forall fun _=>rfl)
  rw [pval,nval] at derivative
  have dRow : d t=(4/5*s.δ) • (d N-s.σ • d p) := derivative
  have trace : K q 0 0+K q 1 1+K q 2 2=0 := by
    simpa only [Fin.sum_univ_three,add_assoc] using kt q
  have identity := actual_scalar_local_identity s e X (G.db q) (d t) (d v) (d w) b (v q) (w q)
    (G.divE q) (G.divc q) (Z.divergence q) massPos (G.mix q) (G.dbExact q) (G.divExact q) (G.divCurvatureZero q)
  dsimp only at identity
  change 4*(sq3 (d v)+sq3 (d w))+halfScalarCurvature (G.S q) (G.fE q) (G.X q) (G.b q)
    (Z.divergence q)*((v q)^2+(w q)^2)=_ at identity
  rw [G.GaussSame q,←G.electricStarDiv q] at identity
  have price := actual_paired_physical_pointwise_prices s (K q) X e (d p) (d N) (d t) (d v) (d w)
    b (v q) (w q) (ks q) trace (k2 q) (G.mix q) dp dn dRow massPos
  dsimp only at price
  exact ⟨identity,price.1,price.2.1,price.2.2,
    equality_iff_of_original_frame s (K q) X e (d p) (d N) (d t) (d v) (d w) b (v q) (w q)
      (ks q) trace (k2 q) (G.mix q) dp dn dRow massPos⟩

theorem genuine_maximal_sections_produce_their_own_scalar_comparison_and_both_equality_branches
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
      OriginalScalarComparison G K := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ κo met R Ω B b V po N m unit orth contact maximal so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,jets⟩ :=
    kn_actual_two_genuine_original_sections_with_only_the_original_geometric_positive_lapse_bound_and_the_true_maximal_scalar_construct_the_entire_unreflected_physical_paired_Dirac_Gauss_book_and_its_Killing_threshold_first_jet
      H D σo σ os hs n un la ν charts mem θ unit orth contact maximal so ss cc ci p₀ p₁
  exact ⟨C,P,E₀,Z,G,K,ori,pl,marks,cm,ev,zv,vals,ks,kt,k2,rooms,
    original_scalar_comparison_of_its_registered_jets po N G K (fun q=>⟨(vals q).1,(vals q).2.1⟩)
      ks kt k2 jets⟩

#print axioms original_scalar_comparison_of_its_registered_jets
#print axioms genuine_maximal_sections_produce_their_own_scalar_comparison_and_both_equality_branches
end
end EMClassification.Tod3.C30RSeatFlux
