import integration_tod3.RecoveryActualTheOriginalOldChartAndQZeroPositiveBuildTheMetricConnectionOfItsPrescribedNativeGauge
import integration_tod3.RecoveryActualOneAdaptedPhysicalFrameErasesTheMeasuredDiracCostInEveryFrameWithoutExtraSpinHypotheses
import integration_tod3.RecoveryActualTheFullOriginalStaticClassificationFromOneZeroPhysicalDiracBookOnTheActualNativeSection

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse MPCenters
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ActualRecoveryOnePhysicalOriginalStaticNode
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen) : Prop :=
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let q:=H.actualOrbitProjection z
    let e:=A.chart q
    let W₀:=actualRecoveryNativeSectionAdaptedProduct H D σ
    let s:=fun v:SpaceTimeModel=>(restMassActualProductChartRead W₀ e D.a⁻¹ v).val
    let y:=actualRecoveryExtendDOC H 0 (restMassActualProductChartWrite W₀ e D.a⁻¹) z.val
    let n:=fun v:SpaceTimeModel=>Real.exp (u (e.symm (restActualGraphProjection v)))
    let E:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Fold:=actualRecoveryNativeOriginalComplexTensor s E (actualOrientedDual D.orientation H.g E)
    let gold:=restMassActualNativeSpacetimeTensorPull s H.g
    ∃(Ω:Set SpaceTimeModel) (Er Φ:SpaceTimeModel→ℂ) (Cor:SpaceTimeModel→Two) (sg β d₀:ℝ),
    let t:=Real.pi/2
    let U:=originalU Er
    let w:=actualRecoveryNativeGaugeFromOldMetric gold (registeredAngleD U t)
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric gold U W t
    let F₁:=readRealTwo (registeredAngleFirst U Φ Fold Cor W t)
    let F₂:=readRealTwo (registeredAngleSecond U Cor W t)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U Cor
    let N:=restMassTrueGraphLapse G
    let X:=actualRecoveryTrueProductShift G
    let h:=restMassPhysicalSpatialBlock G
    let p:=fun a=>actualRecoveryOriginalNativePotentialP (U a)
    let b:=fun a=>actualRecoveryOriginalNativePotentialB (U a)
    ActualOriginalRotationChart Ω gold Er Φ Fold Cor ∧ y∈Ω ∧ (∀a∈Ω,0<1+gold a 0 0) ∧
      (sg=1 ∨ sg= -1) ∧ 0≤β ∧ d₀=0 ∧ 1-β^2-d₀^2=0 ∧ Φ y=β*U y ∧ N=ᶠ[𝓝 y] n ∧ h y=A.metric q (e q) ∧
      (∀a∈Ω,∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (h a) v) ∧
      (∀a∈Ω,0<p a ∧ (p a)^2-(N a)^2=d₀^2 ∧ spinPhysicalQuadratic (h a) (X a).ofLp+(b a)^2=1-β^2-d₀^2) ∧
      ∀a∈Ω,ActualRecoveryOneMeasuredOriginalNativePositiveStaticBook G F₁ F₂ Ω₀ sg a


theorem actual_recovery_the_raw_metric_produces_the_connection_and_one_same_normal_triad_suffices_on_every_physical_node
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (θ:ℝ) (z:H.actualOutsideOpen)
    (one:ActualRecoveryOnePhysicalOriginalStaticNode H D σ A u θ z) :
    ActualRecoveryMeasuredOriginalPositiveStaticNode H D σ A u θ z := by
  obtain ⟨Ω,Er,Φ,Cor,sg,β,d₀,R,hy,safe,sign,βn,d0,cz,pot,germ,metric,pos,sc,book⟩:=one
  obtain ⟨_,_,conn⟩:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω _ Er Φ _ Cor R safe
  refine ⟨Ω,Er,Φ,Cor,sg,β,d₀,R,hy,safe,sign,βn,d0,cz,pot,germ,metric,conn,pos,sc,?_⟩
  intro x hx
  apply actual_recovery_a_single_original_normal_frame_and_its_zero_spin_cost_supplies_the_genuine_book_in_all_frames _ _ _ _ sg x _ _ (book x hx)
  · intro i j
    exact congrArg Complex.re ((actual_registered_angle_alternating (originalU Er) Φ _ Cor _ (Real.pi/2) x (R.Fskew x hx) (R.ernst.Hskew x hx)).1 i j)
  · exact actual_recovery_the_native_prescribed_spatial_curvature_is_skew Ω _ Er Φ _ Cor R _ x hx

variable {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]

theorem actual_recovery_all_published_positive_static_ends_from_one_true_normal_frame_and_no_separate_chart_connection
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p:NNReal) (p1:p<1) (lip:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) {k:ℕ}
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (o:OrbitSpace H.flow H.outside) (R:ℝ) (outer:∀z:SpaceModel,R<‖z‖→z∈(A.chart o).target)
    (us:∀b,ContDiffOn ℝ ∞ (u ∘ (A.chart b).symm) (A.chart b).target)
    (tr:∀b c x,x∈(A.chart b).source∩(A.chart c).source→ContDiffAt ℝ ∞ (A.transition b c) (A.chart b x))
    (sy:∀b x,x∈(A.chart b).target→∀i j,A.metric b x i j=A.metric b x j i)
    (po:∀b x,x∈(A.chart b).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric b x) w)
    (pu:∀b z,z∈(A.chart b).target→actualRecoveryDensityLaplace (A.metric b) (u ∘ (A.chart b).symm) z=0)
    (improved:∀q,Nonempty (ActualLocalImprovedLimitAtPoint A u q))
    (ends:ActualRecoveryOriginalCylinderEnds A (fun q=>Real.exp (u q)) (A.chart o).symm R k Ω)
    (marked:∀z∈(A.chart o).target,(D.product (0,(A.chart o).symm z)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ z))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (θ:ℝ) (measured:∀z,ActualRecoveryOnePhysicalOriginalStaticNode H D σ A u θ z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q)) →
    ContMDiff CutModel STModel ∞ σ →
    ∃(P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (φ:ℝ)
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
      (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ C ∧
      e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
      (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹) ∧
      (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro cmp sm
  exact actual_recovery_the_whole_original_positive_static_classification_with_every_inner_end_from_the_one_measured_physical_spin_book H τ D p p1 lip A u o R outer us tr sy po pu improved ends marked σ sect θ
    (fun z=>actual_recovery_the_raw_metric_produces_the_connection_and_one_same_normal_triad_suffices_on_every_physical_node H D σ A u θ z (measured z)) cmp sm

#print axioms actual_recovery_the_raw_metric_produces_the_connection_and_one_same_normal_triad_suffices_on_every_physical_node
#print axioms actual_recovery_all_published_positive_static_ends_from_one_true_normal_frame_and_no_separate_chart_connection
end
end EMClassification.Tod3.Recovery