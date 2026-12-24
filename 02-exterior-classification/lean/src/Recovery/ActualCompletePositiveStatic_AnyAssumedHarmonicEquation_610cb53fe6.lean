import integration_tod3.RecoveryActualTheSameOriginalPhysicalWindowsProduceBothTheNativeSpinNodesAndTheirHarmonicLogLapse

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive PairedGeometry SwitchedFlux EMClassification.PairedFlux KNConverse MPCenters
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

variable {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]

theorem actual_recovery_the_whole_positive_static_original_classification_on_all_inner_ends_from_native_zero_cost_without_any_assumed_spatial_harmonic_equation
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p:NNReal) (p1:p<1) (lip:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u)) {k:ℕ}
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (o:OrbitSpace H.flow H.outside) (R:ℝ) (outer:∀z:SpaceModel,R<‖z‖→z∈(A.chart o).target)
    (us:∀b,ContDiffOn ℝ ∞ (u ∘ (A.chart b).symm) (A.chart b).target)
    (tr:∀b c x,x∈(A.chart b).source∩(A.chart c).source→ContDiffAt ℝ ∞ (A.transition b c) (A.chart b x))
    (sy:∀b x,x∈(A.chart b).target→∀i j,A.metric b x i j=A.metric b x j i)
    (po:∀b x,x∈(A.chart b).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric b x) w)
    (improved:∀q,Nonempty (ActualLocalImprovedLimitAtPoint A u q))
    (ends:ActualRecoveryOriginalCylinderEnds A (fun q=>Real.exp (u q)) (A.chart o).symm R k Ω)
    (marked:∀z∈(A.chart o).target,(D.product (0,(A.chart o).symm z)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ z))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q)
    (θ:ℝ) (windows:∀q z,H.actualOrbitProjection z∈(A.chart q).source→ActualRecoveryOnePhysicalOriginalStaticWindowAt H D σ A u θ q z) :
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
  exact actual_recovery_all_published_positive_static_ends_from_one_true_normal_frame_and_no_separate_chart_connection H τ D p p1 lip A u o R outer us tr sy po
    (actual_recovery_the_same_registered_original_windows_have_intrinsically_harmonic_log_lapse_on_every_native_spatial_chart H D σ sect A u θ us windows) improved ends marked σ sect θ
    (fun z=>actual_recovery_an_original_native_window_at_its_base_has_the_one_point_genuine_spin_book H D σ A u θ z (windows _ z (A.memSource _))) cmp sm

#print axioms actual_recovery_the_whole_positive_static_original_classification_on_all_inner_ends_from_native_zero_cost_without_any_assumed_spatial_harmonic_equation
end
end EMClassification.Tod3.Recovery