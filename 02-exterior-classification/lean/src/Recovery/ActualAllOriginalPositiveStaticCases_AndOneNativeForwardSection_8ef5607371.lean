import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

/-! Full positive-static classification with no separately assumed
ADM block, Hodge companion, spin development, recovered field data,
pole, end number or model chart. The outer spatial chart is simply
the original harmonic chart created from the SAME input H/receipt.
Its entire 4D static read now follows from the forward slice data. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_complete_classification_from_the_same_real_forward_slices_and_original_harmonic_marking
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
    (θ:ℝ) (sections:∀z,actualRecoveryOriginalForwardStaticSliceSlots H D σ A u θ z) :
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
  intro cmp σC
  let R':=max R (max D.cutRadius D.productRadius)
  have rr:R≤R':=le_max_left _ _
  have hc:D.cutRadius≤R':=(le_max_left _ _).trans (le_max_right _ _)
  have hp:D.productRadius≤R':=(le_max_right _ _).trans (le_max_right _ _)
  let ends':=ends.moveOuterCutoff R' rr
  have out' (z:SpaceModel) (hz:R'<‖z‖) : z∈(A.chart o).target:=outer z (rr.trans_lt hz)
  have old (z:SpaceModel) (hz:R'<‖z‖):=actual_recovery_same_original_harmonic_end_static_ADM_tensor_is_forced_by_the_real_forward_slices
    H D σ A u θ sections o R' hc hp marked tr cmp σC z (out' z hz) hz
  exact actual_recovery_entire_static_physical_match_requires_only_the_original_forward_horizontal_slices
    H τ D p p1 lip A u o R' out' us tr sy po pu improved ends' old σ sect θ sections cmp σC

#print axioms actual_recovery_complete_classification_from_the_same_real_forward_slices_and_original_harmonic_marking
end
end EMClassification.Tod3.Recovery
