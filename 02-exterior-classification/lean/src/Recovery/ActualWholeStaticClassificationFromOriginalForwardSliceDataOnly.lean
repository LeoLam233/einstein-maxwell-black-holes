import integration_tod3.RecoveryActualOriginalPositiveStaticBranchConstructsFullyMatchedDyonicMPExterior
import integration_tod3.RecoveryActualForwardOriginalStaticSliceContractionsSupplyTheEntirePremodelPair
import TOD2_FORWARD_ACTUAL_ORIGINAL_POSITIVE_STATIC_BRANCH_PROVES_THE_COMPLETE_CLASSIFICATION_FOR_ALL_NUMBERS_OF_INNER_ENDS_M25

/-! Source-level §9 positive static match. The only 4D input is the
original H; the static tensor reads on the three-dimensional horizontal
sections are the forward images of the SAME g and charge-unrotated F
under the original stationary transformation. The auxiliary fields, duality,
flow normalization, inverse transformation, development and labelled
model data are not independently supplied. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_entire_static_physical_match_requires_only_the_original_forward_horizontal_slices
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
    (static:∀z,R<‖z‖→actualRecoveryStaticGeometryOldMetricAt D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z)
      (A.metric o z) (Real.exp (u ((A.chart o).symm z))))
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
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro compatibility sigma
  let W:=actualOrientedDual D.orientation H.g H.F
  let E:=actualRecoveryUnrotateTensor H.F W (Real.cos θ) (-Real.sin θ)
  let G:=actualRecoveryUnrotateTensor H.F W (Real.sin θ) (Real.cos θ)
  obtain ⟨dual,rotation⟩:=actual_recovery_every_phase_of_the_original_Maxwell_field_comes_with_its_true_global_dual H D.orientation θ
  have old:=actual_recovery_original_static_slice_slots_for_the_same_H_Maxwell_give_the_full_original_inverse H D σ A u θ sections sigma
  obtain ⟨P,C,φ,e,ph,trC,es,et,same,lim,clock,_⟩:=actual_recovery_positive_static_original_section_constructs_a_full_dyonic_MP_and_its_true_marked_ends
    H τ D p p1 lip A u o R outer us tr sy po pu improved ends static σ sect E G dual θ rotation old compatibility sigma
  exact ⟨P,C,φ,e,ph,trC,es,et,same,lim,clock,
    actual_positive_static_original_branch_completes_the_entire_exterior_classification_without_any_assumed_number_of_ends
      H τ D p p1 lip A u o R outer us tr sy po pu improved ends static σ sect E G dual θ rotation old compatibility sigma⟩

#print axioms actual_recovery_entire_static_physical_match_requires_only_the_original_forward_horizontal_slices
end
end EMClassification.Tod3.Recovery