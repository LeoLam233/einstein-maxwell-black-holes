import integration_tod3.RecoveryActualOriginalPositiveStaticBranchConstructsFullyMatchedDyonicMPExterior
import TOD2_FORWARD_RN_ACTUAL_SINGLE_OR_MULTIPLE_POLES_IN_THE_CORRECT_PUBLIC_BRANCH_FROM_THE_GENUINE_STATIC_MATCH_M25

/-! Complete the original positive static branch without separately
supplying k>0, a model, or a hand-marking. The genuine reciprocal
lapse excludes the zero-pole alternative: its recovered Green sum
cannot be the empty sum. A single arbitrary center is extreme RN,
and the other possibility is exactly the published multipole branch. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_positive_static_original_branch_completes_the_entire_exterior_classification_without_any_assumed_number_of_ends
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
    (E G:MetricField M) (dual:ActualDualOn H.outside H.g E G) (θ:ℝ)
    (rotation:∀x∈H.outside,∀v w:TVec x,H.F x v w=Real.cos θ*E x v w+Real.sin θ*G x v w)
    (old:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ A u E z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q q)) →
    ContMDiff CutModel STModel ∞ σ →
    ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro compatibility smooth
  obtain ⟨P,C,φ,e,_,matchC,_,_,same,_,_,_⟩:=
    actual_recovery_positive_static_original_section_constructs_a_full_dyonic_MP_and_its_true_marked_ends
      H τ D p p1 lip A u o R outer us tr sy po pu improved ends static σ sect E G dual θ rotation old compatibility smooth
  have hk:0<k:=by
    by_contra! zero
    have k₀:k=0:=Nat.eq_zero_of_le_zero zero
    subst k
    have n:=same o
    change (∑i:Fin 0,P.mass i*‖e o-P.mpActualEuclideanCenter i‖⁻¹)=(Real.exp (u o))⁻¹ at n
    have pos:0<(Real.exp (u o))⁻¹:=inv_pos.mpr (Real.exp_pos _)
    have no:(0:ℝ)=(Real.exp (u o))⁻¹:=by simpa using n
    exact (ne_of_gt pos) no.symm
  exact P.mp_actual_every_genuine_nonempty_static_finite_pole_match_closes_the_original_classification H hk D.a⁻¹ φ C matchC

#print axioms actual_positive_static_original_branch_completes_the_entire_exterior_classification_without_any_assumed_number_of_ends
end
end EMClassification.Tod3.Recovery
