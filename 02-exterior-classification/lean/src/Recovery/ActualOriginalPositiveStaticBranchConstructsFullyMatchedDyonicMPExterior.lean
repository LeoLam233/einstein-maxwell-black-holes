import integration_tod3.RecoveryActualPositiveStaticSpinSimultaneouslyPreservesEveryNativeGram
import integration_tod3.RecoveryActualNativeOriginalRankOneTensorsBeforeAnySpinOrModelCoordinates
import TOD2_FORWARD_MP_ACTUAL_ANY_GENUINE_MULTIPOLE_MATCH_CLOSES_THE_ENTIRE_FORWARD_CLASSIFICATION_BRANCH_M18

/-! C30R positive static branch before any model is chosen. The
premises contain only the original fields, harmonic orbit scalar, local
improved spinors, true cylinder lengths and original native tensors.
Produce marked centers, the actual dyonic matching chart, and, for two
or more inner ends, the complete original exterior conclusion. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Topology SpinClifford PairedGeometry Tod4 RestHarmonic MPCenters
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_positive_static_original_section_constructs_a_full_dyonic_MP_and_its_true_marked_ends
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
    ∃(P:MPCenters k) (C:ChartDiffeo H.outside (MPregion P)) (φ:ℝ)
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
      (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ C ∧
      e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
      (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(Real.exp (u q))⁻¹) ∧
      (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      (2≤k→ExteriorClassificationConclusion H) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro compatibility smooth
  obtain ⟨norm,P,C,e,es,et,_,_,gram,same,lim,clock,_,line⟩:=
    actual_recovery_complete_development_keeps_the_metric_jets_on_every_original_orbit_chart H τ D p p1 lip A u o R outer us tr sy po
      pu improved ends static σ sect compatibility smooth
  obtain ⟨φ,phase,matchC⟩:=actual_recovery_native_static_rank_one_equations_and_physical_rotation_give_actual_C30R_match H D σ sect A u
    P C e norm line same clock gram E G dual θ rotation old (fun q=>(compatibility q).1)
  exact ⟨P,C,φ,e,phase,matchC,es,et,same,lim,clock,fun hk=>
    mp_actual_every_genuine_multi_center_identification_proves_the_original_exterior_classification H P hk D.a⁻¹ φ C matchC⟩

#print axioms actual_recovery_positive_static_original_section_constructs_a_full_dyonic_MP_and_its_true_marked_ends
end
end EMClassification.Tod3.Recovery
