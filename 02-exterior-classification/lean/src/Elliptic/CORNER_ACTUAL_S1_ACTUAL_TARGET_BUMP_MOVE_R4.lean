import TOD4_CORNER_ACTUAL_S1_PROPER_ORIGINAL_LOCAL_TARGET_STOKES_R4
import TOD4_CORNER_ACTUAL_S1_SIGNED_EXACT_GLOBAL_TEST_TRANSPORT_R2

/-! The compactly supported moving test has the same signed value
in the actual local quotient target chart. This step neither
extends the quotient chart beyond its source nor assumes a
transverse inverse for the original projection. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

def actualOriginalProjectionLocalSignedScalar {M Q : Type*}
    [TopologicalSpace M] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas M) (P : M→Q) (e : OpenPartialHomeomorph Q SpaceModel)
    (f : SpaceModel→ℝ) : M→ℝ :=
  (P ⁻¹' e.source).indicator (actualOriginalProjectionGlobalSignedScalar A (e ∘ P) f)

theorem actualOriginalProjection_same_local_signed_test_diff
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas M) (P : M→Q) (e : OpenPartialHomeomorph Q SpaceModel)
    (f g : SpaceModel→ℝ) :
    actualOriginalProjectionLocalSignedScalar A P e (fun y=>f y-g y)=
      fun x=>actualOriginalProjectionLocalSignedScalar A P e f x-
        actualOriginalProjectionLocalSignedScalar A P e g x := by
  unfold actualOriginalProjectionLocalSignedScalar
  rw [actualOriginalProjection_same_global_signed_pairing_sub]
  funext x
  by_cases X : x∈P ⁻¹' e.source
  · simp only [indicator_of_mem X]
  · simp only [indicator_of_notMem X,sub_zero]

theorem actualOriginalProjection_move_actual_quotient_test_by_compact_exact_difference
    {M Q : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas M) (P : M→Q) (proper : IsProperMap P) (Pc : Continuous P)
    (e : OpenPartialHomeomorph Q SpaceModel)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e ∘ P) p)
      (actualOriginalLocalProjectionChartDomain A (P ⁻¹' e.source) p))
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (f g : SpaceModel→ℝ)
    (If : Integrable (actualOriginalProjectionLocalSignedScalar A P e f) A.volume)
    (Ig : Integrable (actualOriginalProjectionLocalSignedScalar A P e g) A.volume)
    (J : SpaceModel→Tangent) (Js : ∀ i,ContDiff ℝ ∞ (fun y=>J y i))
    (Jdiv : Continuous (actualSpatialCoordinateDivergence J))
    (K : Set SpaceModel) (Kc : IsCompact K) (Kt : K⊆e.target)
    (off : ∀ y∉K,J y=0 ∧ actualSpatialCoordinateDivergence J y=0)
    (E : ∀ y,actualSpatialCoordinateDivergence J y=f y-g y) :
    (∫ x,actualOriginalProjectionLocalSignedScalar A P e f x ∂A.volume)=
      ∫ x,actualOriginalProjectionLocalSignedScalar A P e g x ∂A.volume := by
  have Q := actualOriginalProjection_local_target_compact_exact_signed_test_vanishes A P proper Pc e C sg
    compatible J Js Jdiv K Kc Kt off
  change (∫ x,actualOriginalProjectionLocalSignedScalar A P e (actualSpatialCoordinateDivergence J) x ∂A.volume)=0 at Q
  rw [funext E,actualOriginalProjection_same_local_signed_test_diff,integral_sub If Ig] at Q
  exact sub_eq_zero.mp Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_same_local_signed_test_diff
#print axioms EMClassification.Tod4.actualOriginalProjection_move_actual_quotient_test_by_compact_exact_difference
