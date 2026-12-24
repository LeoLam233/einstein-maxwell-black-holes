import TOD4_CORNER_ACTUAL_S1_SIGNED_PROPER_STOKES_R4
import TOD4_CORNER_ACTUAL_S1_TRANSLATE_TEST_EXACT_R3

/-! Actual compact exact changes leave the signed degree pairing
unchanged on the whole source. Matching the compact support is
part of the producer, not an absolute Jacobian hypothesis. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

theorem actualOriginalProjection_same_global_signed_pairing_sub
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (f g : SpaceModel→ℝ) :
    actualOriginalProjectionGlobalSignedScalar A P (fun y=>f y-g y)=
      fun x=>actualOriginalProjectionGlobalSignedScalar A P f x-
        actualOriginalProjectionGlobalSignedScalar A P g x := by
  funext x
  simp only [actualOriginalProjectionGlobalSignedScalar,actualOriginalSignedPiolaScalar,mul_sub,sub_div]

theorem actualOriginalProjection_exact_change_of_compact_global_tests
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel) (proper : IsProperMap P)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A P p) (A.chart p).target)
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (f g : SpaceModel→ℝ) (If : Integrable (actualOriginalProjectionGlobalSignedScalar A P f) A.volume)
    (Ig : Integrable (actualOriginalProjectionGlobalSignedScalar A P g) A.volume)
    (J : SpaceModel→Tangent) (js : ∀ i,ContDiff ℝ ∞ (fun y=>J y i))
    (K : Set SpaceModel) (Kc : IsCompact K)
    (off : ∀ y∉K,J y=0 ∧ actualSpatialCoordinateDivergence J y=0)
    (E : ∀ y,actualSpatialCoordinateDivergence J y=f y-g y) :
    (∫ x,actualOriginalProjectionGlobalSignedScalar A P f x ∂A.volume)=
      ∫ x,actualOriginalProjectionGlobalSignedScalar A P g x ∂A.volume := by
  have Q := actualOriginalProjection_compact_exact_test_global_signed_stokes A P proper C sg
    compatible J js K Kc off
  rw [funext E,actualOriginalProjection_same_global_signed_pairing_sub A P f g,integral_sub If Ig] at Q
  exact sub_eq_zero.mp Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_same_global_signed_pairing_sub
#print axioms EMClassification.Tod4.actualOriginalProjection_exact_change_of_compact_global_tests
