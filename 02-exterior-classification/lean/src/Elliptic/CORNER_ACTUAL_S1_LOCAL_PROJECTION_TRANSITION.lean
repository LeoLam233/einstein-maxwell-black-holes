import TOD4_CORNER_ACTUAL_S1_SIGNED_ONE_PROJECTION_GLUE_R2

/-! The signed Piola overlap requires differentiability only at the
actual point under the target chart, not beyond the chart domain.
This permits smooth zero extension of a supported target test. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualOriginalProjection_native_signed_current_on_local_overlap
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (J : SpaceModel→Tangent) (a : SpaceModel→ℝ)
    (p q x : M) (X : x∈(A.chart p).source∩(A.chart q).source)
    (C : DifferentiableAt ℝ (actualOriginalProjectionWriting A P q) (A.chart q x))
    (sg : 0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det) :
    fderiv ℝ (A.transition p q) (A.chart p x)
      (actualOriginalSignedPiolaVector (A.metric p) (actualOriginalProjectionWriting A P p) J (A.chart p x))=
      actualOriginalSignedPiolaVector (A.metric q) (actualOriginalProjectionWriting A P q) J (A.chart q x) ∧
    actualOriginalSignedPiolaScalar (A.metric p) (actualOriginalProjectionWriting A P p) a (A.chart p x)=
      actualOriginalSignedPiolaScalar (A.metric q) (actualOriginalProjectionWriting A P q) a (A.chart q x) := by
  let z := A.chart p x
  let w := A.chart q x
  let R := A.transition p q
  let f := actualOriginalProjectionWriting A P p
  let g := actualOriginalProjectionWriting A P q
  let h := A.metric q
  have E : R z=w := A.transition_reads X.1
  have hg : DifferentiableAt ℝ g (R z) := E.symm ▸ C
  have hr : DifferentiableAt ℝ R z := A.transitionDiff p q x X
  have hp : 0<(h (R z)).det := by
    rw [E]
    exact A.metricPositive q w ((A.chart q).map_source X.2)
  have hm : A.metric p z=actualNativeSpatialMetricPull h R z := A.metricTransition p q x X
  have K : f=ᶠ[𝓝 z] g ∘ R := actualOriginalProjection_same_writing_overlap_eventually A P p q x X
  have K' : actualSpatialJacobian f z=actualSpatialJacobian (g ∘ R) z := by
    unfold actualSpatialJacobian
    rw [K.fderiv_eq]
  refine ⟨?_,?_⟩
  · change fderiv ℝ R z (actualOriginalSignedPiolaVector (A.metric p) f J z)=
      actualOriginalSignedPiolaVector h g J w
    rw [←E,←actualOriginalProjection_same_native_signed_vector_in_oriented_rechart h g R J z hg hr hp sg]
    congr 1
    unfold actualOriginalSignedPiolaVector actualSpatialPiolaDensity actualHorizontalChartDensity
    rw [hm,K',K.eq_of_nhds]
  · change actualOriginalSignedPiolaScalar (A.metric p) f a z=
       actualOriginalSignedPiolaScalar h g a w
    rw [←E,←actualOriginalProjection_same_native_signed_scalar_in_oriented_rechart h g R a z hg hr hp sg]
    unfold actualOriginalSignedPiolaScalar actualHorizontalChartDensity
    rw [hm,K',K.eq_of_nhds]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_native_signed_current_on_local_overlap
