import TOD4_CORNER_ACTUAL_S1_SIGNED_NATIVE_DENSITY_OVERLAP

/-! The charts all read one original projection. Consequently the
pointwise pullback formulas are actual transition identities, even
where the projection has rank less than three. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

def actualOriginalProjectionWriting {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel) (p : M) : SpaceModel→SpaceModel :=
  P ∘ (A.chart p).symm

theorem actualOriginalProjection_same_writing_overlap_eventually
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (p q x : M) (X : x∈(A.chart p).source ∩ (A.chart q).source) :
    actualOriginalProjectionWriting A P p=ᶠ[𝓝 (A.chart p x)]
      (actualOriginalProjectionWriting A P q ∘ A.transition p q) := by
  let e := A.chart p
  let f := A.chart q
  have E := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source X.1))).tendsto
  rw [e.left_inv X.1] at E
  filter_upwards [E.eventually (f.open_source.eventually_mem X.2)] with y Y
  change P (e.symm y)=P (f.symm (f (e.symm y)))
  rw [f.left_inv Y]

theorem actualOriginalProjection_one_native_signed_current_on_overlap
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M) (P : M→SpaceModel)
    (C : ∀ p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A P p) (A.chart p).target)
    (sg : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (J : SpaceModel→Tangent) (a : SpaceModel→ℝ)
    (p q x : M) (X : x∈(A.chart p).source∩(A.chart q).source) :
    (let z := A.chart p x
     let w := A.chart q x
     fderiv ℝ (A.transition p q) z
       (actualOriginalSignedPiolaVector (A.metric p) (actualOriginalProjectionWriting A P p) J z)=
       actualOriginalSignedPiolaVector (A.metric q) (actualOriginalProjectionWriting A P q) J w) ∧
    actualOriginalSignedPiolaScalar (A.metric p) (actualOriginalProjectionWriting A P p) a (A.chart p x)=
      actualOriginalSignedPiolaScalar (A.metric q) (actualOriginalProjectionWriting A P q) a (A.chart q x) := by
  let z := A.chart p x
  let w := A.chart q x
  let R := A.transition p q
  let f := actualOriginalProjectionWriting A P p
  let g := actualOriginalProjectionWriting A P q
  let h := A.metric q
  have E : R z=w := A.transition_reads X.1
  have hg : DifferentiableAt ℝ g (R z) := by
    rw [E]
    exact ((C q w ((A.chart q).map_source X.2)).contDiffAt
      ((A.chart q).open_target.mem_nhds ((A.chart q).map_source X.2))).differentiableAt (by simp)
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
    rw [←E,←actualOriginalProjection_same_native_signed_vector_in_oriented_rechart h g R J z hg hr hp (sg p q x X)]
    congr 1
    unfold actualOriginalSignedPiolaVector actualSpatialPiolaDensity actualHorizontalChartDensity
    rw [hm,K',K.eq_of_nhds]
  · change actualOriginalSignedPiolaScalar (A.metric p) f a z=
       actualOriginalSignedPiolaScalar h g a w
    rw [←E,←actualOriginalProjection_same_native_signed_scalar_in_oriented_rechart h g R a z hg hr hp (sg p q x X)]
    unfold actualOriginalSignedPiolaScalar actualHorizontalChartDensity
    rw [hm,K',K.eq_of_nhds]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_same_writing_overlap_eventually
#print axioms EMClassification.Tod4.actualOriginalProjection_one_native_signed_current_on_overlap
