import TOD4_CORNER_ACTUAL_S1_ACTUAL_TARGET_BUMP_MOVE_R4

/-! Transport a genuine compact target top-form from one quotient chart
to the next. The sign comes from the actual determinant of the target
transition. At a critical original projection point the equality
still holds, since no inverse of the projection is used. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff
noncomputable section

theorem actualOriginalProjection_two_target_chart_writings_agree_near_same_point
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas M) (P : M→Q) (Pc : Continuous P)
    (e d : OpenPartialHomeomorph Q SpaceModel)
    (x : M) (X : P x∈e.source) :
    actualOriginalProjectionWriting A (d∘P) x =ᶠ[𝓝 (A.chart x x)]
      (d ∘ e.symm) ∘ actualOriginalProjectionWriting A (e∘P) x := by
  let c := A.chart x
  let z := c x
  have C := (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds
    (c.map_source (A.memSource x)))).tendsto
  change Tendsto c.symm (𝓝 z) (𝓝 (c.symm z)) at C
  rw [show c.symm z=x from c.left_inv (A.memSource x)] at C
  have E := (Pc.continuousAt.tendsto.comp C).eventually (e.open_source.eventually_mem X)
  filter_upwards [E] with y Y
  change d (P (c.symm y))=d (e.symm (e (P (c.symm y))))
  change P (c.symm y)∈e.source at Y
  exact congrArg d (e.left_inv Y).symm

theorem actualOriginalProjection_same_target_top_form_reads_same_signed_current
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    (A : ActualSpatialMetricAtlas M) (P : M→Q) (Pc : Continuous P)
    (e d : OpenPartialHomeomorph Q SpaceModel) (f g : SpaceModel→ℝ)
    (re : ∀ x,P x∈e.source→P x∈d.source→
      DifferentiableAt ℝ (actualOriginalProjectionWriting A (e∘P) x) (A.chart x x))
    (tr : ∀ x,P x∈e.source→P x∈d.source→
      DifferentiableAt ℝ (d∘e.symm) (e (P x)))
    (same : ∀ x,P x∈e.source→P x∈d.source→
      f (e (P x))=(actualSpatialJacobian (d∘e.symm) (e (P x))).det*g (d (P x)))
    (offE : ∀ x,P x∈e.source→P x∉d.source→f (e (P x))=0)
    (offD : ∀ x,P x∈d.source→P x∉e.source→g (d (P x))=0) :
    actualOriginalProjectionLocalSignedScalar A P e f =
      actualOriginalProjectionLocalSignedScalar A P d g := by
  funext x
  let z := A.chart x x
  let v := actualOriginalProjectionWriting A (e∘P) x
  let w := actualOriginalProjectionWriting A (d∘P) x
  let R := d ∘ e.symm
  have ve : v z=e (P x) := by
    change e (P ((A.chart x).symm (A.chart x x)))=e (P x)
    rw [(A.chart x).left_inv (A.memSource x)]
  have wd : w z=d (P x) := by
    change d (P ((A.chart x).symm (A.chart x x)))=d (P x)
    rw [(A.chart x).left_inv (A.memSource x)]
  change (P ⁻¹' e.source).indicator (fun _=>actualOriginalSignedPiolaScalar (A.metric x) v f z) x =
    (P ⁻¹' d.source).indicator (fun _=>actualOriginalSignedPiolaScalar (A.metric x) w g z) x
  by_cases X : P x∈e.source
  · rw [indicator_of_mem (show x∈P ⁻¹' e.source from X)]
    by_cases Y : P x∈d.source
    · rw [indicator_of_mem (show x∈P ⁻¹' d.source from Y)]
      have E := actualOriginalProjection_two_target_chart_writings_agree_near_same_point A P Pc e d x X
      have J : actualSpatialJacobian w z=actualSpatialJacobian (R∘v) z := by
        unfold actualSpatialJacobian
        rw [E.fderiv_eq]
      have RR : DifferentiableAt ℝ R (v z) := by rw [ve]; exact tr x X Y
      have dt : (actualSpatialJacobian w z).det=
          (actualSpatialJacobian R (e (P x))).det*(actualSpatialJacobian v z).det := by
        rw [J,actualOriginalProjection_actual_signed_spatial_transition_jacobian_chain R v z RR (re x X Y),
          Matrix.det_mul,ve]
      unfold actualOriginalSignedPiolaScalar
      rw [ve,wd,same x X Y,dt]
      ring
    · rw [indicator_of_notMem (show x∉P ⁻¹' d.source from Y)]
      unfold actualOriginalSignedPiolaScalar
      rw [ve,offE x X Y,mul_zero,zero_div]
  · rw [indicator_of_notMem (show x∉P ⁻¹' e.source from X)]
    by_cases Y : P x∈d.source
    · rw [indicator_of_mem (show x∈P ⁻¹' d.source from Y)]
      unfold actualOriginalSignedPiolaScalar
      rw [wd,offD x Y X,mul_zero,zero_div]
    · rw [indicator_of_notMem (show x∉P ⁻¹' d.source from Y)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_two_target_chart_writings_agree_near_same_point
#print axioms EMClassification.Tod4.actualOriginalProjection_same_target_top_form_reads_same_signed_current
