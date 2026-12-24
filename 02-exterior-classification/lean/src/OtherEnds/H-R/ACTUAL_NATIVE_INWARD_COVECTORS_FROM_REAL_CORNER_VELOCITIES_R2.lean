import TOD6_OTHER_END_ACTUAL_CORNER_FUTURE_NATIVE_NULLS_R2
import TOD6_OTHER_END_ACTUAL_NORMALIZED_CORNER_NULL_READS_ORIGINAL_CUT_SHIFT_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- The spatial inward covectors of the selected signed corner constraints
are exactly the opposite normalized lower velocity and the normalized
upper velocity. This uses the genuine cut immersion and the actual g. -/
theorem other_end_actual_corner_signed_native_inward_covectors
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x v w : SpaceModel) (hx : E.R₀ < ‖x‖) (a b : ℝ)
    (D : H.OriginalOneSideCornerJetBox (E.ι x)) :
    let p := E.ι x
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let kNeg := chartBackward p p (-chartGradient G qNeg z)
    let kPos := chartBackward p p (-chartGradient G qPos z)
    let J := mfderiv CutModel STModel E.ι x
    let n := E.normal x
    kNeg = a • (n+J v) → kPos = b • (n+J w) →
    (∀ u : SpaceModel, qNeg (chartForward p p (J u)) = a * H.g p (J (-v)) (J u)) ∧
    (∀ u : SpaceModel, (-qPos) (chartForward p p (J u)) = b * H.g p (J w) (J u)) := by
  intro p G z qNeg qPos kNeg kPos J n hk hl
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  obtain ⟨_,_,_,_,_,_,hNeg,hPos⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have nOrth (u : SpaceModel) : H.g p n (J u) = 0 := (E.normal_actual x hx).2.2 u
  have read (s : SpaceTimeModel) (u : SpaceModel) :
      chartB G z s (chartForward p p (J u)) = H.g p (chartBackward p p s) (J u) := by
    change chartB (coordTensor H.g p) (extChartAt STModel p p) s (chartForward p p (J u)) = _
    rw [chartB_read_at_source H.g p p hp,chartBackward_forward p p hp]
  constructor
  · intro u
    rw [hNeg,read]
    change -H.g p kNeg (J u) = _
    rw [hk]
    simp only [map_smul,smul_apply,smul_eq_mul,map_add,add_apply,nOrth,zero_add]
    have hJv : J (-v) = -J v := map_neg J v
    rw [hJv,map_neg,neg_apply, mul_neg]
  · intro u
    rw [hPos,read]
    change H.g p kPos (J u) = _
    rw [hl]
    simp only [map_smul,smul_apply,smul_eq_mul,map_add,add_apply,nOrth,zero_add]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_corner_signed_native_inward_covectors