import TOD6_OTHER_END_ACTUAL_NATIVE_INWARD_COVECTORS_FROM_REAL_CORNER_VELOCITIES_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- The very same corner conormal normalization reads its time
coefficient on the original unit cut normal. The opposite signs are
kept to feed the scalar covariant Hessian identity. -/
theorem ClassificationInput.other_end_actual_corner_signed_normal_slots_exact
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
    qNeg (chartForward p p n) = a ∧ (-qPos) (chartForward p p n) = -b := by
  intro p G z qNeg qPos kNeg kPos J n hk hl
  have hp : p ∈ (extChartAt STModel p).source := mem_extChartAt_source p
  obtain ⟨_,_,_,_,_,_,hNeg,hPos⟩ := D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  have nUnit : H.g p n n = -1 := (E.normal_actual x hx).1
  have nOrth (u : SpaceModel) : H.g p (J u) n = 0 :=
    (actualMetric_symmetry H.g H.lorentz p _ _).trans ((E.normal_actual x hx).2.2 u)
  have read (s : SpaceTimeModel) :
      chartB G z s (chartForward p p n) = H.g p (chartBackward p p s) n := by
    change chartB (coordTensor H.g p) (extChartAt STModel p p) s (chartForward p p n) = _
    rw [chartB_read_at_source H.g p p hp,chartBackward_forward p p hp]
  constructor
  · rw [hNeg,read]
    change -H.g p kNeg n = a
    rw [hk]
    simp only [map_smul,smul_apply,smul_eq_mul,map_add,add_apply,nUnit,nOrth,add_zero,mul_neg_one,neg_neg]
  · rw [hPos,read]
    change H.g p kPos n = -b
    rw [hl]
    simp only [map_smul,smul_apply,smul_eq_mul,map_add,add_apply,nUnit,nOrth,add_zero,mul_neg_one]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_corner_signed_normal_slots_exact
