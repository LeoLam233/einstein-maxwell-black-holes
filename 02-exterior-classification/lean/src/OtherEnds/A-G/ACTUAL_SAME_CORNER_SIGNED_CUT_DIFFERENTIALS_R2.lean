import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_LABEL_MARKED_CUT_SIGNS_R10
import TOD6_OTHER_END_ACTUAL_NATIVE_INWARD_COVECTORS_FROM_REAL_CORNER_VELOCITIES_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput

/-- The two already selected signed defining functions have the
original positive normalization times their exact inward
spatial metric pairings, in the same two physical null velocities. -/
theorem other_end_actual_same_corner_signed_cut_differentials
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x v w : SpaceModel) (hx : E.R₀ < ‖x‖) (a b : ℝ)
    (D : H.OriginalOneSideCornerJetBox (E.ι x)) (f g : SpaceModel → ℝ) :
    let p := E.ι x
    let z := extChartAt STModel p p
    let j := (extChartAt STModel p) ∘ E.ι
    let G := coordTensor H.g p
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    let J := mfderiv CutModel STModel E.ι x
    let n := E.normal x
    chartBackward p p (-chartGradient G qNeg z) = a • (n+J v) →
    chartBackward p p (-chartGradient G qPos z) = b • (n+J w) →
    fderiv ℝ f x = qNeg.comp (fderiv ℝ j x) →
    fderiv ℝ g x = (-qPos).comp (fderiv ℝ j x) →
    (∀ u : SpaceModel, fderiv ℝ f x u = a * H.g p (J (-v)) (J u)) ∧
    (∀ u : SpaceModel, fderiv ℝ g x u = b * H.g p (J w) (J u)) := by
  intro p z j G qNeg qPos J n hNeg hPos hf hg
  have hI := (E.smooth.contMDiffAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).mdifferentiableAt (by simp)
  have ht := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show p ∈ (chartAt SpaceTimeModel p).source from mem_chart_source SpaceTimeModel p)
  have hRead (u : SpaceModel) : fderiv ℝ j x u = chartForward p p (J u) := by
    change fderiv ℝ ((extChartAt STModel p) ∘ E.ι) x u = _
    rw [←mfderiv_eq_fderiv,mfderiv_comp x ht hI]
    rfl
  obtain ⟨hA,hB⟩ := H.other_end_actual_corner_signed_native_inward_covectors E x v w hx a b D hNeg hPos
  constructor
  · intro u
    rw [hf,ContinuousLinearMap.comp_apply,hRead]
    exact hA u
  · intro u
    rw [hg,ContinuousLinearMap.comp_apply,hRead]
    exact hB u

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_corner_signed_cut_differentials