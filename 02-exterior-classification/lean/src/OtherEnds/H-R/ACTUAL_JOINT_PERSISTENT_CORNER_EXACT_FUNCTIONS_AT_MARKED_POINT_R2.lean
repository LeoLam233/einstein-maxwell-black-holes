import TOD6_OTHER_END_ACTUAL_SELECTED_CORNER_PERSISTENT_EXACT_FUNCTIONS_KILLING_KERNELS_R2
import TOD6_OTHER_END_ACTUAL_KILLING_FORM_NO_MIXED_ON_SUPPLIED_LIP

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1400000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Transport the entire genuine selected corner packet to the exact
original AF chart point, keeping the same side and span, and not
independently choosing its geometry. -/
theorem OriginalKIDEndContext.other_end_actual_transport_persistent_corner_exact_functions_to_marked_point
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hX : l.point = Q.selectedEnd.ι x)
    (hP : l.point ∈ Q.raw.HplusClosed) (hM : l.point ∈ Q.raw.HminusClosed) :
    let p := Q.selectedEnd.ι x
    ∃ D : Q.raw.OriginalOneSideCornerJetBox p,
      FutureTimelike Q.raw.g Q.raw.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ W₀ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
      IsOpen W₀ ∧ p ∈ W₀ ∧ IsOpen side ∧ p ∈ closure side ∧ side ⊆ Q.raw.outside ∧ l.germ = 𝓝[side] p ∧ (∀ q ∈ W₀, side ∈ originalExteriorSideLabels Q.raw.outside q) ∧
      (∀ a, f a = (D.frame.symm (a-extChartAt STModel p p)).1 -
        D.lowerSpatialContinuation (D.frame.symm (a-extChartAt STModel p p)).2) ∧
      (∀ a, g a = D.upperSpatialContinuation (D.frame.symm (a-extChartAt STModel p p)).2 -
        (D.frame.symm (a-extChartAt STModel p p)).1) ∧
      f (extChartAt STModel p p) = 0 ∧ g (extChartAt STModel p p) = 0 ∧
      ContDiffAt ℝ ∞ f (extChartAt STModel p p) ∧ ContDiffAt ℝ ∞ g (extChartAt STModel p p) ∧
      fderiv ℝ f (extChartAt STModel p p) = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
      fderiv ℝ g (extChartAt STModel p p) = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) ∧
      let V := OriginalCornerTransversePlane D.axis
      let z := extChartAt STModel p p
      let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      ∀ᶠ y in 𝓝 (0:V),
        let K := Tod4.writtenGenerator Q.raw.flow p (J y)
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) K = 0 ∧
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) K = 0 := by
  let C : M → Prop := fun p =>
    ∃ D : Q.raw.OriginalOneSideCornerJetBox p,
      FutureTimelike Q.raw.g Q.raw.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ W₀ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
      IsOpen W₀ ∧ p ∈ W₀ ∧ IsOpen side ∧ p ∈ closure side ∧ side ⊆ Q.raw.outside ∧ l.germ = 𝓝[side] p ∧ (∀ q ∈ W₀, side ∈ originalExteriorSideLabels Q.raw.outside q) ∧
      (∀ a, f a = (D.frame.symm (a-extChartAt STModel p p)).1 -
        D.lowerSpatialContinuation (D.frame.symm (a-extChartAt STModel p p)).2) ∧
      (∀ a, g a = D.upperSpatialContinuation (D.frame.symm (a-extChartAt STModel p p)).2 -
        (D.frame.symm (a-extChartAt STModel p p)).1) ∧
      f (extChartAt STModel p p) = 0 ∧ g (extChartAt STModel p p) = 0 ∧
      ContDiffAt ℝ ∞ f (extChartAt STModel p p) ∧ ContDiffAt ℝ ∞ g (extChartAt STModel p p) ∧
      fderiv ℝ f (extChartAt STModel p p) = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
      fderiv ℝ g (extChartAt STModel p p) = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) ∧
      let V := OriginalCornerTransversePlane D.axis
      let z := extChartAt STModel p p
      let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      ∀ᶠ y in 𝓝 (0:V),
        let K := Tod4.writtenGenerator Q.raw.flow p (J y)
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) K = 0 ∧
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) K = 0
  have hC : C l.point := Q.raw.other_end_actual_selected_corner_persistent_exact_functions_and_Killing_lip_kernels l hP hM
  exact Eq.mp (congrArg C hX) hC

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_transport_persistent_corner_exact_functions_to_marked_point