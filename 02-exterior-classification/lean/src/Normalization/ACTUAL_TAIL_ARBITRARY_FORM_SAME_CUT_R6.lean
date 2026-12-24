import TOD2_NORM_ACTUAL_ORIGINAL_TAIL_FIXED_ORIENTATION_R3
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5
import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_ORIGINAL_AND_REST_STATIONARITY_R2

/-! An arbitrary actual two-form reads in the original raw chart at
the selected cut, without a global extension of its stationarity. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_tail_matrix_pull_on_the_same_original_cut
    (H:ClassificationInput (M:=M) (S:=S)) (B:MetricField M)
    (p:M) (x:SpaceModel) (X:H.R<‖x‖) (hp:H.selectedEnd.ι x∈(extChartAt STModel p).source) :
    let z:=normOriginalTailFrame (0,x)
    let J:=fluxTransferMatrix (fderiv ℝ (H.normRealTailChart p) z)
    H.normRealTailWrittenTensor B z=J.transpose*coordTensor B p (H.normRealTailChart p z)*J := by
  intro z J
  let y:=H.selectedEnd.ι x
  let e:=extChartAt STModel p
  have a : normOriginalTailFrame.symm z=(0,x) := normOriginalTailFrame.symm_apply_apply (0,x)
  have Y : H.tailSweep (0,x)=y := H.flow.zero y
  have hp₀ : H.tailSweep ((0:ℝ),x)∈e.source := Y.symm ▸ hp
  have D := (H.norm_original_tailWrite_contDiffAt p 0 x X hp₀).differentiableAt (by simp)
  have E : fderiv ℝ (H.normRealTailChart p) z=
      (fderiv ℝ (H.tailWrite p) (0,x)).comp normOriginalTailFrame.symm.toContinuousLinearMap := by
    unfold ClassificationInput.normRealTailChart
    have N := ((a.symm ▸ D).hasFDerivAt.comp z normOriginalTailFrame.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rwa [a] at N
  have read (U:ℝ×SpaceModel) :
      fderiv ℝ (H.tailWrite p) (0,x) U=
        chartForward p y (U.1 • H.T y+mfderiv CutModel STModel H.selectedEnd.ι x U.2) := by
    have T := H.tailWrite_slots p X hp₀ U.1 U.2
    have b : H.flow.eval (0:ℝ) ∘ H.selectedEnd.ι=H.selectedEnd.ι :=
      funext fun w=>H.flow.zero (H.selectedEnd.ι w)
    unfold ClassificationInput.tailSpatial at T
    rw [b] at T
    let W : M→SpaceTimeModel := fun w=>
      let d : TVec w := by
        change SpaceTimeModel
        exact mfderiv CutModel STModel H.selectedEnd.ι x U.2
      chartForward p w (U.1 • H.T w+d)
    have Q : fderiv ℝ (H.tailWrite p) (0,x) U=W (H.flow.eval 0 y) := T
    exact Q.trans (congrArg W (H.flow.zero y))
  have P : H.normRealTailChart p z=e y := by
    rw [ClassificationInput.normRealTailChart,a,ClassificationInput.tailWrite]
    exact congrArg e Y
  let pull := fun U:ℝ×SpaceModel=>U.1 • H.T y+mfderiv CutModel STModel H.selectedEnd.ι x U.2
  ext i j
  simp only [J,fluxTransferMatrix_pair,E,ContinuousLinearMap.comp_apply,P,read]
  change H.normRealTailWrittenTensor B z i j=chartB (coordTensor B p) (e y)
    (chartForward p y (pull (normOriginalTailFrame.symm (eAxis i))))
    (chartForward p y (pull (normOriginalTailFrame.symm (eAxis j))))
  have I (u:TVec y) : mfderiv STModel STModel e.symm (e y) (chartForward p y u)=u :=
    physicalTangent_chart_right_inverse_at_source p y hp u
  rw [chartB_physical,I,I,e.left_inv hp]
  unfold ClassificationInput.normRealTailWrittenTensor ClassificationInput.normRealFlowCutTensor
  rw [a]

theorem ClassificationInput.norm_actual_tail_written_stationary_reset_to_original_cut
    (H:ClassificationInput (M:=M) (S:=S)) (B:MetricField M) (z:SpaceTimeModel) :
    H.normRealTailWrittenTensor B (normOriginalTailFrame (0,(normOriginalTailFrame.symm z).2)) =
      H.normRealTailWrittenTensor B z := by
  ext i j
  unfold ClassificationInput.normRealTailWrittenTensor
  rw [normOriginalTailFrame.symm_apply_apply]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_tail_matrix_pull_on_the_same_original_cut
#print axioms EMClassification.ClassificationInput.norm_actual_tail_written_stationary_reset_to_original_cut
