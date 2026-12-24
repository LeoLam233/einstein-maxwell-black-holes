import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_SAME_FLOWBOX_R3
import integration_tod3.RestActualHarmonicDensityUnderInverseChart

/-! Genuine smoothness of the original stationary tail tensor
coefficients. The local proof uses a true ambient chart of the
same underlying tail point, never a patched independent matrix. -/
namespace EMClassification
open Set Filter Function Matrix
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.RestHarmonic
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_original_selected_tailSweep_continuousAt
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ×SpaceModel) (X:H.R<‖a.2‖) :
    ContinuousAt H.tailSweep a := by
  let O:={x:SpaceModel|H.selectedEnd.R₀<‖x‖}
  have op : IsOpen O := isOpen_lt continuous_const continuous_norm
  have B : a.2∈O := H.beyond_original_radius.trans X
  have C : ContinuousAt H.selectedEnd.ι a.2 :=
    (H.selectedEnd.smooth.contMDiffAt (op.mem_nhds B)).continuousAt
  have E : ContinuousAt (fun w:ℝ×SpaceModel=>(w.1,H.selectedEnd.ι w.2)) a :=
    continuous_fst.continuousAt.prodMk (C.comp continuous_snd.continuousAt)
  exact H.flow_smooth.continuous.continuousAt.comp E

set_option maxHeartbeats 2300000 in
theorem ClassificationInput.norm_real_original_tail_written_same_tensor_smooth
    (H:ClassificationInput (M:=M) (S:=S)) (Q:MetricField M)
    (QS:SmoothTwoTensor Q) (QT:StationaryTensor H.flow Q)
    (z:SpaceTimeModel) (X:H.R<‖normOriginalRestDensitySpatialCL z‖) (i j:Ix4) :
    ContDiffAt ℝ ∞ (fun w=>H.normRealTailWrittenTensor Q w i j) z := by
  let a:=normOriginalTailFrame.symm z
  let p:=H.tailSweep a
  let Y:=H.normRealTailChart p
  have X' : H.R<‖a.2‖ := by rw [norm_original_tail_frame_symm_space_reads_native_projection]; exact X
  have hp : H.tailSweep a∈(extChartAt STModel p).source := mem_extChartAt_source p
  have S0 : ContDiffAt ℝ ∞ Y z := H.norm_real_tailChart_CTop p z X' hp
  have YC : Y z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have YD : ContDiffAt ℝ ∞ (fderiv ℝ Y) z := S0.fderiv_right (m:=∞) (by simp)
  have J (a b:Ix4) : ContDiffAt ℝ ∞ (fun x=>fluxTransferMatrix (fderiv ℝ Y x) a b) z := by
    have JV : ContDiffAt ℝ ∞ (fun x=>fderiv ℝ Y x (eAxis b)) z := YD.clm_apply contDiffAt_const
    rw [show (fun x=>fluxTransferMatrix (fderiv ℝ Y x) a b)=
      (fun x=>axisRead a (fderiv ℝ Y x (eAxis b))) from funext (fun x=>fluxTransferMatrix_apply (fderiv ℝ Y x) a b)]
    exact (axisRead a).contDiff.contDiffAt.comp z JV
  have Q0 (a b:Ix4) : ContDiffAt ℝ ∞ (fun x=>coordTensor Q p (Y x) a b) z := by
    have S : ContDiffAt ℝ ∞ (fun y=>coordTensor Q p y a b) (Y z) :=
      (QS p (eAxis a) (eAxis b)).contDiffAt ((isOpen_extChartAt_target p).mem_nhds YC)
    exact S.comp z S0
  let G:=fun w=> (fluxTransferMatrix (fderiv ℝ Y w)).transpose*coordTensor Q p (Y w)*
    fluxTransferMatrix (fderiv ℝ Y w)
  have GS : ContDiffAt ℝ ∞ (fun w=>G w i j) z := by
    simp only [G,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiffAt.sum (fun c _=>ContDiffAt.mul (ContDiffAt.sum (fun b _=>(J b i).mul (Q0 b c))) (J c j))
  have k : Continuous (fun w:SpaceTimeModel=>(normOriginalTailFrame.symm w).2) :=
    continuous_snd.comp normOriginalTailFrame.symm.continuous
  have Ψ : ContinuousAt (normOriginalTailFrame.symm : SpaceTimeModel→ℝ×SpaceModel) z :=
    normOriginalTailFrame.symm.continuous.continuousAt
  have hP : ContinuousAt H.tailSweep (normOriginalTailFrame.symm z) :=
    H.norm_actual_original_selected_tailSweep_continuousAt (normOriginalTailFrame.symm z) X'
  have cp : ContinuousAt (H.tailSweep ∘ normOriginalTailFrame.symm) z := hP.comp Ψ
  apply GS.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const k.norm).eventually_mem X',
    cp.eventually ((isOpen_extChartAt_source p).eventually_mem hp)] with w W D
  exact congrArg (fun C:Matrix Ix4 Ix4 ℝ=>C i j) (H.norm_real_tailChart_matrix_pull Q QT p w W D)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_original_selected_tailSweep_continuousAt
#print axioms EMClassification.ClassificationInput.norm_real_original_tail_written_same_tensor_smooth

