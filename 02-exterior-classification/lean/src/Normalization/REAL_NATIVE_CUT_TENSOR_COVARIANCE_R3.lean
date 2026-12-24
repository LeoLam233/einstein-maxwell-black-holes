import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7

/-! Arbitrary-direction readback of the actual original
stationary cut tensor. Both slots are evaluated on the
true original H and the same frame. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3000000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

def normRealCutPullLinear (x : E) : (ℝ×E)→L[ℝ]TVec (H.selectedEnd.ι x) :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (H.T (H.selectedEnd.ι x))).comp
    (ContinuousLinearMap.fst ℝ ℝ E))+
  (mfderiv CutModel STModel H.selectedEnd.ι x).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem norm_real_native_tail_bilinear_is_original_cut
    (Q : MetricField M) (z U W : V4) :
    chartB (H.normRealTailWrittenTensor Q) z U W=
      H.normRealFlowCutTensor Q (normOriginalTailFrame.symm z).2
        (normOriginalTailFrame.symm U) (normOriginalTailFrame.symm W) := by
  let x := (normOriginalTailFrame.symm z).2
  let A := (H.normRealCutPullLinear x).comp normOriginalTailFrame.symm.toContinuousLinearMap
  let G := Q (H.selectedEnd.ι x)
  have fixedRight (i : Ix4) :
      chartB (H.normRealTailWrittenTensor Q) z (eAxis i) W=G (A (eAxis i)) (A W) := by
    have C := norm_chart_covector_eq_from_axes
      (fun _=>chartB (H.normRealTailWrittenTensor Q) z (eAxis i))
      (fun _=>(G (A (eAxis i))).comp A) z
      (fun j=>chartB_axes (H.normRealTailWrittenTensor Q) z i j)
    exact congrArg (fun f:V4→L[ℝ]ℝ=>f W) C
  change chartB (H.normRealTailWrittenTensor Q) z U W=G (A U) (A W)
  rw [←sum_smul_eAxis U]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,fixedRight]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_native_tail_bilinear_is_original_cut
