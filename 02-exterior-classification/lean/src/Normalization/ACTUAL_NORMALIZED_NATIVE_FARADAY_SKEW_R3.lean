import TOD2_NORM_ACTUAL_NORMALIZED_BOTH_NATIVE_MAXWELL_RATES_R7
import TOD2_NORM_ACTUAL_STRESS_PULLBACK_R3

/-! The Faraday alternating condition in the local helicity
algebra is the original physical input H.F_alt, not an
emergent condition to prove in the planar PDE. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4360
set_option maxHeartbeats 3900000
local notation "E" => SpaceModel
local notation "V" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V M] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_native_original_Faraday_skew
    (H:ClassificationInput (M:=M) (S:=S)) (z:V) (i j:Ix4) :
    H.normRealTailWrittenTensor H.F z i j= -H.normRealTailWrittenTensor H.F z j i := by
  unfold ClassificationInput.normRealTailWrittenTensor normRealFlowCutTensor
  let p := H.selectedEnd.ι (normOriginalTailFrame.symm z).2
  generalize ((normOriginalTailFrame.symm (eAxis i)).1 • H.T p+
    (mfderiv CutModel STModel H.selectedEnd.ι (normOriginalTailFrame.symm z).2)
      (normOriginalTailFrame.symm (eAxis i)).2)=u
  generalize ((normOriginalTailFrame.symm (eAxis j)).1 • H.T p+
    (mfderiv CutModel STModel H.selectedEnd.ι (normOriginalTailFrame.symm z).2)
      (normOriginalTailFrame.symm (eAxis j)).2)=v
  change H.F p u v= -H.F p v u
  have A := H.F_alt p (u+v)
  simp only [map_add,_root_.add_apply] at A
  linarith only [A,H.F_alt p u,H.F_alt p v]

theorem ClassificationInput.norm_actual_normalized_native_Faraday_skew
    (H:ClassificationInput (M:=M) (S:=S)) (a:ℝ) (Q:E→L[ℝ]E) (z:V) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let J := fluxTransferMatrix L
    let F := Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
    ∀i j:Ix4,F i j= -F j i := by
  intro L J F i j
  have P := norm_actual_Faraday_frame_alt Jᵀ
    (show FourMatrix from H.normRealTailWrittenTensor H.F (L z))
    (H.norm_actual_native_original_Faraday_skew (L z)) i j
  simpa only [normFramePullMat,Matrix.transpose_transpose,F] using P

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_native_original_Faraday_skew
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_native_Faraday_skew
