import DOC_ACTUAL_FLOWBOX_JOINT_DERIVATIVE
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set
open scoped Manifold Topology

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxMap_zero
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4) :
    H.actualFlowboxMap x i 0 = extChartAt STModel x.val x.val := by
  let e := extChartAt STModel x.val
  have hx : x.val ∈ e.source := mem_extChartAt_source x.val
  change e (H.flow.eval 0 (e.symm (e x.val + (0 : SpaceTimeModel)))) = e x.val
  rw [add_zero, e.left_inv hx, H.flow.zero]

noncomputable def ClassificationInput.actualFlowboxLocal
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    OpenPartialHomeomorph (ℝ × (actualFlowboxCoordinate i).ker) SpaceTimeModel :=
  let h := H.actualFlowboxMap_hasFDerivAt x i hi
  h.1.toOpenPartialHomeomorph (H.actualFlowboxMap x i) h.2 (by norm_num)

theorem ClassificationInput.actualFlowboxLocal_apply
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0)
    (a : ℝ × (actualFlowboxCoordinate i).ker) :
    H.actualFlowboxLocal x i hi a = H.actualFlowboxMap x i a :=
  rfl

theorem ClassificationInput.actualFlowboxLocal_zero_mem_source
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    0 ∈ (H.actualFlowboxLocal x i hi).source :=
  let h := H.actualFlowboxMap_hasFDerivAt x i hi
  h.1.mem_toOpenPartialHomeomorph_source h.2 (by norm_num)

theorem ClassificationInput.actualFlowboxLocal_center_mem_target
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    extChartAt STModel x.val x.val ∈ (H.actualFlowboxLocal x i hi).target := by
  let h := H.actualFlowboxMap_hasFDerivAt x i hi
  have hx : H.actualFlowboxMap x i 0 ∈ (H.actualFlowboxLocal x i hi).target :=
    h.1.image_mem_toOpenPartialHomeomorph_target h.2 (by norm_num)
  exact H.actualFlowboxMap_zero x i ▸ hx

theorem ClassificationInput.actualFlowboxLocal_inverse_contDiffAt
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (i : Fin 4)
    (hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0) :
    ContDiffAt ℝ 1 (H.actualFlowboxLocal x i hi).symm (extChartAt STModel x.val x.val) := by
  let h := H.actualFlowboxMap_hasFDerivAt x i hi
  have hx :
      ContDiffAt ℝ 1 (H.actualFlowboxLocal x i hi).symm (H.actualFlowboxMap x i 0) :=
    h.1.to_localInverse h.2 (by norm_num)
  exact H.actualFlowboxMap_zero x i ▸ hx

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxMap_zero
#print axioms EMClassification.ClassificationInput.actualFlowboxLocal
#print axioms EMClassification.ClassificationInput.actualFlowboxLocal_apply
#print axioms EMClassification.ClassificationInput.actualFlowboxLocal_zero_mem_source
#print axioms EMClassification.ClassificationInput.actualFlowboxLocal_center_mem_target
#print axioms EMClassification.ClassificationInput.actualFlowboxLocal_inverse_contDiffAt
