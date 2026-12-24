import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_ROWS
import TOD2_ANY_END_KID_04_R2

import TOD2_NORM_TRUE_WRITTEN_FRAME_R2
import TOD2_NORM_ACTUAL_KILLING_FLOW_R2
import TOD2_NORM_ORIGINAL_FAR_CHART_GERM

/-! These Killing components are GLOBAL scalar functions of the
original Euclidean end label, not chart-dependent functions whose
radial limits could drift when the ambient writing chart is changed. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4050
set_option maxHeartbeats 2500000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def OriginalKIDEndContext.normOriginalGlobalCutFrame
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (x : E) (a : Ix4) :
    TVec (H.selectedEnd.ι x) :=
  Fin.cases (H.selectedEnd.normal x)
    (fun i=>mfderiv CutModel STModel H.selectedEnd.ι x (endUnitAxis i)) a

def OriginalKIDEndContext.normOriginalGlobalKillingRows
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (x : E) (a : Ix4) : ℝ :=
  H.raw.g (H.selectedEnd.ι x) (H.raw.T (H.selectedEnd.ι x)) (H.normOriginalGlobalCutFrame x a)

theorem OriginalKIDEndContext.norm_original_GlobalFrame_written_exact
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (a : Ix4) :
    chartForward p (H.selectedEnd.ι x) (H.normOriginalGlobalCutFrame x a)=
      normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x a := by
  induction a using Fin.cases with
  | zero => rfl
  | succ i =>
    let y := H.selectedEnd.ι x
    have ht := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
      (show y∈(chartAt SpaceTimeModel p).source by simpa only [extChartAt_source] using hp)
    have v : fderiv ℝ (H.endMap p) x (endUnitAxis i)=
        chartForward p y (mfderiv CutModel STModel H.selectedEnd.ι x (endUnitAxis i)) := by
      change fderiv ℝ ((extChartAt STModel p)∘H.selectedEnd.ι) x (endUnitAxis i)=_
      rw [←mfderiv_eq_fderiv,mfderiv_comp x ht (H.tailCut_diff hx)]
      rfl
    exact v.symm

theorem OriginalKIDEndContext.norm_original_GlobalKilling_written_exact
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (a : Ix4) :
    H.normOriginalGlobalKillingRows x a=
      normCutKillingComponent (coordTensor H.raw.g p) (H.endMap p) (H.normOriginalEndNormalWritten p)
        (normWrittenFlowV (H.raw.normWrittenOriginalFlow p)) x a := by
  let q := H.selectedEnd.ι x
  let e := extChartAt STModel p
  have atgt : H.endMap p x∈e.target := e.map_source hp
  have h := H.raw.norm_original_generator_is_same_T p atgt
  have T : normWrittenFlowV (H.raw.normWrittenOriginalFlow p) (H.endMap p x)=chartForward p q (H.raw.T q) := by
    rw [h]
    have K : e.symm (H.endMap p x)=q := e.left_inv hp
    change chartForward p (e.symm (H.endMap p x)) (H.raw.T (e.symm (H.endMap p x)))=_
    rw [K]
  have Y := H.raw.chartPair p hp (H.raw.T q) (H.normOriginalGlobalCutFrame x a)
  calc
    _ = chartB (coordTensor H.raw.g p) (H.endMap p x) (chartForward p q (H.raw.T q))
          (chartForward p q (H.normOriginalGlobalCutFrame x a)) := Y.symm
    _ = _ := by
      unfold normCutKillingComponent
      rw [T,H.norm_original_GlobalFrame_written_exact p x hx hp a]

theorem OriginalKIDEndContext.norm_original_GlobalKilling_local_function
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (a : Ix4) :
    (fun y=>H.normOriginalGlobalKillingRows y a)=ᶠ[𝓝 x]
      (fun y=>normCutKillingComponent (coordTensor H.raw.g p) (H.endMap p) (H.normOriginalEndNormalWritten p)
        (normWrittenFlowV (H.raw.normWrittenOriginalFlow p)) y a) := by
  have Q := (H.norm_original_tailGerm_open p H.R H.beyond_original_radius.le).eventually_mem
    (show x∈anyEnd_normEndTailGerm H p H.R from ⟨hx,hp⟩)
  exact Q.mono (fun y hy=>H.norm_original_GlobalKilling_written_exact p y hy.1 hy.2 a)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_GlobalFrame_written_exact
#print axioms EMClassification.OriginalKIDEndContext.norm_original_GlobalKilling_written_exact
#print axioms EMClassification.OriginalKIDEndContext.norm_original_GlobalKilling_local_function

