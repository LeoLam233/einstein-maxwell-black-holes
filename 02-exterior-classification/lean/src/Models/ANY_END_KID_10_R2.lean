import TOD2_NORM_GLOBAL_KILLING_LOCAL_DERIVATIVES_R2
import TOD2_ANY_END_KID_09_R2

import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2

/-! The global scalar T and half d(T♭) can be differentiated
using one fixed written chart in a germ of each original cut
point. This is the rechart step, not a bound on the coefficients. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4220
set_option maxHeartbeats 2000000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem anyEnd_norm_cut_written_frame_differentiable
    (j N : E→F) (x : E) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x) (a : Ix4) :
    DifferentiableAt ℝ (fun y=>normCutWrittenFrame j N y a) x := by
  refine Fin.cases ?_ (fun i=>?_) a
  · exact hN
  · exact ((hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const (endUnitAxis i))

theorem anyEnd_norm_cut_killing_rows_differentiable
    (G : Cov2) (j N : E→F) (T : F→F) (x : E)
    (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (a b : Ix4) :
    DifferentiableAt ℝ (fun y=>normCutKillingComponent G j N T y a) x ∧
    DifferentiableAt ℝ (fun y=>normCutKillingSkew G j N T y a b) x := by
  let W : Ix4→E→F := fun k y=>normCutWrittenFrame j N y k
  have dW (k : Ix4) : DifferentiableAt ℝ (W k) x :=
    anyEnd_norm_cut_written_frame_differentiable j N x hj hN k
  have dj := hj.differentiableAt (by decide)
  have dT : DifferentiableAt ℝ (fun y=>T (j y)) x := (hT.differentiableAt (by decide)).comp x dj
  have dg : DifferentiableAt ℝ (fun y=>chartB G (j y)) x :=
    DifferentiableAt.comp (g:=chartB G) (f:=j) x (M.B.differentiableAt (by decide)) dj
  have dΓ : DifferentiableAt ℝ (fun y=>chartGamma G (j y)) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ dj
  have dDT : DifferentiableAt ℝ (fun y=>fderiv ℝ T (j y)) x :=
    ((hT.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).comp x dj
  have dL : DifferentiableAt ℝ (fun y=>normChartNabla G T (j y) (W a y)) x :=
    (dDT.clm_apply (dW a)).add ((dΓ.clm_apply (dW a)).clm_apply dT)
  exact ⟨(dg.clm_apply dT).clm_apply (dW a),(dg.clm_apply dL).clm_apply (dW b)⟩

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_GlobalKillingSkew_local_function
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (a b : Ix4) :
    (fun y=>H.normOriginalGlobalKillingSkew y a b)=ᶠ[𝓝 x]
      (fun y=>normCutKillingSkew (coordTensor H.raw.g p) (H.endMap p) (H.normOriginalEndNormalWritten p)
        (normWrittenFlowV (H.raw.normWrittenOriginalFlow p)) y a b) := by
  have Q := (H.norm_original_tailGerm_open p H.R H.beyond_original_radius.le).eventually_mem
    (show x∈anyEnd_normEndTailGerm H p H.R from ⟨hx,hp⟩)
  exact Q.mono (fun y hy=>H.norm_original_GlobalKillingSkew_written_exact p y hy.1 hy.2 a b)

theorem OriginalKIDEndContext.norm_original_global_KID_cut_derivative_read
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (a b : Ix4)
    (D : let G:=coordTensor H.raw.g p
         let j:=H.endMap p
         let N:=H.normOriginalEndNormalWritten p
         let V:=normWrittenFlowV (H.raw.normWrittenOriginalFlow p)
         DifferentiableAt ℝ (fun y=>normCutKillingComponent G j N V y a) x ∧
         DifferentiableAt ℝ (fun y=>normCutKillingSkew G j N V y a b) x) :
    let G:=coordTensor H.raw.g p
    let j:=H.endMap p
    let N:=H.normOriginalEndNormalWritten p
    let V:=normWrittenFlowV (H.raw.normWrittenOriginalFlow p)
    (DifferentiableAt ℝ (fun y=>H.normOriginalGlobalKillingRows y a) x ∧
     DifferentiableAt ℝ (fun y=>H.normOriginalGlobalKillingSkew y a b) x) ∧
    fderiv ℝ (fun y=>H.normOriginalGlobalKillingRows y a) x=
      fderiv ℝ (fun y=>normCutKillingComponent G j N V y a) x ∧
    fderiv ℝ (fun y=>H.normOriginalGlobalKillingSkew y a b) x=
      fderiv ℝ (fun y=>normCutKillingSkew G j N V y a b) x := by
  dsimp only at D ⊢
  have W := H.norm_original_GlobalKilling_local_function p x hx hp a
  have L := H.norm_original_GlobalKillingSkew_local_function p x hx hp a b
  exact ⟨⟨D.1.congr_of_eventuallyEq W,D.2.congr_of_eventuallyEq L⟩,W.fderiv_eq,L.fderiv_eq⟩

end
end EMClassification
#print axioms EMClassification.anyEnd_norm_cut_killing_rows_differentiable
#print axioms EMClassification.OriginalKIDEndContext.norm_original_GlobalKillingSkew_local_function
#print axioms EMClassification.OriginalKIDEndContext.norm_original_global_KID_cut_derivative_read


