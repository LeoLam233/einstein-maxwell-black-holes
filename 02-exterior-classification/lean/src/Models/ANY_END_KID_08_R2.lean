import TOD2_NORM_CUT_PHYSICAL_SECOND_REGULAR_R2
import TOD2_ANY_END_KID_07_R3

import TOD2_NORM_ACTUAL_NORMAL_REGULAR_R4
import TOD2_NORM_GAUSS_CODAZZI_R2

/-! Regularity of just the true physical second-form germs, at
one original cut point. This small head does not elaborate the
full global Gauss/Codazzi argument by conversion. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4450
set_option maxHeartbeats 1750000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem anyEnd_norm_cut_immersion_second_actual_differentiable (G : Cov2) (j : E→F) (x U V : E)
    (hJ : ContDiffAt ℝ (2+1) j x) (hG : MetricConnectionAt G (j x)) :
    DifferentiableAt ℝ (fun y=>immersionSecond G j y U V) x := by
  have J₁ : ContDiffAt ℝ (1+1) (fderiv ℝ j) x := hJ.fderiv_right (m:=2) (by decide)
  have J₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ j)) x := J₁.fderiv_right (m:=1) (by decide)
  have hA (p : E) : DifferentiableAt ℝ (fun y=>fderiv ℝ j y p) x :=
    (J₁.clm_apply contDiffAt_const).differentiableAt (by decide)
  have B : DifferentiableAt ℝ (fun y=>chartGamma G (j y)) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x hG.Γ (hJ.differentiableAt (by decide))
  simp_rw [immersionSecond_apply]
  exact (((J₂.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by decide)).add
    ((B.clm_apply (hA U)).clm_apply (hA V))

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_end_actual_K_coeff_differentiable
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (O : Set E) (ho : IsOpen O)
    (outer : ∀y∈O,H.R<‖y‖)
    (dom : ∀y∈O,H.selectedEnd.ι y∈(extChartAt STModel p).source)
    (inv : ∀y∈O,IsUnit (H.endMetric y).det) (x : E) (hx : x∈O) (i k : Ix3) :
    DifferentiableAt ℝ (fun y=>H.endSecond y i k) x := by
  let G := coordTensor H.raw.g p
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let u := endUnitAxis i
  let v := endUnitAxis k
  have target : j x∈(extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (dom x hx)
  have JJ : ContDiffAt ℝ ∞ j x :=
    H.norm_actual_original_endMap_contDiffAt_top p (outer x hx) (dom x hx)
  have J : ContDiffAt ℝ (2+1) j x := JJ.of_le (by simp)
  have D : DifferentiableAt ℝ N x :=
    (H.norm_original_end_normal_actual_contDiffAt p O ho outer dom inv x hx).differentiableAt (by simp)
  have X := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p (j x) target
  have B : DifferentiableAt ℝ (fun y=>chartB G (j y)) x :=
    DifferentiableAt.comp (g:=chartB G) (f:=j) x (X.B.differentiableAt (by decide)) (J.differentiableAt (by decide))
  have Q : DifferentiableAt ℝ (fun y=>immersionSecond G j y u v) x :=
    anyEnd_norm_cut_immersion_second_actual_differentiable G j x u v J X
  have reg : DifferentiableAt ℝ (fun y=> -chartB G (j y) (N y) (immersionSecond G j y u v)) x :=
    ((B.clm_apply D).clm_apply Q).neg
  exact reg.congr_of_eventuallyEq ((ho.eventually_mem hx).mono (fun y hy=>
    H.norm_original_end_second_form_same_chart p (outer y hy) (dom y hy) i k))

end
end EMClassification
#print axioms EMClassification.anyEnd_norm_cut_immersion_second_actual_differentiable
#print axioms EMClassification.OriginalKIDEndContext.norm_original_end_actual_K_coeff_differentiable


