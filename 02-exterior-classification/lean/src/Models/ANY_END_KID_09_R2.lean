import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_ANY_END_KID_08_R2

import TOD2_NORM_CUT_CONNECTION_GERM
import TOD2_NORM_CUT_PHYSICAL_SECOND_REGULAR_R2
import TOD2_NORM_ORIGINAL_FAR_CHART_GERM

/-! One compact typed producer for the original fixed cut germ.
Consumers use the same G, j, n, h and K and do not reconstruct
normal compatibility or regularity inside later curvature algebra. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2200000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

structure anyEnd_OriginalCutGeomGerm (G : Cov2) (j N : E→F)
    (h K : SpatialCov2) (x : E) : Prop where
  regj : ContDiffAt ℝ (2+1) j x
  regN : DifferentiableAt ℝ N x
  regL : ∀U V,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y U V) x
  regK : ∀U V,DifferentiableAt ℝ (fun y=>endMatrixPair (K y) U V) x
  split : ∀ᶠ y in 𝓝 x,∀U V,immersionSecond G j y U V=
    (fderiv ℝ j y) (normCutIntrinsicGamma h y U V)+endMatrixPair (K y) U V • N y
  normal : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1
  orthogonal : ∀ᶠ y in 𝓝 x,∀U,chartB G (j y) (N y) (fderiv ℝ j y U)=0
  spatial : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_cut_geometry_actual_germ
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M)
    (O : Set E) (ho : IsOpen O) (outer : ∀y∈O,H.R<‖y‖)
    (dom : ∀y∈O,H.selectedEnd.ι y∈(extChartAt STModel p).source)
    (inv : ∀y∈O,IsUnit (H.endMetric y).det) (x : E) (hx : x∈O) :
    anyEnd_OriginalCutGeomGerm (coordTensor H.raw.g p) (H.endMap p) (H.normOriginalEndNormalWritten p)
      H.endMetric H.endSecond x := by
  have reg (i k : Ix3) : ContDiffOn ℝ ∞ (fun y=>H.endMetric y i k) O :=
    fun y hy=>(H.norm_actual_original_endMetric_contDiffAt_top p (outer y hy) (dom y hy) i k).contDiffWithinAt
  obtain ⟨split,normal⟩ := H.norm_true_initial_cut_shape_on_germ p (outer x hx) (dom x hx) ((ho.eventually_mem hx).mono inv)
  refine ⟨(H.norm_actual_original_endMap_contDiffAt_top p (outer x hx) (dom x hx)).of_le (by simp),
    (H.norm_original_end_normal_actual_contDiffAt p O ho outer dom inv x hx).differentiableAt (by simp),
    fun U V=>(norm_cut_intrinsic_connection_actual_smooth_at H.endMetric O ho reg inv x U V hx).differentiableAt (by simp),
    ?_,split,normal.mono (fun _ e=>e.1),normal.mono (fun _ e=>e.2),
    (H.endMetric_germ p (outer x hx) (dom x hx)).self_of_nhds⟩
  intro U V
  unfold endMatrixPair
  apply DifferentiableAt.fun_sum
  intro a _
  apply DifferentiableAt.fun_sum
  intro b _
  exact ((H.norm_original_end_actual_K_coeff_differentiable p O ho outer dom inv x hx a b).mul_const _).mul_const _

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_cut_geometry_actual_germ

