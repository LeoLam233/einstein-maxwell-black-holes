import TOD2_NORM_ACTUAL_NORMAL_REGULAR_R4
import TOD2_ANY_END_KID_06_R3

import TOD2_NORM_ACTUAL_CUT_SHAPE_R2
import TOD2_NORM_INTRINSIC_NORMAL_R2
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! No regularity of the supplied original normal is assumed.
Project the constant base normal off the actual cut, then compare
orientation to the given continuous time direction. The local
formula is the true original normal by orthogonality and uniqueness. -/
namespace EMClassification
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 5300000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem anyEnd_norm_original_projected_normal_contDiffAt
    (G : Cov2) (j : E→F) (h : SpatialCov2) (O : Set E) (ho : IsOpen O)
    (x : E) (hx : x∈O) (Z : F)
    (hj : ContDiffAt ℝ ∞ j x) (g : ContDiffAt ℝ ∞ (chartB G) (j x))
    (hs : ∀ i k,ContDiffOn ℝ ∞ (fun y=>h y i k) O)
    (hinv : ∀ y∈O,IsUnit (h y).det) :
    ContDiffAt ℝ ∞ (fun y=>normCutOrthogonalPart G j h y Z) x := by
  have I := hj.fderiv_right (m:=∞) (by simp)
  have J : ContDiffAt ℝ ∞ (fun y=>chartB G (j y)) x := g.comp x hj
  have P (i : Ix3) : ContDiffAt ℝ ∞ (fun y=>normCutProjectTangentCoord G j h y Z i) x := by
    have e (y : E) : normCutProjectTangentCoord G j h y Z i=
        ∑ k,((h y)⁻¹) i k*chartB G (j y) (fderiv ℝ j y (endUnitAxis k)) Z := rfl
    simp_rw [e]
    apply ContDiffAt.sum
    intro k _
    have a := (actualMatrix_inverse_coefficient_contDiffOn O h hs
      (fun y hy=>(hinv y hy).ne_zero) i k).contDiffAt (ho.mem_nhds hx)
    have t := I.clm_apply (contDiffAt_const (c:=endUnitAxis k))
    exact a.mul ((J.clm_apply t).clm_apply contDiffAt_const)
  have P' : ContDiffAt ℝ ∞ (fun y=>normCutProjectTangentCoord G j h y Z) x := by
    have eq : (fun y=>normCutProjectTangentCoord G j h y Z)=
        fun y=>∑ i,(normCutProjectTangentCoord G j h y Z i) • endUnitAxis i :=
      funext (fun y=>(sum_smul_endUnitAxis (normCutProjectTangentCoord G j h y Z)).symm)
    rw [eq]
    apply ContDiffAt.sum
    intro i _
    exact (P i).smul contDiffAt_const
  exact contDiffAt_const.sub (I.clm_apply P')

theorem anyEnd_norm_cut_projection_zero_for_normal
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (Z : F)
    (orth : ∀v,chartB G (j x) (fderiv ℝ j x v) Z=0) :
    normCutOrthogonalPart G j h x Z=Z := by
  unfold normCutOrthogonalPart normCutProjectTangentCoord
  simp_rw [orth]
  rw [show (fun _ : Ix3=>(0:ℝ))=0 from rfl,Matrix.mulVec_zero]
  change Z-fderiv ℝ j x 0=Z
  rw [map_zero,sub_zero]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace OriginalKIDEndContext
variable (H : OriginalKIDEndContext (M:=M) (S:=S))

theorem norm_original_end_normal_actual_contDiffAt (p : M) (O : Set SpaceModel) (ho : IsOpen O)
    (outer : ∀ y∈O,H.R<‖y‖)
    (dom : ∀y∈O,H.selectedEnd.ι y∈(extChartAt STModel p).source)
    (inv : ∀y∈O,IsUnit (H.endMetric y).det) (x : SpaceModel) (hx : x∈O) :
    ContDiffAt ℝ ∞ (H.normOriginalEndNormalWritten p) x := by
  let e := extChartAt STModel p
  let G := coordTensor H.raw.g p
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let U := fun y=>normCutOrthogonalPart G j H.endMetric y (N x)
  let W := fun y=>chartForward p (H.selectedEnd.ι y) (H.raw.timeDirection (H.selectedEnd.ι y))
  have target (y : E) (hy : y∈O) : j y∈e.target := e.map_source (dom y hy)
  have J (y : E) (hy : y∈O) : ContDiffAt ℝ ∞ j y :=
    H.norm_actual_original_endMap_contDiffAt_top p (outer y hy) (dom y hy)
  have GG := (actualChartB_smooth H.raw.g H.raw.g_smooth p).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds (target x hx))
  have B : ContDiffAt ℝ ∞ (fun y=>chartB G (j y)) x := GG.comp x (J x hx)
  have Hh (i k : Ix3) : ContDiffOn ℝ ∞ (fun y=>H.endMetric y i k) O :=
    fun y hy=>(H.norm_actual_original_endMetric_contDiffAt_top p (outer y hy) (dom y hy) i k).contDiffWithinAt
  have uc : ContDiffAt ℝ ∞ U x :=
    anyEnd_norm_original_projected_normal_contDiffAt G j H.endMetric O ho x hx (N x) (J x hx) GG Hh inv
  have su (y : E) (hy : y∈O) : chartB G (j y) (N y) (N y)= -1 ∧
      ∀v,chartB G (j y) (N y) (fderiv ℝ j y v)=0 :=
    H.norm_same_written_end_normal_unit_and_ortho p (outer y hy) (dom y hy)
  have sym (y : E) (v w : F) : chartB G (j y) v w=chartB G (j y) w v :=
    chartB_symm H.raw.g H.raw.lorentz p (j y) v w
  have atx : U x=N x := anyEnd_norm_cut_projection_zero_for_normal G j H.endMetric x (N x)
    (fun v=>(sym x _ _).trans ((su x hx).2 v))
  have fw (y : E) (hy : y∈O) : chartB G (j y) (N y) (W y)<0 := by
    have q := H.selectedEnd.normal_actual y (H.beyond_original_radius.trans (outer y hy))
    have e' := H.raw.chartPair p (dom y hy) (H.selectedEnd.normal y) (H.raw.timeDirection (H.selectedEnd.ι y))
    exact e'.trans_lt q.2.1.2
  have w0 := H.raw.direction_continuous p
  let w := fun z:F=> chartForward p (e.symm z) (H.raw.timeDirection (e.symm z))
  have wc : ContinuousAt w (j x) := w0.continuousAt ((isOpen_extChartAt_target p).mem_nhds (target x hx))
  have eW : (fun y=>w (j y))=ᶠ[𝓝 x] W := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have t : e.symm (j y)=H.selectedEnd.ι y := e.left_inv (dom y hy)
    unfold w W
    rw [t]
  have Wc : ContinuousAt W x := (wc.comp (J x hx).continuousAt).congr_of_eventuallyEq eW.symm
  have orient : ∀ᶠ y in 𝓝 x,chartB G (j y) (U y) (W y)<0 :=
    ((B.continuousAt.clm_apply uc.continuousAt).clm_apply Wc).eventually
      (Iio_mem_nhds (by change chartB G (j x) (U x) (W x)<0; rw [atx]; exact fw x hx))
  have p₀ : 0< -chartB G (j x) (U x) (U x) := by rw [atx,(su x hx).1];norm_num
  have sm := (((B.clm_apply uc).clm_apply uc).neg.sqrt p₀.ne').inv (Real.sqrt_pos_of_pos p₀).ne'
  have reg : ContDiffAt ℝ ∞ (fun y=>normCutNormalizedOrthogonalPart G j H.endMetric y (N x)) x :=
    sm.smul uc
  refine reg.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hx,orient] with y hy fy
  symm
  change normCutNormalizedOrthogonalPart G j H.endMetric y (N x)=N y
  exact norm_cut_canonical_normal_is_actual G j H.endMetric y (N y) (N x) (W y)
    (Filter.Eventually.self_of_nhds (H.endMetric_germ p (outer y hy) (dom y hy))) (inv y hy)
    (sym y) (su y hy).1 (su y hy).2 (fw y hy) fy

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.anyEnd_norm_original_projected_normal_contDiffAt
#print axioms EMClassification.OriginalKIDEndContext.norm_original_end_normal_actual_contDiffAt


