import TOD2_NORM_ORIGINAL_KID_ROWS_C1
import TOD2_ANY_END_KID_17_R3

import TOD2_NORM_GLOBAL_KILLING_LOCAL_DERIVATIVES_R2
import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM

/-! C¹ regularity for the two actual global scalar rows.
This ensures each ordinary physical derivative is continuous
on the closed finite ray used for the original integral estimate. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1500000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem anyEnd_norm_cut_actual_killing_components_contDiffAt_one
    (G : Cov2) (j N : E→F) (T : F→F) (x : E)
    (M : MetricConnectionAt G (j x)) (Γ : ContDiffAt ℝ 1 (chartGamma G) (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : ContDiffAt ℝ 1 N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (a b : Ix4) :
    ContDiffAt ℝ 1 (fun y=>normCutKillingComponent G j N T y a) x ∧
    ContDiffAt ℝ 1 (fun y=>normCutKillingSkew G j N T y a b) x := by
  let W : Ix4→E→F := fun k y=>normCutWrittenFrame j N y k
  have dW (k : Ix4) : ContDiffAt ℝ 1 (W k) x := by
    induction k using Fin.cases with
    | zero => exact hN
    | succ k => exact (hj.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const
  have dj : ContDiffAt ℝ 1 j x := hj.of_le (by decide)
  have dT : ContDiffAt ℝ 1 (fun y=>T (j y)) x :=
    (hT.of_le (by decide : (1:ℕ∞ω)≤1+1)).comp x dj
  have dg : ContDiffAt ℝ 1 (fun y=>chartB G (j y)) x :=
    (M.B.of_le (by decide : (1:ℕ∞ω)≤1+1)).comp x dj
  have dΓ : ContDiffAt ℝ 1 (fun y=>chartGamma G (j y)) x := Γ.comp x dj
  have dDT : ContDiffAt ℝ 1 (fun y=>fderiv ℝ T (j y)) x :=
    (hT.fderiv_right (m:=1) (by simp)).comp x dj
  have dL : ContDiffAt ℝ 1 (fun y=>normChartNabla G T (j y) (W a y)) x :=
    (dDT.clm_apply (dW a)).add ((dΓ.clm_apply (dW a)).clm_apply dT)
  exact ⟨(dg.clm_apply dT).clm_apply (dW a),(dg.clm_apply dL).clm_apply (dW b)⟩

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_KID_rows_are_C1
    (H : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→∀a b:Ix4,
      ContDiffAt ℝ 1 (fun y=>H.normOriginalGlobalKillingRows y a) x ∧
      ContDiffAt ℝ 1 (fun y=>H.normOriginalGlobalKillingSkew y a b) x := by
  obtain ⟨R,hR,P⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,fun x hx a b=>?_⟩
  let p := H.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm H p R
  let j := H.endMap p
  let G := coordTensor H.raw.g p
  let N := H.normOriginalEndNormalWritten p
  let V := normWrittenFlowV (H.raw.normWrittenOriginalFlow p)
  obtain ⟨ho,xO,out,dom,inv,_⟩ := P x hx
  have hX := out x xO
  have hp := dom x xO
  have z : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let conn := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p (j x) z
  have Γ : ContDiffAt ℝ 1 (chartGamma G) (j x) :=
    ((actualChartGamma_smooth H.raw.g H.raw.g_smooth H.raw.lorentz p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds z)).of_le (by simp)
  have jreg : ContDiffAt ℝ (1+1) j x := (H.norm_actual_original_endMap_contDiffAt_top p hX hp).of_le (by simp)
  have nreg : ContDiffAt ℝ 1 N x :=
    (H.norm_original_end_normal_actual_contDiffAt p O ho out dom inv x xO).of_le (by simp)
  have treg : ContDiffAt ℝ (1+1) V (j x) := (H.raw.norm_original_true_written_killing p z).1
  have C := anyEnd_norm_cut_actual_killing_components_contDiffAt_one G j N V x conn Γ jreg nreg treg a b
  exact ⟨C.1.congr_of_eventuallyEq (H.norm_original_GlobalKilling_local_function p x hX hp a),
    C.2.congr_of_eventuallyEq (H.norm_original_GlobalKillingSkew_local_function p x hX hp a b)⟩

end
end EMClassification
#print axioms EMClassification.anyEnd_norm_cut_actual_killing_components_contDiffAt_one
#print axioms EMClassification.OriginalKIDEndContext.norm_original_KID_rows_are_C1


