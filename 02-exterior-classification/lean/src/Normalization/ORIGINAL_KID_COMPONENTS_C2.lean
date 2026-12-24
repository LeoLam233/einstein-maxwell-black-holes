import TOD2_NORM_ORIGINAL_KID_ROWS_C1

/-! For the values of the actual original Killing field (as
opposed to its skew derivative), the true metric and the
end normal give the full ordinary C² directly. This is the
smoothness input to differentiate the genuine lapse twice. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2050000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_Killing_rows_are_C2
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→∀a:Ix4,
      ContDiffAt ℝ 2 (fun y=>H.normOriginalGlobalKillingRows y a) x := by
  obtain ⟨R,hR,P⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,fun x hx a=>?_⟩
  let p := H.selectedEnd.ι x
  let O := normEndTailGerm H p R
  let j := H.endMap p
  let G := coordTensor H.g p
  let N := H.normOriginalEndNormalWritten p
  let V := normWrittenFlowV (H.normWrittenOriginalFlow p)
  obtain ⟨ho,xO,out,dom,inv,_⟩ := P x hx
  have hX := out x xO
  have hp := dom x xO
  have z : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let conn := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (j x) z
  have jreg : ContDiffAt ℝ ∞ j x := H.norm_actual_original_endMap_contDiffAt_top p hX hp
  have nreg : ContDiffAt ℝ ∞ N x :=
    H.norm_original_end_normal_actual_contDiffAt p O ho out dom inv x xO
  have treg : ContDiffAt ℝ 2 V (j x) := (H.norm_original_true_written_killing p z).1
  have B : ContDiffAt ℝ 2 (fun y=>chartB G (j y)) x :=
    conn.B.comp x (jreg.of_le (by simp))
  have W : ContDiffAt ℝ 2 (fun y=>V (j y)) x := treg.comp x (jreg.of_le (by simp))
  have frame : ContDiffAt ℝ 2 (fun y=>normCutWrittenFrame j N y a) x := by
    induction a using Fin.cases with
    | zero => exact nreg.of_le (by simp)
    | succ i =>
      exact (jreg.fderiv_right (m:=2) (by simp)).clm_apply contDiffAt_const
  have loc : ContDiffAt ℝ 2 (fun y=>normCutKillingComponent G j N V y a) x :=
    (B.clm_apply W).clm_apply frame
  exact loc.congr_of_eventuallyEq (H.norm_original_GlobalKilling_local_function p x hX hp a)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_Killing_rows_are_C2

