import TOD2_NORM_GLOBAL_KILLING_LOCAL_DERIVATIVES_R2
import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_NORM_ADAPTED_CONNECTION_COEFFICIENTS_R2

/-! Exact ordinary derivative of the global true T rows.
This does not depend on decay of curvature and retains
the same h,K structure coefficients for differentiating again. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 1550000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_cut_actual_killing_value_transport_components
    (G : Cov2) (j N : E→F) (T : F→F) (x : E)
    (i : Ix3) (a : Ix4) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (kill : normKillingNear G T (j x))
    (C : Ix4→ℝ)
    (conn : normCutPullNabla G j (fun y=>normCutWrittenFrame j N y a) x (endUnitAxis i)=
      ∑b,C b • normCutWrittenFrame j N x b) :
    fderiv ℝ (fun y=>normCutKillingComponent G j N T y a) x (endUnitAxis i)=
      normCutKillingSkew G j N T x i.succ a+∑b,C b*normCutKillingComponent G j N T x b := by
  let P := chartB G (j x) (T (j x))
  have S := congrArg (fun v:F=>P v) conn
  simp only [map_sum,map_smul,smul_eq_mul] at S
  have D := (norm_cut_actual_Killing_component_first_derivatives G j N T x i a a M hj hN hT kill).1
  exact D.trans (congrArg (fun z:ℝ=>normCutKillingSkew G j N T x i.succ a+z) S)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_actual_KID_first_exact
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→∀i:Ix3,∀a:Ix4,
      fderiv ℝ (fun y=>H.normOriginalGlobalKillingRows y a) x (endUnitAxis i)=
        H.normOriginalGlobalKillingSkew x i.succ a+
          ∑k,normOriginalCutConnCoeff H.endMetric H.endSecond x i a k*H.normOriginalGlobalKillingRows x k := by
  obtain ⟨R,hR,Pack⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,fun x hx i a=>?_⟩
  let p := H.selectedEnd.ι x
  let O := normEndTailGerm H p R
  let g := coordTensor H.g p
  let j := H.endMap p
  let n := H.normOriginalEndNormalWritten p
  let V := normWrittenFlowV (H.normWrittenOriginalFlow p)
  obtain ⟨ho,xO,out,dom,inv,_⟩ := Pack x hx
  let D := H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO
  have hp := dom x xO
  have hX := out x xO
  have hz : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let c := actualMetricConnectionAt H.g H.g_smooth H.lorentz p (j x) hz
  have rj : ContDiffAt ℝ (1+1) j x := D.regj.of_le (by decide)
  have rV := H.norm_original_true_written_killing p hz
  have L := norm_cut_adapted_same_frame_connection_read g j n H.endMetric H.endSecond x i c
    rj D.regN D.spatial (inv x xO) D.split.self_of_nhds D.orthogonal D.normal a
  have q := norm_cut_actual_killing_value_transport_components g j n V x i a c rj D.regN rV.1 rV.2
    (normOriginalCutConnCoeff H.endMetric H.endSecond x i a) L
  have ev := H.norm_original_GlobalKilling_local_function p x hX hp a
  have R (k : Ix4) : H.normOriginalGlobalKillingRows x k=normCutKillingComponent g j n V x k :=
    H.norm_original_GlobalKilling_written_exact p x hX hp k
  have S := H.norm_original_GlobalKillingSkew_written_exact p x hX hp i.succ a
  rw [ev.fderiv_eq,S]
  simp_rw [R]
  exact q

end
end EMClassification
#print axioms EMClassification.norm_cut_actual_killing_value_transport_components
#print axioms EMClassification.ClassificationInput.norm_original_actual_KID_first_exact

