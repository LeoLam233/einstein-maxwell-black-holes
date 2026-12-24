import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2
import TOD2_ANY_END_KID_05_R2

import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_ROWS
import TOD4_ACTUAL_EXTERIOR_ONE_R6
import TOD4_KOMAR_TRUE_LOWER_HESSIAN_R3
import TOD4_ACTUAL_MAXWELL_CLOSED_R3

/-! Define the global scalar skew rows as half d(T♭) on the
original framed cut. The actual rechart theorem then proves these
are the same ∇T rows differentiated in each written chart. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4150
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem anyEnd_norm_chartB_eq_bilinear_from_same_axes (G : Cov2) (x u v : F)
    (B : ChartBilinear) (h : ∀i j,G x i j=B (eAxis i) (eAxis j)) :
    chartB G x u v=B u v := by
  rw [chartB_eval]
  simp_rw [h]
  conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def anyEnd_normChartNablaAsLinear (G : Cov2) (V : F→F) (x : F) : F→L[ℝ]F :=
  fderiv ℝ V x+(chartGamma G x).flip (V x)

theorem anyEnd_norm_chartNabla_asLinear_apply (G : Cov2) (V : F→F) (x a : F) :
    anyEnd_normChartNablaAsLinear G V x a=normChartNabla G V x a := rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_written_generators_eq_germ
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (z : F)
    (hz : z∈(extChartAt STModel p).target) :
    writtenGenerator H.raw.flow p=ᶠ[𝓝 z] normWrittenFlowV (H.raw.normWrittenOriginalFlow p) :=
  ((isOpen_extChartAt_target p).eventually_mem hz).mono
    (fun x hx=>(writtenGenerator_eq_actual H.raw p x hx).trans
      (H.raw.norm_original_generator_is_same_T p hx).symm)

theorem OriginalKIDEndContext.norm_original_written_exterior_reads_two_KID
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (z a b : F)
    (hz : z∈(extChartAt STModel p).target) :
    let G := coordTensor H.raw.g p
    let V := normWrittenFlowV (H.raw.normWrittenOriginalFlow p)
    let A : ActualCovector M := fun y=>H.raw.g y (H.raw.T y)
    chartB (coordTensor (actualExteriorOne A) p) z a b=
      2*chartB G z (normChartNabla G V z a) b := by
  intro G V A
  let W := writtenGenerator H.raw.flow p
  let B := (2:ℝ) • (chartB G z).comp (anyEnd_normChartNablaAsLinear G V z)
  let conn := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p z hz
  have eq : W=ᶠ[𝓝 z] V := H.norm_original_written_generators_eq_germ p z hz
  have reg := H.raw.norm_original_true_written_killing p hz
  have dW : DifferentiableAt ℝ W z :=
    (reg.1.differentiableAt (by decide)).congr_of_eventuallyEq eq
  have n (u : F) : normChartNabla G W z u=normChartNabla G V z u := by
    unfold normChartNabla
    rw [eq.fderiv_eq,eq.self_of_nhds]
  have skew (u v : F) : chartB G z (normChartNabla G W z u) v+
      chartB G z u (normChartNabla G W z v)=0 := by
    rw [n,n]
    exact reg.2.self_of_nhds u v
  have axes (i k : Ix4) : coordTensor (actualExteriorOne A) p z i k=B (eAxis i) (eAxis k) := by
    rw [actualKillingTwo_is_exteriorOne H.raw p z hz]
    change writtenKillingTwo G W z i k=B (eAxis i) (eAxis k)
    rw [writtenKillingTwo_eq_twoNabla_point G W z conn dW skew,n]
    rfl
  exact (anyEnd_norm_chartB_eq_bilinear_from_same_axes _ _ a b B axes).trans (by rfl)

def OriginalKIDEndContext.normOriginalGlobalKillingSkew
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (x : E) (a b : Ix4) : ℝ :=
  actualExteriorOne (fun y=>H.raw.g y (H.raw.T y)) (H.selectedEnd.ι x)
    (H.normOriginalGlobalCutFrame x a) (H.normOriginalGlobalCutFrame x b)/2

theorem OriginalKIDEndContext.norm_original_GlobalKillingSkew_written_exact
    (H : OriginalKIDEndContext (M:=M) (S:=S)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source) (a b : Ix4) :
    H.normOriginalGlobalKillingSkew x a b=
      normCutKillingSkew (coordTensor H.raw.g p) (H.endMap p) (H.normOriginalEndNormalWritten p)
        (normWrittenFlowV (H.raw.normWrittenOriginalFlow p)) x a b := by
  let e := extChartAt STModel p
  let q := H.selectedEnd.ι x
  let z := H.endMap p x
  let P : MetricField M := actualExteriorOne (fun y=>H.raw.g y (H.raw.T y))
  let U := H.normOriginalGlobalCutFrame x a
  let V := H.normOriginalGlobalCutFrame x b
  have hz : z∈e.target := e.map_source hp
  have read : chartB (coordTensor P p) z (chartForward p q U) (chartForward p q V)=P q U V := by
    rw [chartB_physical]
    change P (e.symm (e q)) (mfderiv STModel STModel e.symm (e q) (chartForward p q U))
      (mfderiv STModel STModel e.symm (e q) (chartForward p q V))=P q U V
    have iU : mfderiv STModel STModel e.symm (e q) (chartForward p q U)=U :=
      physicalTangent_chart_right_inverse_at_source p q hp U
    have iV : mfderiv STModel STModel e.symm (e q) (chartForward p q V)=V :=
      physicalTangent_chart_right_inverse_at_source p q hp V
    rw [iU,iV,e.left_inv hp]
  have K := H.norm_original_written_exterior_reads_two_KID p z (chartForward p q U) (chartForward p q V) hz
  have Ka : chartForward p q U=normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x a :=
    H.norm_original_GlobalFrame_written_exact p x hx hp a
  have Kb : chartForward p q V=normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x b :=
    H.norm_original_GlobalFrame_written_exact p x hx hp b
  dsimp only at K
  rw [read,Ka,Kb] at K
  change P q U V/2=_
  exact (congrArg (fun r:ℝ=>r/2) K).trans (by unfold normCutKillingSkew;ring)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_written_exterior_reads_two_KID
#print axioms EMClassification.OriginalKIDEndContext.norm_original_GlobalKillingSkew_written_exact

