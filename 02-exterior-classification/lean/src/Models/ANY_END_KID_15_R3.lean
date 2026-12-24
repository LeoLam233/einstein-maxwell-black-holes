import TOD2_NORM_ORIGINAL_TAIL_HAMILTONIAN
import TOD2_ANY_END_KID_14_R3

import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_NORM_HAMILTONIAN_SAME_CUT_ASSEMBLED_R5
import TOD2_NORM_PHYSICAL_CUT_EM_PRODUCER_R2

/-! Original-hypothesis producer for the Hamiltonian identity
on the full selected far initial end. The frame is chosen at a
point only; no extra global frame or curvature condition. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4220
set_option maxHeartbeats 2800000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem anyEnd_norm_endMatrixPair_symm_from_coeff (B : Matrix Ix3 Ix3 ℝ) (h : ∀i j,B i j=B j i)
    (a b : E) : endMatrixPair B a b=endMatrixPair B b a := by
  unfold endMatrixPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [h j i]
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_far_same_cut_Hamiltonian
    (H : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let G := coordTensor H.raw.g p
      let FF := coordTensor H.raw.F p
      let j := H.endMap p
      let n := H.normOriginalEndNormalWritten p
      let J := fderiv ℝ j x
      let K := fun a b=>endMatrixPair (H.endSecond x) a b
      let L := normCutIntrinsicGamma H.endMetric
      ∃u:Ix3→E,let e : Ix4→F := Fin.cases (n x) (fun i=>J (u i))
        let AF := normFramePullMat (normFrameRows e) (FF (j x))
        let SC (i k : Ix3) := chartB G (j x) (J (normCutIntrinsicR L x (u i) (u k) (u k))) (J (u i))
        (∀i,‖u i‖≤2) ∧ (∀a b,chartB G (j x) (e a) (e b)=normDFrame a b) ∧
        (∑a,∑b,(AF a b)^2)=(∑i,∑k,SC i k)+(∑i,K (u i) (u i))^2-
          (∑i,∑k,(K (u i) (u k))^2) := by
  obtain ⟨R,hR,B⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,fun x hx=>?_⟩
  let p := H.selectedEnd.ι x
  let Y := H.endMap p x
  let O := anyEnd_normEndTailGerm H p R
  have A := B x hx
  change IsOpen O ∧ x∈O ∧ (∀y∈O,H.R<‖y‖) ∧
      (∀y∈O,H.selectedEnd.ι y∈(extChartAt STModel p).source) ∧
      (∀y∈O,IsUnit (H.endMetric y).det) ∧
      (∀i j,|H.endMetric x i j-(if i=j then 1 else 0)|≤1/6) at A
  obtain ⟨ho,xO,out,dom,inv,small⟩ := A
  have hx₀ := out x xO
  have hp := dom x xO
  have ht : Y∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let G := coordTensor H.raw.g p
  have M₀ := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p Y ht
  have near : ∀ᶠ z in 𝓝 Y,MetricConnectionAt G z :=
    ((isOpen_extChartAt_target p).eventually_mem ht).mono
      (fun z hz=>actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p z hz)
  obtain ⟨em,alt⟩ := H.norm_actual_cut_ambient_EM_same_tensor p x hp
  obtain ⟨u,uB,uO⟩ := H.norm_original_cut_has_actual_adapted_frame x hx₀ small
  have D := H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO
  have ksym : ∀a b,endMatrixPair (H.endSecond x) a b=endMatrixPair (H.endSecond x) b a :=
    anyEnd_norm_endMatrixPair_symm_from_coeff _ (H.norm_actual_cut_shape_symm p x hx₀ hp)
  exact ⟨u,uB,uO,norm_original_actual_hamiltonian_with_Faraday G (coordTensor H.raw.F p)
    (H.endMap p) (H.normOriginalEndNormalWritten p) (normCutIntrinsicGamma H.endMetric)
    (fun y=>endMatrixPair (H.endSecond y)) x M₀ near em alt D.regj D.regN D.regL D.regK
    D.split D.orthogonal D.normal ksym u uO⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_far_same_cut_Hamiltonian

