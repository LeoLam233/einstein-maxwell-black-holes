import TOD2_NORM_GLOBAL_KID_ACTUAL_POINT_TRANSPORT_R15
import TOD2_ANY_END_KID_10_R2

import TOD2_NORM_KILLING_SKEW_TRANSPORT_R15
import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_NORM_GLOBAL_KILLING_LOCAL_DERIVATIVES_R2
import TOD2_NORM_ADAPTED_CONNECTION_COEFFICIENTS_R2
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME

/-! Wire the actual global scalar T and L to the original h,K
and actual physical Rm, all read in one original-cut germ.
Each ∂T also keeps its exact leading L row for the secant limit. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 4350
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S₀ : Type*} [TopologicalSpace M] [TopologicalSpace S₀]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S₀]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S₀]

theorem OriginalKIDEndContext.norm_original_KID_point_transport_from_Rm
    (H : OriginalKIDEndContext (M:=M) (S:=S₀)) (p : M) (x : E)
    (hx : H.R<‖x‖) (hp : H.selectedEnd.ι x∈(extChartAt STModel p).source)
    (germ : anyEnd_OriginalCutGeomGerm (coordTensor H.raw.g p) (H.endMap p) (H.normOriginalEndNormalWritten p)
      H.endMetric H.endSecond x)
    (unit : IsUnit (H.endMetric x).det) (i : Ix3) (a b : Ix4)
    (K Γ R B S : ℝ) (k0 : 0≤K) (g0 : 0≤Γ) (b0 : 0≤B)
    (inverse : ∀j l,|((H.endMetric x)⁻¹) j l|≤2)
    (ku : ∀j l,|H.endSecond x j l|≤K)
    (gu : ∀j k l,|normCutIntrinsicGamma H.endMetric x (endUnitAxis j) (endUnitAxis k) l|≤Γ)
    (ru : let e:=normCutWrittenFrame (H.endMap p) (H.normOriginalEndNormalWritten p) x
          ∀j k l m,|normLowerCurvature (coordTensor H.raw.g p) (H.endMap p x) (e j) (e k) (e l) (e m)|≤R)
    (Tbound : ∀j,|H.normOriginalGlobalKillingRows x j|≤B)
    (Lbound : ∀j k,|H.normOriginalGlobalKillingSkew x j k|≤S) :
    let A := 7*K+Γ
    let T := fun y=>H.normOriginalGlobalKillingRows y a
    let L := fun y=>H.normOriginalGlobalKillingSkew y a b
    (DifferentiableAt ℝ T x ∧ DifferentiableAt ℝ L x) ∧
    |fderiv ℝ T x (endUnitAxis i)-H.normOriginalGlobalKillingSkew x i.succ a|≤4*A*B ∧
    |fderiv ℝ T x (endUnitAxis i)|≤S+4*A*B ∧
    |fderiv ℝ L x (endUnitAxis i)|≤36*B*R+8*A*S := by
  intro A T L
  let G := coordTensor H.raw.g p
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let V := normWrittenFlowV (H.raw.normWrittenOriginalFlow p)
  let h := H.endMetric
  let e := normCutWrittenFrame j N x
  let W := V (j x)
  let C := normOriginalCutConnCoeff h H.endSecond x i
  let U := normTrueFrameUpper G j h x (N x) W
  have hz : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let M₁ := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p (j x) hz
  have reg := H.raw.norm_original_true_written_killing p hz
  have regj : ContDiffAt ℝ (1+1) j x := germ.regj.of_le (by decide)
  have a0 : 0≤A := by positivity
  have E_T (j₀ : Ix4) : H.normOriginalGlobalKillingRows x j₀=normCutKillingComponent G j N V x j₀ :=
    H.norm_original_GlobalKilling_written_exact p x hx hp j₀
  have E_L (j₀ k : Ix4) : H.normOriginalGlobalKillingSkew x j₀ k=normCutKillingSkew G j N V x j₀ k :=
    H.norm_original_GlobalKillingSkew_written_exact p x hx hp j₀ k
  have val (j₀ : Ix4) : |normCutKillingComponent G j N V x j₀|≤B := by rw [←E_T j₀];exact Tbound j₀
  have sk (j₀ k : Ix4) : |normCutKillingSkew G j N V x j₀ k|≤S := by rw [←E_L j₀ k];exact Lbound j₀ k
  have cprice (j₀ k : Ix4) : |C j₀ k|≤A := by
    exact (norm_cut_adapted_actual_conn_slot_price h H.endSecond x i 2 K Γ
      (by norm_num) k0 g0 inverse ku gu j₀ k).trans_eq (by change (3*2+1)*K+Γ=7*K+Γ;ring)
  have ce (j₀ : Ix4) : normCutPullNabla G j (fun y=>normCutWrittenFrame j N y j₀) x (endUnitAxis i)=
      ∑k,C j₀ k • e k :=
    norm_cut_adapted_same_frame_connection_read G j N h H.endSecond x i M₁ regj germ.regN germ.spatial unit
      germ.split.self_of_nhds germ.orthogonal germ.normal j₀
  have ue : W=∑k,U k • e k :=
    norm_original_upper_components_expand_same_vector G j h x (N x) W M₁
      germ.normal.self_of_nhds germ.orthogonal.self_of_nhds germ.spatial unit
  have ub (k : Ix4) : |U k|≤6*B := by
    induction k using Fin.cases with
    | zero =>
      change |-normCutKillingComponent G j N V x 0|≤_
      rw [abs_neg]
      exact (val 0).trans (by linarith only [b0])
    | succ k =>
      change |normCutRaisedTangential G j h x W k|≤_
      exact (norm_original_frame_raise_actual_tangent_price G j h x W 2 B (by norm_num)
        inverse (fun l=>val l.succ) k).trans_eq (by ring)
  have rd := H.norm_original_global_KID_cut_derivative_read p x hx hp a b
    (anyEnd_norm_cut_killing_rows_differentiable G j N V x M₁ regj germ.regN reg.1 a b)
  have edT : fderiv ℝ T x=fderiv ℝ (fun y=>normCutKillingComponent G j N V y a) x := rd.2.1
  have edL : fderiv ℝ L x=fderiv ℝ (fun y=>normCutKillingSkew G j N V y a b) x := rd.2.2
  have O := (norm_cut_actual_Killing_component_first_derivatives G j N V x i a b
    M₁ regj germ.regN reg.1 reg.2).1
  let g := chartB G (j x)
  let Y := normCutPullNabla G j (fun y=>normCutWrittenFrame j N y a) x (endUnitAxis i)
  have d : fderiv ℝ T x (endUnitAxis i)=H.normOriginalGlobalKillingSkew x i.succ a+g W Y := by
    rw [edT,E_L i.succ a]
    exact O
  have gb : |g W Y|≤4*A*B :=
    norm_four_slots_actual_linear_read_price (g W).toLinearMap (g W) (fun _=>rfl)
      e (C a) Y (ce a) A B a0 (cprice a) val
  refine ⟨rd.1,?_,?_,?_⟩
  · rw [d,add_sub_cancel_left]
    exact gb
  · rw [d]
    exact (abs_add_le _ _).trans (add_le_add (Lbound i.succ a) gb)
  · rw [edL]
    exact (norm_cut_actual_killing_skew_budget G j N V x i a b M₁ regj germ.regN reg.1 reg.2
      A R S (6*B) a0 (by positivity) (fun k=>U k) C ue ub ce cprice sk ru).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_KID_point_transport_from_Rm


