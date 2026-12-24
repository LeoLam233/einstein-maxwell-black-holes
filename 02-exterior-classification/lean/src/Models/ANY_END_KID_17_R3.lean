import TOD2_NORM_ORIGINAL_FAR_ACTUAL_RM_AND_F_R5
import TOD2_ANY_END_KID_16_R3

import TOD2_NORM_ORIGINAL_TAIL_FARADAY_RATE_R7
import TOD2_NORM_ORIGINAL_NONORTHOGONAL_CURVATURE_PRICE_R6
import TOD2_NORM_ORIGINAL_CUT_TENSOR_BACKREAD_R5

/-! C30R L347–354, fully within the original allowed data.
One radius and two constants control every slot of actual
Maxwell and Rm in the same n+J ordinary frame used by KID. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 4350
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S₀ : Type*} [TopologicalSpace M] [TopologicalSpace S₀]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S₀]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S₀]

theorem OriginalKIDEndContext.norm_original_far_actual_full_curv_F
    (H : OriginalKIDEndContext (M:=M) (S:=S₀)) :
    ∃R≥max H.R 1,∃C>0,∃MF>0,∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let G := coordTensor H.raw.g p
      let FF := coordTensor H.raw.F p
      let j := H.endMap p
      let e := normCutWrittenFrame j (H.normOriginalEndNormalWritten p) x
      (∀a b c d,|normLowerCurvature G (j x) (e a) (e b) (e c) (e d)|≤
        C*‖x‖^(-2-H.selectedEnd.exponent:ℝ)) ∧
      (∀a b,|normFramePullMat (normFrameRows e) (FF (j x)) a b|≤
        MF*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)) := by
  let h := H.endMetric
  let K := H.endSecond
  let α := H.selectedEnd.exponent
  obtain ⟨R₁,r₁,C₁,c₁,C₂,c₂,Cdata⟩ := H.norm_original_far_spacetime_spatial_Maxwell_input
  obtain ⟨R₂,_,F₁,f₁,Q,q,Fdata⟩ := H.norm_original_tail_physical_Faraday_Ricci_decay
  obtain ⟨R₃,_,Pack⟩ := H.norm_original_far_selected_chart_supply
  let R := max R₁ (max R₂ R₃)
  refine ⟨R,r₁.trans (le_max_left _ _),48^2*Q+25*C₁+C₂,by positivity,48^2*F₁,by positivity,?_⟩
  intro x hx
  let p := H.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm H p R₃
  let G := coordTensor H.raw.g p
  let FF := coordTensor H.raw.F p
  let j := H.endMap p
  let N := H.normOriginalEndNormalWritten p
  let r := ‖x‖
  let w := r^(-2-α:ℝ)
  let v := r^(-1-α/2:ℝ)
  have r0 : 0≤r := norm_nonneg _
  have w0 : 0≤w := Real.rpow_nonneg r0 _
  have x₁ : R₁<r := (le_max_left _ _).trans_lt hx
  have x₂ : R₂<r := ((le_max_left R₂ R₃).trans (le_max_right _ _)).trans_lt hx
  have x₃ : R₃<r := ((le_max_right R₂ R₃).trans (le_max_right _ _)).trans_lt hx
  obtain ⟨ho,xO,out,dom,inv,close⟩ := Pack x x₃
  let geom : anyEnd_OriginalCutGeomGerm G j N h K x := H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO
  have ht : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source (dom x xO)
  let M := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p (j x) ht
  have near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y := ((isOpen_extChartAt_target p).eventually_mem ht).mono
    (fun y hy=>actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p y hy)
  have U (i k : Ix3) : |h x i k|≤2 := by
    let b : ℝ := if i=k then 1 else 0
    have hb : |b|≤1 := by unfold b;split <;> norm_num
    calc
      _ = |(h x i k-b)+b| := by rw [sub_add_cancel]
      _ ≤ |h x i k-b|+|b| := abs_add_le _ _
      _ ≤ _ := by linarith only [hb,close i k]
  obtain ⟨u,ub,uo,priceF,priceRic⟩ := Fdata x x₂
  have hN := geom.normal.self_of_nhds
  have orth := geom.orthogonal.self_of_nhds
  have ric := norm_original_actual_tensor_back_to_coordinate_frame G (fun z=>Matrix.of (ricci G z))
    j h x (N x) M hN orth geom.spatial U u ub uo (Q*w) priceRic
  have maxwell := norm_original_actual_tensor_back_to_coordinate_frame G FF
    j h x (N x) M hN orth geom.spatial U u ub uo (F₁*v) priceF
  have L := norm_actual_all_original_Rm_slots_nonorthogonal G j h x (N x) M near
    hN orth geom.spatial (inv x xO) (C₁*w) (C₂*w) (48^2*(Q*w)) 2
    (mul_nonneg c₁.le w0) (mul_nonneg c₂.le w0) (by positivity) (by norm_num)
    (norm_original_cut_metric_inverse_uniform (h x) close)
    ⟨(Cdata x x₁).1,(Cdata x x₁).2,fun i j=>ric i.succ j.succ⟩
  exact ⟨fun a b c d=>(L a b c d).trans_eq (by ring),
    fun a b=>(maxwell a b).trans_eq (by ring)⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_far_actual_full_curv_F


