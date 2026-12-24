import TOD2_NORM_FAR_ACTUAL_KID_DERIVATIVE_RATES_R14
import TOD2_ANY_END_KID_18_R3

import TOD2_NORM_GLOBAL_KID_ACTUAL_POINT_TRANSPORT_R15
import TOD2_NORM_ORIGINAL_FAR_ACTUAL_RM_AND_F_R5
import TOD2_NORM_ORIGINAL_KID_ROWS_C1

/-! C30R (2.2): real scalar derivatives of the one global T,L
on the original initial cut, constants chosen once from AF.
The refinement for ∂T−L retains the exact leading row. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200
local notation "E" => SpaceModel

variable {M S₀ : Type*} [TopologicalSpace M] [TopologicalSpace S₀]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S₀]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S₀]

theorem OriginalKIDEndContext.norm_original_full_KID_rates
    (H : OriginalKIDEndContext (M:=M) (S:=S₀)) :
    ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
      ∀i:Ix3,∀a b:Ix4,
      let T := fun y=>H.normOriginalGlobalKillingRows y a
      let L := fun y=>H.normOriginalGlobalKillingSkew y a b
      let w := ‖x‖^(-1-H.selectedEnd.exponent:ℝ)
      let v := ‖x‖^(-2-H.selectedEnd.exponent:ℝ)
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ∀B S:ℝ,0≤B→0≤S→
        (∀k,|H.normOriginalGlobalKillingRows x k|≤B)→
        (∀k l,|H.normOriginalGlobalKillingSkew x k l|≤S)→
        |fderiv ℝ T x (endUnitAxis i)-H.normOriginalGlobalKillingSkew x i.succ a|≤C*w*B ∧
        |fderiv ℝ T x (endUnitAxis i)|≤C*S+C*w*B ∧
        |fderiv ℝ L x (endUnitAxis i)|≤C*v*B+C*w*S := by
  let h := H.endMetric
  let K := H.endSecond
  let α := H.selectedEnd.exponent
  have AF : AFFalloff H.selectedEnd.R₀ α h K := H.selectedEnd.af
  obtain ⟨d,hd,Word⟩ := norm_original_AF_actual_ordinary_words AF
  obtain ⟨R₁,h₁,Z⟩ := H.norm_original_far_selected_chart_supply
  obtain ⟨R₂,_,A,hA,_,_,P⟩ := H.norm_original_far_actual_full_curv_F
  obtain ⟨R₃,_,C1⟩ := H.norm_original_KID_rows_are_C1
  let R := max R₁ (max R₂ R₃)
  let C := 1+128*d+36*A
  refine ⟨R,h₁.trans (le_max_left _ _),C,by positivity,?_⟩
  intro x hx i a b
  let p := H.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm H p R₁
  let r := ‖x‖
  let w := r^(-1-α:ℝ)
  let v := r^(-2-α:ℝ)
  have hₓ₁ : R₁<r := (le_max_left _ _).trans_lt hx
  have hₓ₂ : R₂<r := ((le_max_left R₂ R₃).trans (le_max_right _ _)).trans_lt hx
  have hₓ₃ : R₃<r := ((le_max_right R₂ R₃).trans (le_max_right _ _)).trans_lt hx
  refine ⟨C1 x hₓ₃ a b,?_⟩
  intro B S B0 S0 Tbound Lbound
  obtain ⟨ho,xO,out,dom,inv,close⟩ := Z x hₓ₁
  let D := H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO
  have r1 : 1≤r := ((le_max_right H.R 1).trans h₁).trans hₓ₁.le
  have rp : 0<r := zero_lt_one.trans_le r1
  have reg (j k : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y j k) O :=
    fun y hy=>(H.norm_actual_original_endMetric_contDiffAt_top p (out y hy) (dom y hy) j k).contDiffWithinAt
  have reg2 (j k : Ix3) : ContDiffAt ℝ (1+1) (fun y=>h y j k) x :=
    ((reg j k).contDiffAt (ho.mem_nhds xO)).of_le (by simp)
  obtain ⟨h1,h2,k0,_⟩ := Word x (H.beyond_original_radius.trans (out x xO)) rp reg2
  have hi := norm_original_cut_metric_inverse_uniform (h x) close
  have Γ := (norm_original_near_far_intrinsic_connection_powers h O ho reg inv x xO r α d r1
      AF.1 hd.le hi h1 h2).1
  have Cw : 0≤w := Real.rpow_nonneg rp.le _
  have Cv : 0≤v := Real.rpow_nonneg rp.le _
  have W := H.norm_original_KID_point_transport_from_Rm p x (out x xO) (dom x xO) D
    (inv x xO) i a b (d*w) (9*d*w) (A*v) B S (by positivity) (by positivity) B0
    hi k0 Γ (P x hₓ₂).1 Tbound Lbound
  have a1 : 1≤C := by unfold C; linarith only [hd,hA]
  have a2 : 64*d≤C := by unfold C; linarith only [hd,hA]
  have a3 : 128*d≤C := by unfold C; linarith only [hA]
  have a4 : 36*A≤C := by unfold C; linarith only [hd]
  have P₂ := mul_le_mul_of_nonneg_right a2 (mul_nonneg Cw B0)
  have P₃ := mul_le_mul_of_nonneg_right a3 (mul_nonneg Cw S0)
  have P₄ := mul_le_mul_of_nonneg_right a4 (mul_nonneg Cv B0)
  have P₁ := mul_le_mul_of_nonneg_right a1 S0
  refine ⟨W.2.1.trans ?_,W.2.2.1.trans ?_,W.2.2.2.trans ?_⟩
  · change 4*(7*(d*w)+9*d*w)*B≤C*w*B
    nlinarith only [P₂]
  · change S+4*(7*(d*w)+9*d*w)*B≤C*S+C*w*B
    nlinarith only [P₁,P₂]
  · change 36*B*(A*v)+8*(7*(d*w)+9*d*w)*S≤C*v*B+C*w*S
    nlinarith only [P₃,P₄]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_full_KID_rates


