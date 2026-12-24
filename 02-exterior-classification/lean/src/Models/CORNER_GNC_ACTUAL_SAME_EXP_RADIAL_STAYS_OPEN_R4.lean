import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_RADIAL_AFFINE_R2
import TOD2_CORNER_GNC_ACTUAL_SMOOTH_TRANSITION_FROM_SAME_COMPLETION_R6

/-! The whole transverse unit arc in the comparison chart lies in
the original open quadrant at positive parameter. This uses the
already verified signs of the same endpoint map, uniformly at all
scaled arguments, not a formal jet of the arc. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

def gncActualBScale (t:ℝ) (x:E) : E :=
  x+((t-1)*axisRead 1 x) • eAxis 1

def gncActualCutLabel (x:E) : E :=
  axisRead 2 x • eAxis 2+axisRead 3 x • eAxis 3

theorem gnc_actual_B_scale_exact_axes_and_label (t:ℝ) (x:E) :
    axisRead 0 (gncActualBScale t x)=axisRead 0 x∧
    axisRead 1 (gncActualBScale t x)=t*axisRead 1 x∧
    axisRead 2 (gncActualBScale t x)=axisRead 2 x∧
    axisRead 3 (gncActualBScale t x)=axisRead 3 x∧
    gncActualCutLabel (gncActualBScale t x)=gncActualCutLabel x := by
  have a (i:Ix4) : axisRead i (gncActualBScale t x)=
      axisRead i x+((t-1)*axisRead 1 x)*axisRead i (eAxis 1) := by
    rw [gncActualBScale,map_add,map_smul,smul_eq_mul]
  have H₀ : axisRead 0 (gncActualBScale t x)=axisRead 0 x := by
    rw [a];simp [axisRead,eAxis]
  have H₁ : axisRead 1 (gncActualBScale t x)=t*axisRead 1 x := by
    have H : axisRead 1 (eAxis 1)=1 := by simp [axisRead,eAxis]
    rw [a,H,mul_one]
    ring
  have H₂ : axisRead 2 (gncActualBScale t x)=axisRead 2 x := by
    rw [a];simp [axisRead,eAxis]
  have H₃ : axisRead 3 (gncActualBScale t x)=axisRead 3 x := by
    rw [a];simp [axisRead,eAxis]
  exact ⟨H₀,H₁,H₂,H₃,by unfold gncActualCutLabel;rw [H₂,H₃]⟩

theorem gnc_actual_all_radial_B_scales_stay_in_same_vertex_room
    {p:E} (B0:axisRead 1 p=0) {V:Set E} (Hv:V∈𝓝 p) :
    ∀ᶠ x in 𝓝 p,∀ t∈Icc (0:ℝ) 1,gncActualBScale t x∈V := by
  obtain ⟨ε,ep,Vb⟩:=Metric.mem_nhds_iff.mp Hv
  let K:=‖axisRead 1‖*‖eAxis 1‖
  have K0 : 0≤K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have K1 : 0<1+K := by linarith
  filter_upwards [ball_mem_nhds p (div_pos ep K1)] with x hx
  intro t ht
  apply Vb
  rw [mem_ball,dist_eq_norm] at hx ⊢
  have hax : axisRead 1 x=axisRead 1 (x-p) := by rw [map_sub,B0,sub_zero]
  have htx : |t-1|≤1 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have H : ‖((t-1)*axisRead 1 x) • eAxis 1‖≤K*‖x-p‖ := calc
    _=|t-1| * |axisRead 1 (x-p)| * ‖eAxis 1‖ := by rw [norm_smul,Real.norm_eq_abs,abs_mul,hax]
    _≤1*(‖axisRead 1‖*‖x-p‖)*‖eAxis 1‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul htx ((axisRead 1).le_opNorm _) (abs_nonneg _) zero_le_one
    _=_ := by unfold K;ring
  calc
    _=‖(x-p)+((t-1)*axisRead 1 x) • eAxis 1‖ := by unfold gncActualBScale;rw [sub_add_eq_add_sub]
    _≤‖x-p‖+‖((t-1)*axisRead 1 x) • eAxis 1‖ := norm_add_le _ _
    _≤‖x-p‖+K*‖x-p‖ := add_le_add le_rfl H
    _=‖x-p‖*(1+K) := by ring
    _<ε := (lt_div_iff₀ K1).mp hx

theorem gnc_actual_same_radial_launch_is_exact_scaled_state
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ) (t:ℝ) (x:E) :
    let c₀:=c∘gncActualCutLabel
    let d₀:=fun i=>d i∘gncActualCutLabel
    let g₀:=fun i j=>g i j∘gncActualCutLabel
    let F:=gncActualVertexTransitionBase (fun x=>(c₀ x)⁻¹)
    let W:=gncActualVertexTransitionVelocity (gncActualVertexTransitionW c₀ d₀ g₀)
    (F (gncActualBScale t x),W (gncActualBScale t x))=geodesicStateScale t (F x,W x) := by
  intro c₀ d₀ g₀ F W
  have ⟨A,B,Y₀,Y₁,H⟩:=gnc_actual_B_scale_exact_axes_and_label t x
  have D : gncActualVertexTransitionW c₀ d₀ g₀ (gncActualBScale t x)=
      gncActualVertexTransitionW c₀ d₀ g₀ x := by
    simp only [gncActualVertexTransitionW,c₀,d₀,g₀,Function.comp_apply,H,A]
  rw [geodesicStateScale_apply]
  apply Prod.ext
  · simp only [F,gncActualVertexTransitionBase,c₀,Function.comp_apply,H,A,Y₀,Y₁]
  · simp only [W,gncActualVertexTransitionVelocity,B,D,smul_smul]

theorem gnc_actual_completed_true_transverse_arc_stays_original_open
    {G:Cov2} {O:Set E} {p:E} (A:ActualChartIVP G O p) (reg:RegularSpray G O)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ) (B0:axisRead 1 p=0) :
    let c₀:=c∘gncActualCutLabel
    let d₀:=fun i=>d i∘gncActualCutLabel
    let g₀:=fun i j=>g i j∘gncActualCutLabel
    let F:=gncActualVertexTransitionBase (fun x=>(c₀ x)⁻¹)
    let W:=gncActualVertexTransitionVelocity (gncActualVertexTransitionW c₀ d₀ g₀)
    let U:=fun x=>(F x,W x)
    let Q:={x:E|0<axisRead 0 x∧0<axisRead 1 x}
    (∀ᶠ x in 𝓝 p,U x∈A.domain) →
    (∀ᶠ x in 𝓝 p,x∈Q→A.exp (U x)∈Q) →
    ∀ᶠ x in 𝓝 p,x∈Q→∀ t∈Ioc (0:ℝ) 1,(A.unitArc (U x) t).1∈Q := by
  intro c₀ d₀ g₀ F W U Q dom side
  let V:={x:E|U x∈A.domain∧(x∈Q→A.exp (U x)∈Q)}
  have VV : V∈𝓝 p := dom.and side
  have Lo:=gnc_actual_all_radial_B_scales_stay_in_same_vertex_room B0 VV
  filter_upwards [dom,Lo] with x hx hrad
  intro xQ t ht
  have Mt:t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have H := hrad t Mt
  have E₀ : U (gncActualBScale t x)=geodesicStateScale t (U x) :=
    gnc_actual_same_radial_launch_is_exact_scaled_state c d g t x
  have E₁ : A.exp (U (gncActualBScale t x))=(A.unitArc (U x) t).1 := by
    rw [E₀]
    exact A.exp_radial_eq_true_unitArc reg hx ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1.le,ht.2⟩
      (E₀ ▸ H.1)
  have W := gnc_actual_B_scale_exact_axes_and_label t x
  have xQ' : gncActualBScale t x∈Q := by
    change 0<axisRead 0 (gncActualBScale t x)∧0<axisRead 1 (gncActualBScale t x)
    rw [W.1,W.2.1]
    exact ⟨xQ.1,mul_pos ht.1 xQ.2⟩
  exact E₁ ▸ H.2 xQ'

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_B_scale_exact_axes_and_label
#print axioms EMClassification.WedgeEdge.gnc_actual_all_radial_B_scales_stay_in_same_vertex_room
#print axioms EMClassification.WedgeEdge.gnc_actual_same_radial_launch_is_exact_scaled_state
#print axioms EMClassification.WedgeEdge.gnc_actual_completed_true_transverse_arc_stays_original_open
