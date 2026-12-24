
import TOD2_CORNER_GNC_ACTUAL_EXP_TRANSITION_SAME_SCREEN_FORMULA_R4
import TOD2_CORNER_GNC_ACTUAL_SAME_EXP_AXIS_READS

/-! Both closed faces of a completed same-metric overlap measure the
same null hypersurfaces. On B=0 the comparison is at rest; on A=0 it
is the actual affine B ray, even when c varies across the labels. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

theorem gnc_actual_transition_has_exact_true_axis_values
    (κ P:ℝ) (f:E→ℝ) (h:Fin 2→E→ℝ) (γ:Fin 2→Fin 2→E→ℝ)
    {O:Set E} {p:E} (openO:IsOpen O) (pO:p∈O)
    (A:ActualChartIVP (gncActualCompletedMetricMatrix κ P f h γ) O p)
    (reg:RegularSpray (gncActualCompletedMetricMatrix κ P f h γ) O)
    (c:E→ℝ) (d:Fin 2→E→ℝ) (g:Fin 2→Fin 2→E→ℝ)
    (C0:0<c p) (A0:axisRead 0 p=0) (B0:axisRead 1 p=0)
    (C:ContDiffAt ℝ ∞ c p) (D:∀i,ContDiffAt ℝ ∞ (d i) p) (Gd:∀i j,ContDiffAt ℝ ∞ (g i j) p) :
    let F:=gncActualVertexTransitionBase (fun x=>(c x)⁻¹)
    let W:=gncActualVertexTransitionVelocity (gncActualVertexTransitionW c d g)
    let Φ:=fun x=>A.exp (F x,W x)
    ∀ᶠ x in 𝓝 p,
      (axisRead 0 x=0→Φ x=F x+(axisRead 1 x*c x) • eAxis 1 ∧ axisRead 0 (Φ x)=0) ∧
      (axisRead 1 x=0→Φ x=F x ∧ axisRead 1 (Φ x)=0) := by
  intro F W Φ
  obtain ⟨uC,u0⟩:=gnc_actual_true_vertex_transition_W_smooth_and_exact_vertex c d g p C0.ne' A0 C D Gd
  obtain ⟨F0,W0,FC,WC,_⟩:=gnc_actual_true_Exp_transition_launch_jacobian
    (fun x=>(c x)⁻¹) (gncActualVertexTransitionW c d g) p (c p) A0 B0
      (C.inv C0.ne') uC rfl u0
  have FC' : ContinuousAt F p := FC.continuousAt
  have WC' : ContinuousAt W p := WC.continuousAt
  have dom : ∀ᶠ x in 𝓝 p,(F x,W x)∈A.domain := by
    have j0 : (F p,W p)=(p,0) := Prod.ext F0 W0
    have Jm : (F p,W p)∈A.domain := j0.symm ▸ A.domain_mem
    exact (FC'.prodMk WC').eventually (A.domain_open.mem_nhds Jm)
  obtain ⟨ε,ep,eO⟩:=Metric.mem_nhds_iff.mp (openO.mem_nhds pO)
  have f0 : F p=p := F0
  have w0 : W p=0 := W0
  have Hf : ∀ᶠ x in 𝓝 p,F x∈ball p (ε/2) :=
    FC'.eventually (by rw [f0]; exact ball_mem_nhds p (half_pos ep))
  have Hw : ∀ᶠ x in 𝓝 p,W x∈ball 0 (ε/2) :=
    WC'.eventually (by rw [w0]; exact ball_mem_nhds 0 (half_pos ep))
  filter_upwards [dom,Hf,Hw] with x domX hxF hxW
  have room (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : F x+t • W x∈O := by
    apply eO
    rw [mem_ball,dist_eq_norm] at hxF ⊢
    rw [mem_ball,dist_zero_right] at hxW
    have tn : ‖t‖≤1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
    calc
      _=‖(F x-p)+t • W x‖ := by rw [sub_add_eq_add_sub]
      _≤‖F x-p‖+‖t • W x‖ := norm_add_le _ _
      _=‖F x-p‖+‖t‖*‖W x‖ := by rw [norm_smul]
      _≤‖F x-p‖+‖W x‖ := by
        have tP := mul_le_mul_of_nonneg_right tn (norm_nonneg (W x))
        linarith only [tP]
      _<ε := by linarith only [hxF,hxW]
  constructor
  · intro H
    have E₁ : W x=(axisRead 1 x*c x) • eAxis 1 := by
      simp [W,gncActualVertexTransitionVelocity,gncActualVertexTransitionW,H,smul_smul]
    have Fa : axisRead 0 (F x)=0 := by
      have hX : x 0=0 := H
      simp [F,gncActualVertexTransitionBase,hX,axisRead,eAxis]
    have Cx := gnc_actual_same_completed_exp_reads_transverse_axis κ P f h γ A reg (F x)
      (axisRead 1 x*c x) (by simpa only [E₁] using domX)
      (fun t ht=>by simpa only [E₁] using room t ht)
    have Hx : Φ x=F x+(axisRead 1 x*c x) • eAxis 1 := by
      unfold Φ
      rw [E₁]
      exact Cx
    refine ⟨Hx,?_⟩
    rw [Hx,map_add,map_smul,Fa]
    simp [axisRead,eAxis]
  · intro H
    have E₁ : W x=0 := by simp [W,gncActualVertexTransitionVelocity,H]
    have Fm : F x∈O := by simpa only [zero_smul,add_zero] using room 0 ⟨le_rfl,zero_le_one⟩
    have Hx : Φ x=F x := by
      unfold Φ
      rw [E₁]
      exact actual_short_exponential_reads_same_base_at_rest A reg _ Fm (by simpa only [E₁] using domX)
    refine ⟨Hx,?_⟩
    rw [Hx]
    simp [F,gncActualVertexTransitionBase,axisRead,eAxis]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_transition_has_exact_true_axis_values
