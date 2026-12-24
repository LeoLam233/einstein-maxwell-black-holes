import TOD2_CORNER_GNC_ACTUAL_AXIS_SIGNS_FROM_POSITIVE_DIFFERENTIAL

/-! From the exact two axis equations and the positive normal
Jacobian, obtain the same closed and open quadrant in a real
neighborhood. The actual segment stays in the single chart room. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

theorem gnc_actual_axis_sign_germ_from_true_axis_eq
    (Φ:E→E) (O:Set E) (openO:IsOpen O) (p:E) (P:p∈O)
    (h:ContDiffOn ℝ ∞ Φ O) (i:Ix4) (A0:axisRead i p=0)
    (zero:∀ᶠ z in 𝓝 p,axisRead i z=0→axisRead i (Φ z)=0)
    (pos:0<axisRead i (fderiv ℝ Φ p (eAxis i))) :
    ∀ᶠ x in 𝓝 p,
      (axisRead i (Φ x)=0↔axisRead i x=0)∧
      (0<axisRead i (Φ x)↔0<axisRead i x)∧
      (0≤axisRead i (Φ x)↔0≤axisRead i x) := by
  let L:=axisRead i
  let v:=eAxis i
  have Lv : L v=1 := by simp [L,v,axisRead,eAxis]
  let g:=fun z=>L (fderiv ℝ Φ z v)
  have gC : ContinuousAt g p :=
    (L.continuous.continuousAt).comp
      ((((h p P).contDiffAt (openO.mem_nhds P)).fderiv_right (m:=0) (by simp)).continuousAt.clm_apply
        continuousAt_const)
  have GN : ∀ᶠ z in 𝓝 p,0<g z := gC.eventually (isOpen_Ioi.mem_nhds pos)
  have On : ∀ᶠ z in 𝓝 p,z∈O := openO.mem_nhds P
  have Z : {z:E|z∈O∧0<g z∧(L z=0→L (Φ z)=0)} ∈ 𝓝 p :=
    On.and (GN.and zero)
  obtain ⟨δ,dp,R⟩:=Metric.mem_nhds_iff.mp Z
  let K:=1+‖L‖*‖v‖
  have K0 : 0<K := by positivity
  filter_upwards [Metric.ball_mem_nhds p (div_pos dp K0)] with x X
  let a:=L x
  let z:=x-a • v
  have Rz : L z=0 := by
    unfold z
    rw [map_sub,map_smul,smul_eq_mul,Lv,mul_one]
    exact sub_self a
  have costA : |a|≤‖L‖*‖x-p‖ := by
    have EQ : L (x-p)=a := by rw [map_sub]; exact sub_eq_self.mpr A0
    have T := L.le_opNorm (x-p)
    rw [EQ,Real.norm_eq_abs] at T
    exact T
  have room (t:ℝ) (T:t∈Icc (min 0 a) (max 0 a)) :
      z+t • v∈ball p δ := by
    have b : |t-a|≤|a| := by
      rcases le_total 0 a with a0|a0
      · rw [min_eq_left a0,max_eq_right a0] at T
        rw [abs_of_nonpos (sub_nonpos.mpr T.2),abs_of_nonneg a0]
        linarith only [T.1]
      · rw [min_eq_right a0,max_eq_left a0] at T
        rw [abs_of_nonneg (sub_nonneg.mpr T.1),abs_of_nonpos a0]
        linarith only [T.2]
    have EQ : z+t • v-p=(x-p)+(t-a) • v := by
      dsimp only [z]
      rw [sub_smul]
      abel
    have kx : ‖x-p‖<δ/K := by simpa only [mem_ball,dist_eq_norm] using X
    rw [mem_ball,dist_eq_norm,EQ]
    calc
      _≤‖x-p‖+‖(t-a) • v‖ := norm_add_le _ _
      _=‖x-p‖+|t-a| * ‖v‖ := by rw [norm_smul,Real.norm_eq_abs]
      _≤‖x-p‖+(‖L‖*‖x-p‖)*‖v‖ := by
        have M := mul_le_mul_of_nonneg_right (b.trans costA) (norm_nonneg v)
        linarith only [M]
      _=‖x-p‖*K := by dsimp [K];ring
      _<δ := (lt_div_iff₀ K0).mp kx
  have zr : z∈ball p δ := by
    have m : (0:ℝ)∈Icc (min 0 a) (max 0 a) := ⟨min_le_left _ _,le_max_left _ _⟩
    simpa only [zero_smul,add_zero] using room 0 m
  have real0 : L (Φ z)=0 := (R zr).2.2 Rz
  have sg := gnc_actual_chart_keeps_normal_axis_sign_on_one_true_line Φ O openO
    (h.of_le (by simp)) z i a real0 (fun t ht=>(R (room t ht)).1)
      (fun t T=>(R (room t ⟨T.1.le,T.2.le⟩)).2.1)
  have EQ : z+a • v=x := by dsimp [z];abel
  simpa only [L,v,EQ] using sg

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_axis_sign_germ_from_true_axis_eq
