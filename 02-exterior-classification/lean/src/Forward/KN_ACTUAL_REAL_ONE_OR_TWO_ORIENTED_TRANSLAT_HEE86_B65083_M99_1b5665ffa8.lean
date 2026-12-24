import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ONE_SIDED_ERNST_OR_MAXWELL_POTENTIAL_IN_A_PHYSICAL_COLLAR_EXTENDS_WITH_ALL_JETS_TO_THE_FACE_BY_A_FIXED_INWA_H9ACD2BA5A8_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
local notation "E" => SpaceTimeModel

theorem kn_actual_finitely_many_true_smooth_defining_heights_with_one_strictly_inward_direction_produce_an_open_neighborhood_of_their_common_event_and_a_single_fixed_inward_translation_for_all_points_of_the_same_chamber
    {m:ℕ} (U:Set E) (hpU:IsOpen U) (p v:E) (hp:p∈U) (a:Fin m→E→ℝ)
    (sm:∀i,ContDiffOn ℝ ∞ (a i) U) (az:∀i,a i p=0)
    (into:∀i,0<fderiv ℝ (a i) p v):
    let V: Set E:={x|x∈U ∧ ∀i,0<a i x}
    IsOpen V ∧ ∃W:Set E,∃w:E,IsOpen W ∧ p∈W ∧
      (∀x∈W,x+w∈V) ∧ (∀x∈W,∀t∈Icc (0:ℝ) 1,x+t • w∈U) ∧
      ∀x∈W,x∈V→∀t∈Icc (0:ℝ) 1,x+t • w∈V:=by
  intro V
  have oV:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨xu,hh⟩:=hx
    have all:∀ᶠ y in 𝓝 x,∀i,0<a i y:=eventually_all.mpr (fun i=>
      ((sm i).continuousOn.continuousAt (hpU.mem_nhds xu)).eventually (Ioi_mem_nhds (hh i)))
    filter_upwards [hpU.mem_nhds xu,all] with y hy hy'
    exact ⟨hy,hy'⟩
  have all:∀ᶠ y in 𝓝 p,∀i,0<fderiv ℝ (a i) y v:=by
    apply eventually_all.mpr
    intro i
    have ad:ContDiffAt ℝ ∞ (a i) p:=(sm i).contDiffAt (hpU.mem_nhds hp)
    have ac:ContinuousAt (fun y=>fderiv ℝ (a i) y v) p:=(ad.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
    exact ac.eventually (Ioi_mem_nhds (into i))
  have nb:{y|y∈U ∧ ∀i,0<fderiv ℝ (a i) y v}∈𝓝 p:=by
    filter_upwards [hpU.mem_nhds hp,all] with y hu hd
    exact ⟨hu,hd⟩
  obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp nb
  let k:=r/(4*(1+‖v‖))
  let w:=k • v
  have dp:0<4*(1+‖v‖):=by positivity
  have kp:0<k:=div_pos rp dp
  have wsmall:‖w‖<r/2:=by
    rw [show ‖w‖=k*‖v‖ by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos kp]]
    have ek:k*(4*(1+‖v‖))=r:=by exact div_mul_cancel₀ r dp.ne'
    nlinarith [mul_nonneg kp.le (norm_nonneg v)]
  let D:=Metric.ball p (r/2)
  have pd:p∈D:=Metric.mem_ball_self (by linarith)
  have line(x:E) (hx:x∈D) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
      x+t • w∈U ∧ ∀i,0<fderiv ℝ (a i) (x+t • w) v:=by
    apply small
    change dist (x+t • w) p<r
    have add:dist (x+t • w) x=‖t • w‖:=by simpa only [add_comm x] using dist_add_self_left x (t • w)
    have tw:‖t • w‖≤‖w‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1];nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg w)]
    have h₁:=dist_triangle (x+t • w) x p
    change dist x p<r/2 at hx
    linarith
  have inc(x:E) (hx:x∈D) (i:Fin m): StrictMonoOn (fun t:ℝ=>a i (x+t • w)) (Icc (0:ℝ) 1):=by
    have der(t:ℝ) (ht:t∈Icc (0:ℝ) 1):HasDerivAt (fun s:ℝ=>a i (x+s • w)) (fderiv ℝ (a i) (x+t • w) w) t:=by
      have ds:HasDerivAt (fun s:ℝ=>x+s • w) w t:=by
        simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
      exact ((sm i).contDiffAt (hpU.mem_nhds (line x hx t ht).1)).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt t ds
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(der t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(der t (interior_subset ht)).deriv]
    change 0<fderiv ℝ (a i) (x+t • w) (k • v)
    rw [map_smul];exact mul_pos kp ((line x hx t (interior_subset ht)).2 i)
  have h₀:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have h₁:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have pw:p+w∈V:=by
    refine ⟨by simpa only [one_smul] using (line p pd 1 h₁).1,?_⟩
    intro i
    simpa only [one_smul,zero_smul,add_zero,az] using inc p pd i h₀ h₁ zero_lt_one
  let W:=D∩(fun x:E=>x+w) ⁻¹' V
  refine ⟨oV,W,w,Metric.isOpen_ball.inter (oV.preimage (continuous_id.add continuous_const)),⟨pd,pw⟩,fun _ h=>h.2,fun x hx t ht=>(line x hx.1 t ht).1,?_⟩
  intro x hx hV t ht
  refine ⟨(line x hx.1 t ht).1,?_⟩
  intro i
  have H: a i x≤a i (x+t • w):=by simpa only [zero_smul,add_zero] using (inc x hx.1 i).monotoneOn h₀ ht ht.1
  exact (hV.2 i).trans_le H
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_finitely_many_true_smooth_defining_heights_with_one_strictly_inward_direction_produce_an_open_neighborhood_of_their_common_event_and_a_single_fixed_inward_translation_for_all_points_of_the_same_chamber
