import TOD2_FORWARD_KN_ACTUAL_EIGHT_AXIS_SIGN_CHOICES_GIVE_A_CERTIFIED_NONOPPOSITE_CARTESIAN_FRAME_M23

/-! A chord of two equal-norm images can meet zero only at its midpoint,
and only on a common antipodal direction. Compactness of all directions
and interpolation parameters therefore earns one quantitative radius
for every large original sphere, even for a nontrivial spatial rotation. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem kn_actual_two_nonopposite_orthogonal_frames_have_a_uniform_positive_chord_price
    (U V:SpaceModel→L[ℝ]SpaceModel) (un:∀x,‖U x‖=‖x‖) (vn:∀x,‖V x‖=‖x‖)
    (kernel:∀x,U x+V x=0→x=0) :
    ∃c>0,∀x:SpaceModel,∀s∈Icc (0:ℝ) 1,c*‖x‖≤‖(1-s) • U x+s • V x‖ := by
  let K:=sphere (0:SpaceModel) 1 ×ˢ Icc (0:ℝ) 1
  let h:=fun z:SpaceModel×ℝ=>‖(1-z.2) • U z.1+z.2 • V z.1‖
  have kc:IsCompact K:=(isCompact_sphere _ _).prod isCompact_Icc
  have kn:K.Nonempty:=⟨(endUnitAxis (0:Ix3),0),by
    refine ⟨?_,le_rfl,zero_le_one⟩
    rw [mem_sphere,dist_zero_right,actual_recovery_end_axis_norm]⟩
  have hc:Continuous h:=(((continuous_const.sub continuous_snd).smul (U.continuous.comp continuous_fst)).add
    (continuous_snd.smul (V.continuous.comp continuous_fst))).norm
  have pos (z:SpaceModel×ℝ) (hz:z∈K):0<h z:=by
    rcases z with ⟨x,s⟩
    have n:‖x‖=1:=by simpa only [mem_sphere,dist_zero_right] using hz.1
    have s0:0≤s:=hz.2.1
    have s1:s≤1:=hz.2.2
    apply norm_pos_iff.mpr
    intro bad
    change (1-s) • U x+s • V x=0 at bad
    have eq:(1-s) • U x= -(s • V x):=eq_neg_of_add_eq_zero_left bad
    have N:=congrArg norm eq
    rw [norm_smul,norm_neg,norm_smul,un,vn,n,Real.norm_of_nonneg (sub_nonneg.mpr s1),Real.norm_of_nonneg s0,mul_one,mul_one] at N
    have hs:s=1/2:=by linarith only [N]
    have opp:(1/2:ℝ) • (U x+V x)=0:=by
      rw [hs,show 1-(1/2:ℝ)=1/2 by norm_num,←smul_add] at bad
      exact bad
    have xx:=kernel x ((smul_eq_zero.mp opp).resolve_left (by norm_num))
    rw [xx,norm_zero] at n
    exact zero_ne_one n
  obtain ⟨a,ak,amin⟩:=kc.exists_isMinOn (f:=h) kn hc.continuousOn
  refine ⟨h a,pos a ak,?_⟩
  intro x s hs
  by_cases x0:x=0
  · simp [x0]
  let R:=‖x‖
  have r0:0<R:=norm_pos_iff.mpr x0
  let n:=R⁻¹ • x
  have nr:‖n‖=1:=by
    change ‖R⁻¹ • x‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr r0.le)]
    exact inv_mul_cancel₀ r0.ne'
  have nk:(n,s)∈K:=⟨by rwa [mem_sphere,dist_zero_right],hs⟩
  have a':h a≤h (n,s):=amin nk
  have xeq:R • n=x:=by simp [n,smul_smul,r0.ne']
  have pull:R • ((1-s) • U n+s • V n)=(1-s) • U x+s • V x:=by
    rw [←xeq]
    simp only [map_smul,smul_add,smul_comm R]
  have nval:R*h (n,s)=‖(1-s) • U x+s • V x‖:=by
    rw [←pull,norm_smul,Real.norm_of_nonneg r0.le]
  exact (mul_le_mul_of_nonneg_right a' r0.le).trans_eq ((mul_comm _ R).trans nval)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_nonopposite_orthogonal_frames_have_a_uniform_positive_chord_price
