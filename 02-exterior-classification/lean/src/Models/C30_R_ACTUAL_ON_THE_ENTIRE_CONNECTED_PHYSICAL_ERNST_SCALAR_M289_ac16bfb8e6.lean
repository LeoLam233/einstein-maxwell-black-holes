import TOD2_FORWARD_KN_ACTUAL_THE_ENTIRE_ORIGINAL_ROUND_EXTERIOR_READS_ITS_PHYSICAL_IMAGINARY_ERNST_HEIGHT_FROM_ONE_SOURCE_GAUSS_ROTATION_AND_THE_SAME_CARTESIAN_SHIFT_WITH_NO_SPHERICAL_AXIS_EXCEPTIONS_M85
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Signed spherical height without presupposing a handed developing frame. C¹ and connectedness exclude choosing opposite signs on the two hemispheres: otherwise the physical Ernst scalar develops an absolute-value crease on the equator. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpinClifford
open scoped Topology ContDiff BigOperators RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7200000

private theorem one_sign_for_a_smooth_root_of_an_affine_square_on_one_connected_original_room
    (Ω:Set SpaceModel) (op:IsOpen Ω) (conn:IsPreconnected Ω)
    (L:SpaceModel→L[ℝ]ℝ) (c:SpaceModel) (f:SpaceModel→ℝ) (smooth:ContDiffOn ℝ 1 f Ω)
    (sq:∀y∈Ω,(f y)^2=(L (y-c))^2):
    ∃s:ℝ,(s=1 ∨ s= -1) ∧ ∀y∈Ω,f y=s*L (y-c):=by
  by_cases lzero:L=0
  · refine ⟨1,Or.inl rfl,?_⟩
    intro y hy
    have eq:=sq y hy
    rw [lzero,zero_apply,zero_pow (by decide:2≠0)] at eq
    simp [lzero,(sq_eq_zero_iff.mp eq)]
  have wex:∃w:SpaceModel,L w≠0:=by
    by_contra! no
    apply lzero
    ext w
    exact no w
  obtain ⟨v,vn⟩:=wex
  let w:SpaceModel:=(L v)⁻¹ • v
  have lw:L w=1:=by simp [w,vn]
  let g:=fun y:SpaceModel=>fderiv ℝ f y w
  have gc:ContinuousOn g Ω:=(smooth.continuousOn_fderiv_of_isOpen op (by norm_num)).clm_apply continuousOn_const
  have rows(y:SpaceModel)(hy:y∈Ω):f y*g y=L (y-c) ∧ (g y=1 ∨ g y= -1):=by
    let a:=L (y-c)
    let line:=fun t:ℝ=>y+t • w
    have l0:line 0=y:=by simp [line]
    have path:HasDerivAt line w 0:=by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add y)
    have fx:HasDerivAt (fun t=>f (line t)) (g y) 0:=by
      have ds:HasFDerivAt f (fderiv ℝ f (line 0)) (line 0):=by
        rw [l0]
        exact ((smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have chain:HasDerivAt (f∘line) (fderiv ℝ f (line 0) w) 0:=ds.comp_hasDerivAt 0 path
      rw [l0] at chain
      exact chain
    have near:∀ᶠt in 𝓝 (0:ℝ),line t∈Ω:=path.continuousAt.tendsto.eventually (op.mem_nhds (l0.symm ▸ hy))
    have square:(fun t:ℝ=>(f (line t))^2)=ᶠ[𝓝 0](fun t=>(a+t)^2):=by
      filter_upwards [near] with t ht
      have law:L (line t-c)=a+t:=by
        change L (y+t • w-c)=L (y-c)+t
        rw [add_sub_right_comm,map_add,map_smul,lw,smul_eq_mul,mul_one]
      exact (sq _ ht).trans (congrArg (fun r:ℝ=>r^2) law)
    have balance:f y*g y=a:=by
      have h:=square.deriv_eq
      have dl:HasDerivAt (fun t:ℝ=>a+t) 1 0:=(hasDerivAt_id 0).const_add a
      change deriv ((fun t=>f (line t)) ^ 2) 0=deriv ((fun t:ℝ=>a+t)^2) 0 at h
      rw [(fx.pow 2).deriv,(dl.pow 2).deriv] at h
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,l0,add_zero,mul_one] at h
      linarith only [h]
    refine ⟨balance,?_⟩
    by_cases az:a=0
    · have fz:f y=0:=sq_eq_zero_iff.mp ((sq y hy).trans (by change a^2=0;rw [az];norm_num))
      have lim:=(hasDerivAt_iff_tendsto_slope_zero.mp fx).pow 2
      have one:Tendsto (fun _t:ℝ=>(1:ℝ)) (𝓝[≠] 0) (𝓝 ((g y)^2)):=by
        apply lim.congr'
        have ne:∀ᶠt:ℝ in 𝓝[≠]0,t≠0:=self_mem_nhdsWithin
        filter_upwards [square.filter_mono nhdsWithin_le_nhds,ne] with t ht tn
        change (t⁻¹ * (f (line (0+t))-f (line 0)))^2=1
        change f (line t)^2=(a+t)^2 at ht
        rw [zero_add,l0,fz,sub_zero,mul_pow,ht,az,zero_add]
        field_simp [tn]
      have z:(g y)^2=(1:ℝ)^2:=by simpa only [one_pow] using (tendsto_nhds_unique one tendsto_const_nhds)
      exact sq_eq_sq_iff_eq_or_eq_neg.mp z
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq y hy) with h|h
      · left
        change f y=a at h
        rw [h] at balance
        exact mul_left_cancel₀ az (balance.trans (mul_one _).symm)
      · right
        change f y= -a at h
        rw [h] at balance
        exact mul_left_cancel₀ (neg_ne_zero.mpr az) (balance.trans (by ring: a= -a*(-1)))
  by_cases all:∀y∈Ω,g y=1
  · exact ⟨1,Or.inl rfl,fun y hy=>by simpa only [all y hy,mul_one,one_mul] using (rows y hy).1⟩
  · push Not at all
    obtain ⟨p,hp,hng⟩:=all
    have neg:g p= -1:=((rows p hp).2).resolve_left hng
    refine ⟨-1,Or.inr rfl,?_⟩
    intro y hy
    have ny:g y= -1:=by
      rcases (rows y hy).2 with h|h
      · obtain ⟨z,hz,hzero⟩:=conn.intermediate_value₂ hp hy gc (continuousOn_const:(ContinuousOn (fun _:SpaceModel=>(0:ℝ)) Ω))
          (by change g p≤0;rw [neg];norm_num) (by change 0≤g y;rw [h];norm_num)
        change g z=0 at hzero
        rcases (rows z hz).2 with hz|hz <;> linarith only [hzero,hz]
      · exact h
    have eq:=(rows y hy).1
    rw [ny,mul_neg_one] at eq
    rw [←eq,neg_mul,one_mul,neg_neg]

theorem kn_actual_a_single_global_sign_relates_the_same_physical_rotational_Ernst_height_to_the_same_axis_of_the_complete_original_developed_shell_without_orienting_individual_hemispheres
    (c:SpaceModel) (r₀ μ:ℝ) (r0:0≤r₀) (mp:0<μ) (v:Tangent) (b:SpaceModel→ℝ)
    (s:ContDiffOn ℝ 1 b (actualRecoveryRadialExterior c r₀))
    (signedSquare:∀y∈actualRecoveryRadialExterior c r₀,b y^2=(μ*dot3 v ((dist y c)⁻¹ • (y-c).ofLp))^2):
    ∃ε:ℝ,(ε=1 ∨ ε= -1) ∧ ∀y∈actualRecoveryRadialExterior c r₀,b y=ε*(μ*dot3 v ((dist y c)⁻¹ • (y-c).ofLp)):=by
  let Ω:=actualRecoveryRadialExterior c r₀
  let L:SpaceModel→L[ℝ]ℝ:=innerSL ℝ (WithLp.toLp 2 v)
  let f:=fun y:SpaceModel=>dist y c/μ*b y
  have op:IsOpen Ω:=actual_recovery_radial_exterior_open c r₀
  have conn:IsPreconnected Ω:=isPreconnected_iff_preconnectedSpace.mpr (actual_recovery_radial_exterior_preconnected c r₀ r0)
  have rp(y:SpaceModel)(hy:y∈Ω):0<dist y c:=r0.trans_lt hy
  have sm:ContDiffOn ℝ 1 f Ω:=by
    intro y hy
    have nz:y-c≠0:=sub_ne_zero.mpr (dist_pos.mp (rp y hy))
    have g:ContDiffAt ℝ 1 (fun z:SpaceModel=>dist z c) y:=by
      change ContDiffAt ℝ 1 (fun z:SpaceModel=>‖z-c‖) y
      exact (contDiffAt_norm ℝ nz).comp y (contDiff_id.sub contDiff_const).contDiffAt
    exact ((g.div_const μ).mul ((s.contDiffAt (op.mem_nhds hy)))).contDiffWithinAt
  have real(y:SpaceModel):L (y-c)=dot3 v (y-c).ofLp:=kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot _ _
  have factor(y:SpaceModel):dot3 v ((dist y c)⁻¹ • (y-c).ofLp)=(dist y c)⁻¹*L (y-c):=by
    rw [real];simp [dot3,Pi.smul_apply,smul_eq_mul];ring
  have squared(y:SpaceModel)(hy:y∈Ω):f y^2=(L (y-c))^2:=by
    have h:=signedSquare y hy
    rw [factor] at h
    change (dist y c/μ*b y)^2=(L (y-c))^2
    rw [mul_pow,h]
    field_simp [mp.ne',(rp y hy).ne']
  obtain ⟨ε,sg,all⟩:=one_sign_for_a_smooth_root_of_an_affine_square_on_one_connected_original_room Ω op conn L c f sm squared
  refine ⟨ε,sg,?_⟩
  intro y hy
  rw [factor]
  have h:=all y hy
  change dist y c/μ*b y=ε*L (y-c) at h
  field_simp [mp.ne',(rp y hy).ne'] at h ⊢
  linarith only [h]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_global_sign_relates_the_same_physical_rotational_Ernst_height_to_the_same_axis_of_the_complete_original_developed_shell_without_orienting_individual_hemispheres
