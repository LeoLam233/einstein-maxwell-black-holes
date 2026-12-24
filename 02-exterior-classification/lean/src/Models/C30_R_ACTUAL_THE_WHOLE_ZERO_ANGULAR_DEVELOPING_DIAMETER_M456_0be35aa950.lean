import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import integration_tod3.RecoveryActualInnerUniformLimit

/-! The local price used by the original static reference. The entire
old undivided angular Schur Gram vanishes at radial zero in each real
angular room. Its own joint first jet then prices the Gram on the
positive side, and its literal pullback identity with the developing
map prices the local transverse distance. There is no global angular
coordinate system or h-bound in this argument. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_a_genuine_smooth_written_zero_row_on_the_whole_old_reference_face_gives_one_uniform_radial_first_order_price_on_a_smaller_room
    {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x:V) (O:Set (ℝ×V)) (op:IsOpen O) (ini:((0:ℝ),x)∈O)
    (b:ℝ×V→W) (bs:ContDiffOn ℝ 1 b O) (zero:∀y,((0:ℝ),y)∈O→b (0,y)=0) :
    ∃ε>0,∃L≥0,∀r∈Icc (0:ℝ) ε,∀y∈ball x ε,(r,y)∈O ∧ ‖b (r,y)‖≤L*r:=by
  let p:ℝ×V:=(0,x)
  let d:=fun z:ℝ×V=>fderiv ℝ b z (1,0)
  let L:=‖d p‖+1
  have pO:p∈O:=ini
  have cp:ContDiffAt ℝ 1 b p:=(bs p pO).contDiffAt (op.mem_nhds pO)
  have dd:ContinuousAt d p:=(cp.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have nb:∀ᶠ z in 𝓝 p,‖d z‖<L:=dd.norm.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨a,ha,room⟩:=Metric.mem_nhds_iff.mp
    ((op.eventually_mem pO).and nb : {z:ℝ×V|z∈O ∧ ‖d z‖<L}∈𝓝 p)
  have lp:0≤L:=by dsimp [L];positivity
  refine ⟨a/2,by positivity,L,lp,?_⟩
  intro r hr y hy
  have all(t:ℝ)(ht:t∈Icc (0:ℝ) (a/2)):(t,y)∈O ∧ ‖d (t,y)‖≤L:=by
    have w:(t,y)∈ball p a:=by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · change dist t (0:ℝ)<a
        rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
        linarith only [ht.2,ha]
      · change dist y x<a
        have hp:dist y x<a/2:=hy
        linarith only [hp,ha]
    exact ⟨(room w).1,(room w).2.le⟩
  have zd:∀t∈Icc (0:ℝ) (a/2),HasDerivAt (fun s=>b (s,y)) (d (t,y)) t:=by
    intro t ht
    have S:HasDerivAt (fun s:ℝ=>(s,y)) (1,0) t:=(hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (((bs _ (all t ht).1).contDiffAt (op.mem_nhds (all t ht).1)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t S
  have at0: (0:ℝ)∈Icc (0:ℝ) (a/2):=⟨le_rfl,by positivity⟩
  have A:‖b (r,y)-b (0,y)‖≤L*‖r-(0:ℝ)‖:=
    (convex_Icc (0:ℝ) (a/2)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht=>(zd t ht).differentiableAt) (fun t ht=>by rw [(zd t ht).deriv];exact (all t ht).2) at0 hr
  rw [zero y (all 0 at0).1,sub_zero,sub_zero,Real.norm_of_nonneg hr.1] at A
  exact ⟨(all r hr).1,A⟩

theorem kn_actual_the_same_old_written_angular_quadratic_form_yields_the_local_static_development_sqrt_radius_diameter_from_its_own_zero_face_and_first_jet
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x:V) (O : Set (ℝ × V)) (op:IsOpen O) (ini:((0:ℝ),x)∈O)
    (G:(ℝ×V)→(V→L[ℝ]V→L[ℝ]ℝ)) (gs:ContDiffOn ℝ 1 G O)
    (zero:∀y,((0:ℝ),y)∈O→G (0,y)=0)
    (Y:ℝ→V→SpaceModel)
    (dev:∀r y,(r,y)∈O→0<r→DifferentiableAt ℝ (Y r) y ∧
      ∀v:V,‖fderiv ℝ (Y r) y v‖^2=G (r,y) v v) :
    ∃ε>0,∃K≥0,∀r∈Ioc (0:ℝ) ε,∀y∈ball x ε,‖Y r y-Y r x‖≤K*Real.sqrt r:=by
  obtain ⟨ε,ep,L,L0,g⟩:=
    kn_actual_a_genuine_smooth_written_zero_row_on_the_whole_old_reference_face_gives_one_uniform_radial_first_order_price_on_a_smaller_room x O op ini G gs zero
  refine ⟨ε,ep,Real.sqrt L*ε,mul_nonneg (Real.sqrt_nonneg _) ep.le,?_⟩
  intro r hr y hy
  have data(t:V)(ht:t∈ball x ε):=(g r ⟨hr.1.le,hr.2⟩ t ht)
  have N(t:V)(ht:t∈ball x ε):‖fderiv ℝ (Y r) t‖≤Real.sqrt L*Real.sqrt r:=by
    have p:=dev r t (data t ht).1 hr.1
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    intro v
    have b₁:‖G (r,t) v‖≤(L*r)*‖v‖:=
      ((G (r,t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (data t ht).2 (norm_nonneg _))
    have b₂:|G (r,t) v v|≤(L*r)*‖v‖*‖v‖:=
      ((G (r,t) v).le_opNorm v).trans (mul_le_mul_of_nonneg_right b₁ (norm_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [p.2 v,mul_pow,mul_pow,Real.sq_sqrt L0,Real.sq_sqrt hr.1.le]
    exact (le_abs_self _).trans (b₂.trans_eq (by ring))
  have distPrice:= (convex_ball x ε).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht=>(dev r t (data t ht).1 hr.1).1) N (mem_ball_self ep) hy
  have yh:‖y-x‖≤ε:=le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hy)
  exact distPrice.trans ((mul_le_mul_of_nonneg_left yh (by positivity)).trans_eq (by ring))
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_a_genuine_smooth_written_zero_row_on_the_whole_old_reference_face_gives_one_uniform_radial_first_order_price_on_a_smaller_room
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_old_written_angular_quadratic_form_yields_the_local_static_development_sqrt_radius_diameter_from_its_own_zero_face_and_first_jet
