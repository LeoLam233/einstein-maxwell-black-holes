import C30RTod5TheNormalizedDensityTimeAndLogDepthHaveOneTrueScaledGaussianLinearFrameAndItsExactDiagonalModelR3
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TOD2_CORNER_GNC_ACTUAL_INVERSE_RADIAL_LEADING_FACTORS_R2

namespace EMClassification.Tod4
open Set Function Metric WedgeEdge
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The original positive two-screen has one coercivity constant
on its own compact angular disk. This is a minimum of the genuine
quadratic function on that disk and the ordinary unit circle. -/
theorem c30rTod5_the_same_positive_physical_two_screen_has_its_own_uniform_coercivity_on_each_actual_compact_angle_disk
    {Y:Type*}[TopologicalSpace Y](K:Set Y)(KC:IsCompact K)
    (p q s:Y→ℝ)(pc:ContinuousOn p K)(qc:ContinuousOn q K)(sc:ContinuousOn s K)
    (pos:∀y∈K,0<p y ∧ 0<gncScreenDet (p y) (q y) (s y)):
    ∃ m>0,∀y∈K,∀w:ℝ×ℝ,m*‖w‖^2≤p y*w.1^2+2*q y*w.1*w.2+s y*w.2^2:=by
  classical
  let S:=sphere (0:ℝ×ℝ) 1
  let f:=fun z:Y×(ℝ×ℝ)=>p z.1*z.2.1^2+2*q z.1*z.2.1*z.2.2+s z.1*z.2.2^2
  have cF:ContinuousOn f (K×ˢS):=by
    have p':ContinuousOn (p∘(Prod.fst:Y×(ℝ×ℝ)→Y)) (K×ˢS):=
      pc.comp continuous_fst.continuousOn (fun _ h=>h.1)
    have q':ContinuousOn (q∘(Prod.fst:Y×(ℝ×ℝ)→Y)) (K×ˢS):=
      qc.comp continuous_fst.continuousOn (fun _ h=>h.1)
    have s':ContinuousOn (s∘(Prod.fst:Y×(ℝ×ℝ)→Y)) (K×ˢS):=
      sc.comp continuous_fst.continuousOn (fun _ h=>h.1)
    let u: Y×(ℝ×ℝ)→ℝ:=fun z=>z.2.1
    let v: Y×(ℝ×ℝ)→ℝ:=fun z=>z.2.2
    have cu:Continuous u:=continuous_fst.comp continuous_snd
    have cv:Continuous v:=continuous_snd.comp continuous_snd
    exact ((p'.mul (cu.continuousOn.pow 2)).add (((continuousOn_const.mul q').mul cu.continuousOn).mul cv.continuousOn)).add
      (s'.mul (cv.continuousOn.pow 2))
  have strict(z:Y×(ℝ×ℝ))(hz:z∈K×ˢS):0<f z:=by
    have pp:0<p z.1:=(pos z.1 hz.1).1
    have det:0<gncScreenDet (p z.1) (q z.1) (s z.1):=(pos z.1 hz.1).2
    have hnorm:‖z.2‖=1:=by
      have h:z.2∈sphere (0:ℝ×ℝ) 1:=hz.2
      simpa only [mem_sphere,dist_zero_right] using h
    by_cases b:z.2.2=0
    · have a:z.2.1≠0:=by
        intro a
        have z':z.2=(0:ℝ×ℝ):=Prod.ext a b
        rw [z',norm_zero] at hnorm
        norm_num at hnorm
      change 0<p z.1*z.2.1^2+2*q z.1*z.2.1*z.2.2+s z.1*z.2.2^2
      rw [b]
      simpa using (mul_pos pp (sq_pos_of_ne_zero a) : 0<p z.1*z.2.1^2)
    · have eq:p z.1*f z=(p z.1*z.2.1+q z.1*z.2.2)^2+gncScreenDet (p z.1) (q z.1) (s z.1)*z.2.2^2:=by
        unfold f gncScreenDet
        ring
      have hp:0<p z.1*f z:=eq.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos det (sq_pos_of_ne_zero b))
      exact pos_of_mul_pos_right hp pp.le
  by_cases N:(K×ˢS).Nonempty
  · obtain ⟨t,ht,least⟩:=(KC.prod (isCompact_sphere (0:ℝ×ℝ) 1)).exists_isMinOn N cF
    refine ⟨f t,strict t ht,?_⟩
    intro y hy w
    by_cases wz:w=0
    · simp [wz]
    have wp:0<‖w‖:=norm_pos_iff.mpr wz
    let w':ℝ×ℝ:=‖w‖⁻¹ • w
    have wm:w'∈S:=by
      change w'∈sphere (0:ℝ×ℝ) 1
      rw [mem_sphere,dist_zero_right]
      change ‖‖w‖⁻¹ • w‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr wp),inv_mul_cancel₀ wp.ne']
    have h:=least (show (y,w')∈K×ˢS from ⟨hy,wm⟩)
    have h':f t*‖w‖^2≤f (y,w')*‖w‖^2:=mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have eq:f (y,w')*‖w‖^2=f (y,w):=by
      change (p y*(‖w‖⁻¹*w.1)^2+2*q y*(‖w‖⁻¹*w.1)*(‖w‖⁻¹*w.2)+
        s y*(‖w‖⁻¹*w.2)^2)*‖w‖^2=_
      dsimp only [f,Prod.fst,Prod.snd]
      field_simp [wp.ne'] <;> ring
    exact h'.trans_eq eq
  · refine ⟨1,one_pos,?_⟩
    intro y hy _
    exact (N ⟨(y,((1:ℝ),0)),hy,by
      change ((1:ℝ),0)∈sphere (0:ℝ×ℝ) 1
      simp [mem_sphere,dist_zero_right,Prod.norm_def]⟩).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_physical_two_screen_has_its_own_uniform_coercivity_on_each_actual_compact_angle_disk
