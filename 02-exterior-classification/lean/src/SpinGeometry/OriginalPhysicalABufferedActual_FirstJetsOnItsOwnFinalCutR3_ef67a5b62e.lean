import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! An actual corotating graph comes with a fixed physical buffer around
the angular room. Uniform vanishing of its height on that buffer, with
a uniform true Hessian bound there, forces the true first jet to vanish
on the smaller room. No new solution or separate derivative rate is
assumed. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem actual_buffer_same_height_gradient_bound {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : W→ℝ) (x : W) (t M C : ℝ) (t₀ : 0<t) (M₀ : 0≤M) (C₀ : 0≤C)
    (sv : ∀y∈Metric.closedBall x t,DifferentiableAt ℝ v y)
    (sh : ∀y∈Metric.closedBall x t,DifferentiableAt ℝ (fderiv ℝ v) y ∧
      ‖fderiv ℝ (fderiv ℝ v) y‖≤M)
    (vh : ∀y∈Metric.closedBall x t,‖v y‖≤C) :
    ‖fderiv ℝ v x‖≤(2*C+M*t^2)/t := by
  let L := fderiv ℝ v x
  have xx : x∈Metric.closedBall x t := Metric.mem_closedBall_self t₀.le
  let rem := fun y=>v y-v x-L (y-x)
  have rd (y : W) (hy : y∈Metric.closedBall x t) :
      HasFDerivAt rem (fderiv ℝ v y-L) y := by
    have affine : HasFDerivAt (fun z=>L (z-x)) L y := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
    exact ((sv y hy).hasFDerivAt.sub_const (v x)).sub affine
  have delta (y : W) (hy : y∈Metric.closedBall x t) : ‖fderiv ℝ v y-L‖≤M*t := by
    have h : ‖fderiv ℝ v y-fderiv ℝ v x‖≤M*‖y-x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ v) (fun a ha=>(sh a ha).1)
        (fun a ha=>(sh a ha).2) (convex_closedBall x t) xx hy
    have hxy : ‖y-x‖≤t := by have p := Metric.mem_closedBall.mp hy; rwa [dist_eq_norm] at p
    exact h.trans (mul_le_mul_of_nonneg_left hxy M₀)
  have rembound (y : W) (hy : y∈Metric.closedBall x t) : ‖rem y-rem x‖≤M*t*‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun a ha=>(rd a ha).differentiableAt)
      (fun a ha=>by rw [(rd a ha).fderiv];exact delta a ha) (convex_closedBall x t) xx hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  by_cases u0 : u=0
  · simp [u0]
  have up : 0<‖u‖ := norm_pos_iff.mpr u0
  let w := ‖u‖⁻¹ • u
  have wn : ‖w‖=1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr up.le),inv_mul_cancel₀ up.ne']
  have wu : ‖u‖ • w=u := by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ up.ne',one_smul]
  let y := x+t • w
  have yn : ‖y-x‖=t := by
    change ‖x+t • w-x‖=_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos t₀,wn,mul_one]
  have yy : y∈Metric.closedBall x t := Metric.mem_closedBall.mpr (by rw [dist_eq_norm,yn])
  have ry : rem y=v y-v x-t*L w := by
    change v y-v x-L (x+t • w-x)=_
    rw [add_sub_cancel_left,map_smul,smul_eq_mul]
  have rx : rem x=0 := by simp [rem]
  have rr := rembound y yy
  rw [rx,sub_zero,ry,yn] at rr
  have wy : t*‖L w‖≤2*C+M*t^2 := by
    rw [show t*‖L w‖=‖t*L w‖ by rw [norm_mul,Real.norm_eq_abs t,abs_of_pos t₀]]
    have hm : ‖t*L w‖≤‖v y-v x‖+‖v y-v x-t*L w‖ := by
      calc
        _=‖(v y-v x)-(v y-v x-t*L w)‖ := congrArg norm (by ring)
        _≤_ := norm_sub_le _ _
    exact (hm.trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (vh y yy) (vh x xx))) rr)).trans_eq (by ring)
  have ww : ‖L w‖≤(2*C+M*t^2)/t := (le_div_iff₀ t₀).2 (by simpa only [mul_comm] using wy)
  change ‖L u‖≤(2*C+M*t^2)/t*‖u‖
  conv_lhs => rw [←wu,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right ww (norm_nonneg _)

theorem the_true_uniformly_vanishing_scaled_height_with_its_same_buffered_second_jet_bound_has_a_uniformly_vanishing_native_first_jet
    {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : Filter I) (K U : Set W) (b M : ℝ) (b₀ : 0<b) (M₀ : 0≤M)
    (buffer : ∀x∈K,Metric.closedBall x b⊆U) (v : I→W→ℝ)
    (cv : TendstoUniformlyOn v (fun _=>0) l U)
    (bound : ∀ᶠ n in l,∀y∈U,DifferentiableAt ℝ (v n) y ∧
      DifferentiableAt ℝ (fderiv ℝ (v n)) y ∧ ‖fderiv ℝ (fderiv ℝ (v n)) y‖≤M) :
    TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at cv ⊢
  intro e e₀
  let t := min b (e/(4*(M+1)))
  let C := e*t/4
  have t₀ : 0<t := lt_min b₀ (by positivity)
  have c₀ : 0<C := by unfold C;positivity
  have sm : M*t≤e/4 := by
    have yy : t≤e/(4*(M+1)) := min_le_right _ _
    have u := (le_div_iff₀ (by positivity : 0<4*(M+1))).1 yy
    nlinarith only [u,t₀.le]
  filter_upwards [cv C c₀,bound] with n nclose hn
  intro x hx
  have sub : Metric.closedBall x t⊆U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (buffer x hx)
  have vB (y : W) (hy : y∈Metric.closedBall x t) : ‖v n y‖≤C := by
    have p := (nclose y (sub hy)).le
    simpa only [dist_comm,dist_zero_right] using p
  have G := actual_buffer_same_height_gradient_bound (v n) x t M C t₀ M₀ c₀.le
    (fun y hy=>(hn y (sub hy)).1) (fun y hy=>(hn y (sub hy)).2) vB
  have lower : (2*C+M*t^2)/t≤(3:ℝ)/4*e := by
    apply (div_le_iff₀ t₀).2
    have p := mul_le_mul_of_nonneg_right sm t₀.le
    unfold C
    nlinarith only [p]
  have Z := (G.trans lower).trans_lt (by linarith only [e₀] : (3:ℝ)/4*e<e)
  simpa only [dist_comm,dist_zero_right] using Z

#print axioms the_true_uniformly_vanishing_scaled_height_with_its_same_buffered_second_jet_bound_has_a_uniformly_vanishing_native_first_jet

end
end EMClassification.Tod3.C30RSeatFlux
