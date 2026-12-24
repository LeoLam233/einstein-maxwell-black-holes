import TOD2_ANY_END_KID_ACTUAL_RELATIVE_CONNECTED_ZERO_R2
import Mathlib.Analysis.Normed.Module.Connected
import PHYSICAL_GEOMETRY

/-! The genuine Euclidean exterior in the same marked AF coordinates is
preconnected. Radial rescaling uses its actual radius, not mixed labels. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem actual_marked_AF_tail_is_preconnected (R:ℝ) (r0:0≤R) :
    IsPreconnected {x:SpaceModel|R<‖x‖} := by
  have rk : 1<Module.rank ℝ SpaceModel := by
    rw [←Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  let S:=sphere (0:SpaceModel) 1
  let f:=fun p:ℝ×SpaceModel=>p.1 • p.2
  have F : Continuous f := continuous_fst.smul continuous_snd
  have C : IsPreconnected ((Ioi R).prod S) :=
    isPreconnected_Ioi.prod (isPreconnected_sphere rk 0 1)
  have E : f '' ((Ioi R).prod S)={x:SpaceModel|R<‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨a,u⟩,⟨ar,us⟩,rfl⟩
      have U : ‖u‖=1 := by
        have H : dist u (0:SpaceModel)=1 := us
        simpa only [dist_zero_right] using H
      change R<‖a • u‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (r0.trans_lt ar),U,mul_one]
      exact ar
    · intro h
      change R<‖x‖ at h
      have h0 : 0<‖x‖ := r0.trans_lt h
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨h,?_⟩,?_⟩
      · change dist (‖x‖⁻¹ • x) (0:SpaceModel)=1
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0),
          inv_mul_cancel₀ h0.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x)=x
        rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
  rw [←E]
  exact C.image f F.continuousOn

theorem actual_relative_KID_nowhere_zero_on_same_far_tail
    {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W:SpaceModel→F) (R α C:ℝ) (R1:1≤R) (α0:0<α) (C0:0≤C)
    (H:∀x:SpaceModel,R<‖x‖→DifferentiableAt ℝ W x∧
      ‖fderiv ℝ W x‖≤C*‖x‖^(-1-α:ℝ)*‖W x‖)
    (seed:∃x:SpaceModel,R<‖x‖∧W x≠0) :
    ∀x:SpaceModel,R<‖x‖→W x≠0 := by
  apply actual_relative_KID_nowhere_zero_from_one_nonzero_on_same_connected_end
    W {x|R<‖x‖} (isOpen_lt continuous_const continuous_norm)
    (actual_marked_AF_tail_is_preconnected R (zero_le_one.trans R1))
    (fun x hx=>(H x hx).1) C _ seed
  intro x hx
  have price : ‖x‖^(-1-α:ℝ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos
    (R1.trans hx.le) (by linarith only [α0])
  refine (H x hx).2.trans ?_
  exact mul_le_mul_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left price C0) (norm_nonneg (W x))

end
end EMClassification
#print axioms EMClassification.actual_marked_AF_tail_is_preconnected
#print axioms EMClassification.actual_relative_KID_nowhere_zero_on_same_far_tail
