import C30RTod5TheActualPositiveRegularHorizonGraphPaysTheLipschitzPriceOfItsTrueOddExtensionFromItsSameInteriorSlopeAndLinearTraceR2

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- A genuine linearly trapped reflected graph already has a well
defined *admissible written jet* at the true rim. When it differentiates,
all tangential derivatives vanish and the true normal derivative is
bounded by its same trace slope. When it does not yet differentiate,
the written derivative is zero, so no hidden preliminary (C¹)
assumption is needed for the local weak regularity theorem. -/
theorem c30rTod5_the_actual_odd_regular_faces_own_linear_trapping_pays_its_actual_written_slope_at_the_original_zero_plane
    (w:SpaceModel→ℝ)(q:SpaceModel)(q0:q 0=0)(k:ℝ)(kp:0≤k)
    (near:∀ᶠ x in 𝓝 q,|w x|≤k*|x 0|):
    w q=0 ∧ ∀v:SpaceModel,|fderiv ℝ w q v|≤k*|v 0|:=by
  have wq:w q=0:=by
    have R:=near.self_of_nhds
    rw [q0,abs_zero,mul_zero] at R
    exact abs_eq_zero.mp (le_antisymm R (abs_nonneg _))
  refine ⟨wq,?_⟩
  intro v
  by_cases df:DifferentiableAt ℝ w q
  · let x:ℝ→SpaceModel:=fun t=>q+t • v
    let f:=w∘x
    have x0:x 0=q:=by simp [x]
    have xd:HasDerivAt x v 0:=by
      simpa [x,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add q)
    have w_d:HasFDerivAt w (fderiv ℝ w q) (x 0):=x0.symm ▸ df.hasFDerivAt
    have fd:HasDerivAt f (fderiv ℝ w q v) 0:=w_d.comp_hasDerivAt 0 xd
    have xC:Tendsto x (𝓝[>] (0:ℝ)) (𝓝 q):=by
      simpa only [x0] using (xd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have F:∀ᶠ t in 𝓝[>] (0:ℝ),|f t|≤k*|x t 0|:=xC.eventually near
    have Y:∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
    have f0:f 0=0:=by rw [show f 0=w (x 0) from rfl,x0,wq]
    have L:=fd.tendsto_slope_zero_right.abs
    apply le_of_tendsto L
    filter_upwards [F,Y] with t ft tP
    simp only [zero_add,smul_eq_mul,←div_eq_inv_mul]
    rw [f0,sub_zero,abs_div,abs_of_pos tP]
    apply (div_le_iff₀ tP).mpr
    have read:x t 0=t*v 0:=by change q 0+t*v 0=_;rw [q0,zero_add]
    rw [read,abs_mul,abs_of_pos tP] at ft
    exact ft.trans_eq (by ring)
  · rw [fderiv_zero_of_not_differentiableAt df,zero_apply,abs_zero]
    exact mul_nonneg kp (abs_nonneg _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_odd_regular_faces_own_linear_trapping_pays_its_actual_written_slope_at_the_original_zero_plane
