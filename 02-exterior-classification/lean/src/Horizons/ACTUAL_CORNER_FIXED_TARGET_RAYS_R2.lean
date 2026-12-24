import TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_HESSIAN_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The endpoint s • e is the identical interior comparison point
for all approaching chart points. Lengths and unit directions are
the actual straight segments to that endpoint, not parallel translates. -/
theorem horizon_corner_actual_fixed_target_rays_from_approaching_origins
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (hx : Tendsto x atTop (𝓝 0))
    (e : E) (he : ‖e‖ = 1) (s : ℝ) (hs : 0 < s) :
    let v := fun j => s • e - x j
    let l := fun j => ‖v j‖
    let w := fun j => (l j)⁻¹ • v j
    Tendsto l atTop (𝓝 s) ∧ Tendsto w atTop (𝓝 e) ∧
      ∀ᶠ j in atTop, 0 < l j ∧ ‖w j‖ = 1 ∧ x j + l j • w j = s • e := by
  dsimp only
  let v := fun j => s • e - x j
  let l := fun j => ‖v j‖
  let w := fun j => (l j)⁻¹ • v j
  have hv : Tendsto v atTop (𝓝 (s • e)) := by
    have hConst : Tendsto (fun _ : ℕ => s • e) atTop (𝓝 (s • e)) := tendsto_const_nhds
    simpa only [sub_zero] using hConst.sub hx
  have hl : Tendsto l atTop (𝓝 s) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hs,he,mul_one] using hv.norm
  have hw : Tendsto w atTop (𝓝 e) := by
    simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using (hl.inv₀ hs.ne').smul hv
  refine ⟨hl,hw,?_⟩
  filter_upwards [hl.eventually (Ioi_mem_nhds hs)] with j hj
  have hj' : 0 < l j := hj
  refine ⟨hj',?_,?_⟩
  · change ‖(l j)⁻¹ • v j‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj')]
    exact inv_mul_cancel₀ hj'.ne'
  · rw [show l j • w j = v j by dsimp only [w]; rw [smul_smul,mul_inv_cancel₀ hj'.ne',one_smul]]
    dsimp only [v]
    abel

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_fixed_target_rays_from_approaching_origins
