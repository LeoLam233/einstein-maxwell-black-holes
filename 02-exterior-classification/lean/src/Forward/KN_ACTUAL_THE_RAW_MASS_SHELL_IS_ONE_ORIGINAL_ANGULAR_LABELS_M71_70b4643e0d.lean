import integration_tod3.RecoveryActualRoundGlobalProduct
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def knActualUnscaledMassShellDilation (c:SpaceModel) (κ r s:ℝ) (lp:0<κ) (law:r=κ*s):
    actualRecoveryRadialExterior c r ≃ₜ actualRecoveryRadialExterior 0 s := by
  let f:=fun y:SpaceModel=>κ⁻¹ • (y-c)
  let g:=fun z:SpaceModel=>c+κ • z
  have fp (y:SpaceModel):dist (f y) 0=dist y c/κ:=by
    rw [dist_zero_right];change ‖κ⁻¹ • (y-c)‖=_
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr lp).le,dist_eq_norm,div_eq_inv_mul]
  have gp (z:SpaceModel):dist (g z) c=κ*dist z 0:=by
    rw [dist_eq_norm,dist_zero_right];change ‖c+κ • z-c‖=_
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg lp.le]
  have fm (y:actualRecoveryRadialExterior c r):f y.val∈actualRecoveryRadialExterior 0 s:=by
    change s<dist (f y.val) 0;rw [fp]
    exact (lt_div_iff₀ lp).mpr (by rw [mul_comm,←law];exact y.property)
  have gm (z:actualRecoveryRadialExterior 0 s):g z.val∈actualRecoveryRadialExterior c r:=by
    change r<dist (g z.val) c;rw [gp,law]
    exact mul_lt_mul_of_pos_left z.property lp
  refine {toFun:=fun y=>⟨f y.val,fm y⟩,invFun:=fun z=>⟨g z.val,gm z⟩,left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=?_}
  · intro y;apply Subtype.ext
    change c+κ • (κ⁻¹ • (y.val-c))=y.val
    rw [smul_smul,mul_inv_cancel₀ lp.ne',one_smul];abel
  · intro z;apply Subtype.ext
    change κ⁻¹ • (c+κ • z.val-c)=z.val
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ lp.ne',one_smul]
  · have cf:Continuous f:=by
      have ca:Continuous (fun _:SpaceModel=>κ⁻¹):=continuous_const
      exact ca.smul (continuous_id.sub continuous_const)
    exact (cf.comp (continuous_subtype_val:Continuous (Subtype.val:actualRecoveryRadialExterior c r→SpaceModel))).subtype_mk _
  · have cg:Continuous g:=by
      have ca:Continuous (fun _:SpaceModel=>κ):=continuous_const
      have cc:Continuous (fun _:SpaceModel=>c):=continuous_const
      exact cc.add (ca.smul continuous_id)
    exact (cg.comp (continuous_subtype_val:Continuous (Subtype.val:actualRecoveryRadialExterior 0 s→SpaceModel))).subtype_mk _

theorem kn_actual_unscaled_mass_shell_dilation_is_a_single_physical_block_not_an_independent_angular_marking
    (c:SpaceModel) (κ r s:ℝ) (lp:0<κ) (law:r=κ*s) (x:actualRecoveryRadialExterior c r):
    ((knActualUnscaledMassShellDilation c κ r s lp law x).val)=κ⁻¹ • (x.val-c):=rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.knActualUnscaledMassShellDilation
#print axioms EMClassification.Tod3.Recovery.kn_actual_unscaled_mass_shell_dilation_is_a_single_physical_block_not_an_independent_angular_marking
