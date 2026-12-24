import C30RTod5TheSameNativeStationaryCartesianFluxAndItsTrueAffineDilationShareTheirUnweightedMaximalEquationR2
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap Metric
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel

/-- A small true Cartesian analysis ball and each of its independently
recentered logarithmic receivers are inside the originally retained
annulus. No late filling cuts through the smaller ball. -/
theorem c30rTod5_the_same_moving_harmonic_recenter_keeps_the_entire_physical_half_radius_within_its_true_outer_buffer
    (q x:V)(qr:0<‖q‖)(X:x∈ball (0:V) 16):
    let r:=‖q‖
    let ε:=r/128
    let p:=actualGraphOuterDilation q ε x
    r/2<‖p‖ ∧ p∈ball q (3*r/4) ∧ ball p (‖p‖/2)⊆ball q (3*r/4):=by
  intro r ε p
  have ep:0<ε:=div_pos qr (by norm_num)
  have xn:‖x‖<16:=by simpa only [mem_ball,dist_zero_right] using X
  have pr:‖p-q‖<r/8:=by
    change ‖q+ε • x-q‖<_
    rw [add_comm q,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
    exact (mul_lt_mul_of_pos_left xn ep).trans_eq (by dsimp [ε];ring)
  have pU:‖p‖<r+r/8:=by
    have b:‖p‖≤‖q‖+‖p-q‖:=by
      change ‖p‖≤_
      simpa only [add_sub_cancel] using norm_add_le q (p-q)
    change ‖p‖<‖q‖+r/8
    linarith only [b,pr]
  have pL:r/2<‖p‖:=by
    have b:‖q‖≤‖p‖+‖p-q‖:=by
      simpa only [sub_sub_cancel] using norm_sub_le p (p-q)
    linarith only [b,pr,qr]
  refine ⟨pL,?_,?_⟩
  · rw [mem_ball,dist_eq_norm]
    linarith only [pr,qr]
  · intro y Y
    rw [mem_ball,dist_eq_norm] at Y ⊢
    linarith only [pr,Y,pU,qr,norm_sub_le_norm_sub_add_norm_sub y p q]

theorem c30rTod5_the_same_actual_harmonic_height_divided_by_its_true_two_rulers_keeps_the_exact_cartesian_first_jet
    (v:V→ℝ)(q x:V)(ε ν:ℝ)(εp:0<ε)(νp:0<ν):
    let a:=actualGraphOuterDilation q ε
    let v₀:=fun y:V=>v y/ν
    let h:=fun y:V=>v (a y)/(ε*ν)
    DifferentiableAt ℝ v₀ (a x)→
    fderiv ℝ h x=fderiv ℝ v₀ (a x) ∧
    fderiv ℝ v (a x)=ν • fderiv ℝ h x:=by
  intro a v₀ h vd
  have h₀:h=fun y:V=>ε⁻¹*v₀ (a y):=by
    funext y
    dsimp [h,v₀]
    field_simp [εp.ne',νp.ne']
  have d:HasFDerivAt (fun y:V=>ε⁻¹*v₀ (a y))
    (ε⁻¹ • (fderiv ℝ v₀ (a x)).comp (ε • ContinuousLinearMap.id ℝ V)) x:=
    (vd.hasFDerivAt.comp x (actualGraph_outer_affine_dilation_fderiv q ε x)).const_mul ε⁻¹
  have val:fderiv ℝ h x=fderiv ℝ v₀ (a x):=by
    rw [h₀,d.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    field_simp [εp.ne']
  have v1:v=fun y:V=>ν*v₀ y:=by
    funext y
    dsimp [v₀]
    field_simp [νp.ne']
  refine ⟨val,?_⟩
  rw [v1,(vd.hasFDerivAt.const_mul ν).fderiv, val]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_moving_harmonic_recenter_keeps_the_entire_physical_half_radius_within_its_true_outer_buffer
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_harmonic_height_divided_by_its_true_two_rulers_keeps_the_exact_cartesian_first_jet
