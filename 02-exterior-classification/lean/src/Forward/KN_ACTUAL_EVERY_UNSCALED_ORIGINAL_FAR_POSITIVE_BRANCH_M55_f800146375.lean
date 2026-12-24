import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_ADM_ERNST_MONOPOLE_FORCES_P_OVER_R_TO_ONE_B_OVER_R_TO_ZERO_AND_P_TO_PLUS_INFINITY_IN_ALL_ANGULAR_DIRECTIONS_BEFORE_CHOOSING_THE_INNER_MASS_GAP_M47
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci StationaryTransform KNConverse
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_raw_ADM_Ernst_monopole_fixes_the_inverse_mass_slope_of_the_same_reduced_second_potential
    (μ:ℝ) (mp:0<μ) (Er:SpaceTimeModel→ℂ) (y:ℝ→SpaceTimeModel)
    (mass:Tendsto (fun r:ℝ=>(r:ℂ)*(Er (y r)-1)) atTop (𝓝 (-2*(μ:ℂ)))):
    let V:=fun r=>knActualOriginalReducedSecondPotential Er (y r)
    Tendsto (fun r:ℝ=>V r/(r:ℂ)) atTop (𝓝 (-(μ:ℂ)⁻¹)) ∧
      Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 μ⁻¹) ∧ Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0) ∧
      Tendsto (fun r:ℝ=> -(V r).re) atTop atTop := by
  intro V
  have mn:(μ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr mp.ne'
  let U:=fun r=>originalU Er (y r)
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (μ:ℂ)):=by
    have m:=mass.div_const (-2:ℂ)
    rw [show (-2*(μ:ℂ))/(-2:ℂ)=(μ:ℂ) by ring] at m
    exact m.congr (fun r=>by change (r:ℂ)*(Er (y r)-1)/(-2)=(r:ℂ)*((1-Er (y r))/2);ring)
  have ri:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have ci:=ri.sub (ru.inv₀ mn)
  have cv:Tendsto (fun r:ℝ=>V r/(r:ℂ)) atTop (𝓝 (-(μ:ℂ)⁻¹)):=by
    rw [zero_sub] at ci
    apply ci.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),ru.eventually_ne mn] with r hr hn
    have rn:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
    have un:U r≠0:=right_ne_zero_of_mul hn
    change ((r⁻¹:ℝ):ℂ)-((r:ℂ)*U r)⁻¹=(-(sinAngle (Real.pi/2))*(1-U r)/chiAngle (U r) (Real.pi/2))/(r:ℂ)
    rw [Complex.ofReal_inv,kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle]]
    field_simp [rn,un]
    ring
  have rread (z:ℂ) (r:ℝ):(z/(r:ℂ)).re=z.re/r:=by
    simp only [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have iread (z:ℂ) (r:ℝ):(z/(r:ℂ)).im=z.im/r:=by
    simp only [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  have neg: Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 μ⁻¹):=by
    have a:=((Complex.continuous_re.tendsto (-(μ:ℂ)⁻¹)).comp cv).neg
    simpa only [Function.comp_def,rread,neg_div,Complex.neg_re,←Complex.ofReal_inv,Complex.ofReal_re,neg_neg] using a
  have im: Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0):=by
    have a:=(Complex.continuous_im.tendsto (-(μ:ℂ)⁻¹)).comp cv
    simpa only [Function.comp_def,iread,Complex.neg_im,←Complex.ofReal_inv,Complex.ofReal_im,neg_zero] using a
  refine ⟨cv,neg,im,tendsto_atTop.2 ?_⟩
  intro k
  have ah:0<μ⁻¹/2:=div_pos (inv_pos.mpr mp) (by norm_num)
  have high:∀ᶠ r:ℝ in atTop,μ⁻¹/2< -(V r).re/r:=neg.eventually (lt_mem_nhds (by linarith only [inv_pos.mpr mp]))
  filter_upwards [high,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (k/(μ⁻¹/2))] with r h hr big
  have val:= (lt_div_iff₀ hr).mp h
  have kl: k≤r*(μ⁻¹/2):=(div_le_iff₀ ah).mp big
  exact kl.trans (by simpa only [mul_comm] using val.le)


theorem kn_actual_the_unrescaled_original_H_in_its_true_ADM_chart_has_positive_unbounded_radial_potential_with_slope_inverse_mass_on_every_physical_end_direction
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pos:0<D.sameADMMass) (s:ℝ) (sC:D.cutRadius<s) (s0:0<s) (x:ℝ→SpaceModel)
    (rad:∀ᶠ r in atTop,‖x r‖=r):
    let C:=D.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let V:=fun r:ℝ=>knActualOriginalReducedSecondPotential (C.ernst ψ) (restTimeWrittenSlice τ (x r))
    Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 D.sameADMMass⁻¹) ∧ Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0) ∧ Tendsto (fun r:ℝ=> -(V r).re) atTop atTop:=by
  intro C ψ V
  have old:=(rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ D s sC s0 x rad).1
  exact (kn_actual_the_true_raw_ADM_Ernst_monopole_fixes_the_inverse_mass_slope_of_the_same_reduced_second_potential D.sameADMMass pos (C.ernst ψ) (fun r=>restTimeWrittenSlice τ (x r)) old).2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_unrescaled_original_H_in_its_true_ADM_chart_has_positive_unbounded_radial_potential_with_slope_inverse_mass_on_every_physical_end_direction
