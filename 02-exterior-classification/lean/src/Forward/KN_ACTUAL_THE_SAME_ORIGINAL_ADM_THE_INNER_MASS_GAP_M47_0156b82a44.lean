import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_INPUT_ITSELF_CALIBRATES_ONE_ANGLE_TWO_PHYSICAL_CHARGES_THE_REAL_PHI_OVER_U_LIMIT_AND_THE_MASS_ON_THE_SAME_ORIGINAL_INFINITY_M39
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_RADIAL_AND_AXIAL_COORDINATES_ARE_THE_PARTS_OF_THE_SAME_REGISTERED_SECOND_POTENTIAL_AND_DETERMINE_U_EVEN_AT_ZERO_CHARGE_M39

/-! The sign of p used to propagate the positive branch is not a
boundary hypothesis. In true mass units the old Ernst monopole fixes
(p/r,b/r) -> (1,0) on every original angular approach. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryTransform StationaryRicci KNConverse
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_a_true_normalized_Ernst_monopole_fixes_the_slope_of_its_own_complex_reduced_second_potential
    (Er:SpaceTimeModel→ℂ) (y:ℝ→SpaceTimeModel)
    (mass:Tendsto (fun r:ℝ=>(r:ℂ)*(Er (y r)-1)) atTop (𝓝 (-2:ℂ))):
    let V:=fun r=>knActualOriginalReducedSecondPotential Er (y r)
    Tendsto (fun r:ℝ=>V r/(r:ℂ)) atTop (𝓝 (-1:ℂ)) ∧
      Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 1) ∧ Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0) ∧
      Tendsto (fun r:ℝ=> -(V r).re) atTop atTop := by
  intro V
  let U:=fun r=>originalU Er (y r)
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (1:ℂ)):=by
    have m:=mass.div_const (-2:ℂ)
    rw [show (-2:ℂ)/(-2:ℂ)=1 by norm_num] at m
    exact m.congr (fun r=>by change (r:ℂ)*(Er (y r)-1)/(-2)=(r:ℂ)*((1-Er (y r))/2);ring)
  have ri:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have ci:=ri.sub (ru.inv₀ one_ne_zero)
  have cv:Tendsto (fun r:ℝ=>V r/(r:ℂ)) atTop (𝓝 (-1:ℂ)):=by
    rw [inv_one,zero_sub] at ci
    apply ci.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),ru.eventually_ne one_ne_zero] with r hr hn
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
  have neg: Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 1):=by
    have a:=((Complex.continuous_re.tendsto (-1:ℂ)).comp cv).neg
    simpa only [Function.comp_def,rread,neg_div,Complex.neg_re,Complex.one_re,neg_neg] using a
  have im: Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0):=by
    have a:=(Complex.continuous_im.tendsto (-1:ℂ)).comp cv
    simpa only [Function.comp_def,iread,Complex.neg_im,Complex.one_im,neg_zero] using a
  refine ⟨cv,neg,im,tendsto_atTop.2 ?_⟩
  intro k
  have high:∀ᶠ r:ℝ in atTop,(1:ℝ)/2< -(V r).re/r:=neg.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [high,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*k)] with r h hr big
  have e:=(lt_div_iff₀ hr).mp h
  linarith only [e,big]

theorem kn_actual_the_true_outer_ADM_monopole_forces_positive_unbounded_p_and_sublinear_b_on_every_native_angular_path
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pos:0<D.sameADMMass) (s:ℝ) (sC:D.cutRadius<s) (s0:0<s):
    let m:=D.sameADMMass
    let C:=D.A.toPhysicalChart
    let e:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let b:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Z:=((e:ℂ)-Complex.I*(b:ℂ))/(m:ℂ)
    let q:=restActualChargeNormalizingPhase Z
    let P:=(C.toActualMassUnits m pos).toActualChargePhase q (rest_mass_actual_single_phase_normalizes_signed_charge Z).1
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart∘restActualMassCoordinateDilation m
    ∀x:ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      let y:=fun r:ℝ=>restTimeWrittenSlice (τ/m) (x r)
      let V:=fun r=>knActualOriginalReducedSecondPotential (P.ernst ψ) (y r)
      Tendsto (fun r:ℝ=> -(V r).re/r) atTop (𝓝 1) ∧ Tendsto (fun r:ℝ=>(V r).im/r) atTop (𝓝 0) ∧
        Tendsto (fun r:ℝ=> -(V r).re) atTop atTop := by
  intro m C e b Z q P ψ x rad y V
  obtain ⟨_,_,_,mon⟩:=rest_mass_actual_receipt_one_true_mass_unit_and_duality_phase H τ D pos s sC s0
  exact (kn_actual_a_true_normalized_Ernst_monopole_fixes_the_slope_of_its_own_complex_reduced_second_potential (P.ernst ψ) y (mon x rad).1).2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_outer_ADM_monopole_forces_positive_unbounded_p_and_sublinear_b_on_every_native_angular_path
