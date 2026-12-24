import integration_tod3.SpinActualTheSingleOriginalMassAndChargePhaseFixThePositiveErnstLapseOnEveryEscapingCartesianFilterWithoutAnyAssumedRadialCalibration

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 RestHarmonic PairedGeometry StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

theorem actual_spin_the_Ernst_and_Maxwell_monopoles_in_the_original_physical_units_fix_the_positive_transformed_Killing_lapse_at_reciprocal_mass
    (Er Φ:ℝ→ℂ) (β:ℂ) (μ:ℝ) (mp:0<μ)
    (e:Tendsto (fun r:ℝ=>(r:ℂ)*(Er r-1)) atTop (𝓝 (-2*(μ:ℂ))))
    (f:Tendsto (fun r:ℝ=>(r:ℂ)*Φ r) atTop (𝓝 β)):
    let U:=fun r=>(1-Er r)/2
    let F:=fun r=>(Er r).re+Complex.normSq (Φ r)
    Tendsto (fun r=>Real.sqrt (F r/Complex.normSq (U r))/r) atTop (𝓝 μ⁻¹):=by
  intro U F
  have nz:∀ᶠr:ℝ in atTop,0<r:=eventually_gt_atTop _
  have inv:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,map_zero,Complex.ofReal_zero] using (Complex.ofRealCLM.continuous.continuousAt.tendsto.comp tendsto_inv_atTop_zero)
  have step (Y:ℝ→ℂ) (b:ℂ) (h:Tendsto (fun r:ℝ=>(r:ℂ)*Y r) atTop (𝓝 b)):Tendsto Y atTop (𝓝 0):=by
    have a:=inv.mul h
    rw [zero_mul] at a
    apply a.congr';filter_upwards [nz] with r rp;try dsimp only
    rw [Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr rp.ne'),one_mul]
  have er:Tendsto Er atTop (𝓝 1):=by
    have z:=(step (fun r=>Er r-1) (-2*(μ:ℂ)) e).add_const 1
    simpa only [sub_add_cancel,zero_add] using z
  have ph:=step Φ β f
  have fl:Tendsto F atTop (𝓝 1):=by
    have a:=(Complex.continuous_re.continuousAt.tendsto.comp er).add (Complex.continuous_normSq.continuousAt.tendsto.comp ph)
    simpa only [Function.comp_apply,Complex.one_re,map_zero,add_zero,F] using a
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (μ:ℂ)):=by
    have a:=e.div_const (-2:ℂ)
    rw [show (-2*(μ:ℂ))/(-2:ℂ)=(μ:ℂ) by ring] at a
    apply a.congr;intro r;dsimp [U];ring
  have lim:Tendsto (fun r=>Real.sqrt (F r)/‖(r:ℂ)*U r‖) atTop (𝓝 μ⁻¹):=by
    have h:=(fl.sqrt.div ru.norm (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr mp.ne')))
    rw [Real.sqrt_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp,one_div] at h
    exact h
  apply lim.congr'
  filter_upwards [fl.eventually_const_le zero_lt_one,nz] with r fp hp
  try dsimp only
  rw [Real.sqrt_div fp,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_div,mul_comm]
  

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pos:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s):
    let μ:=D.sameADMMass
    let C:=D.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let w:=restTimeWrittenSlice τ
    let Λ:=fun y=>Real.sqrt (-C.metric (w y) 0 0/Complex.normSq ((1-C.ernst ψ (w y))/2))
    ∀{Y:Type*} {l:Filter Y} (y:Y→SpaceModel),Tendsto (fun i=>‖y i‖) l atTop→
      Tendsto (fun i=>Λ (y i)/‖y i‖) l (𝓝 μ⁻¹) ∧
      Tendsto (fun i=>(μ*Λ (y i))/‖y i‖) l (𝓝 1):=by
  intro μ C ψ w Λ Y l y far
  have V:Tendsto (fun i=>Λ (y i)/‖y i‖) l (𝓝 μ⁻¹):=by
    refine actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres Λ μ⁻¹ ?_ y far
    intro z rad
    obtain ⟨e,f⟩:=rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ D s sc sp z rad
    have lim:=actual_spin_the_Ernst_and_Maxwell_monopoles_in_the_original_physical_units_fix_the_positive_transformed_Killing_lapse_at_reciprocal_mass
      (fun r=>C.ernst ψ (w (z r))) (fun r=>C.complexPotential (w (z r))) _ μ pos e f
    apply lim.congr
    intro r
    have real:(C.ernst ψ (w (z r))).re+Complex.normSq (C.complexPotential (w (z r)))= -C.metric (w (z r)) 0 0:=by
      simp [RestActualStationaryChart.ernst,RestActualStationaryChart.complexPotential,Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,←Complex.ofReal_pow,Complex.ofReal_re]
      <;> ring
    try dsimp only
    rw [real]
  have un:μ≠0:=pos.ne'
  have main:=V.const_mul μ
  rw [mul_inv_cancel₀ un] at main
  exact ⟨V,main.congr (fun i=>by change μ*(Λ (y i)/‖y i‖)=(μ*Λ (y i))/‖y i‖;ring)⟩
#print axioms actual_spin_the_Ernst_and_Maxwell_monopoles_in_the_original_physical_units_fix_the_positive_transformed_Killing_lapse_at_reciprocal_mass
#print axioms actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime
end
end EMClassification.Tod3.SpinEnd