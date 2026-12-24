import integration_tod3.RestActualOriginalReceiptMassUnits
import integration_tod3.SpinActualTheOriginalPhysicalCartesianInverseIsCofinalOnTheMarkedEndAndReturnsTheUnscaledMetricFromItsOwnConformalSlotLimit
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_ERNST_PRESSURE_GEOMETRY_AND_SHIFT_R2

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 RestHarmonic PairedGeometry StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem actual_spin_the_true_stationary_Ernst_and_Maxwell_monopoles_determine_the_positive_square_root_of_the_real_Killing_norm_on_the_whole_outer_rim
    (Er Φ:ℝ→ℂ) (β:ℂ)
    (e:Tendsto (fun r:ℝ=>(r:ℂ)*(Er r-1)) atTop (𝓝 (-2:ℂ)))
    (f:Tendsto (fun r:ℝ=>(r:ℂ)*Φ r) atTop (𝓝 β)):
    let U:=fun r=>(1-Er r)/2
    let F:=fun r=>(Er r).re+Complex.normSq (Φ r)
    Tendsto (fun r=>Real.sqrt (F r/Complex.normSq (U r))/r) atTop (𝓝 1):=by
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
    have z:=(step (fun r=>Er r-1) (-2) e).add_const 1
    simpa only [sub_add_cancel,zero_add] using z
  have ph:=step Φ β f
  have fl:Tendsto F atTop (𝓝 1):=by
    have a:=(Complex.continuous_re.continuousAt.tendsto.comp er).add (Complex.continuous_normSq.continuousAt.tendsto.comp ph)
    simpa only [Function.comp_apply,Complex.one_re,map_zero,add_zero,F] using a
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 1):=by
    have a:=e.div_const (-2:ℂ)
    rw [show (-2:ℂ)/(-2:ℂ)=1 by norm_num] at a
    apply a.congr;intro r;dsimp [U];ring
  have lim:Tendsto (fun r=>Real.sqrt (F r)/‖(r:ℂ)*U r‖) atTop (𝓝 1):=by
    have h:=(fl.sqrt.div ru.norm (by norm_num : ‖(1:ℂ)‖≠0))
    rw [Real.sqrt_one,norm_one,div_one] at h
    exact h
  apply lim.congr'
  filter_upwards [fl.eventually_const_le zero_lt_one,nz] with r fp hp
  try dsimp only
  rw [Real.sqrt_div fp,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_div,mul_comm]
  
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_spin_the_same_original_H_fixes_the_normalized_positive_Ernst_lapse_on_every_unbounded_physical_cartesian_filter
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pos:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s):
    let μ:=D.sameADMMass
    let C:=D.A.toPhysicalChart
    let e:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let b:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Z:=((e:ℂ)-Complex.I*(b:ℂ))/(μ:ℂ)
    let q:=restActualChargeNormalizingPhase Z
    let P:=(C.toActualMassUnits μ pos).toActualChargePhase q (rest_mass_actual_single_phase_normalizes_signed_charge Z).1
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart∘restActualMassCoordinateDilation μ
    let w:=restTimeWrittenSlice (τ/μ)
    let Λ:=fun y=>Real.sqrt (-P.metric (w y) 0 0/Complex.normSq ((1-P.ernst ψ (w y))/2))
    ∀{Y:Type*} {l:Filter Y} (y:Y→SpaceModel),Tendsto (fun i=>‖y i‖) l atTop→
      Tendsto (fun i=>Λ (y i)/‖y i‖) l (𝓝 1):=by
  intro μ C e b Z q P ψ w Λ Y l y far
  obtain ⟨_,_,_,monopoles⟩:=rest_mass_actual_receipt_one_true_mass_unit_and_duality_phase H τ D pos s sc sp
  refine actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres Λ 1 ?_ y far
  intro x rad
  obtain ⟨a,d⟩:=monopoles x rad
  have lim:=actual_spin_the_true_stationary_Ernst_and_Maxwell_monopoles_determine_the_positive_square_root_of_the_real_Killing_norm_on_the_whole_outer_rim (fun r=>P.ernst ψ (w (x r))) (fun r=>P.complexPotential (w (x r))) (Real.sqrt (Complex.normSq Z)) a d
  apply lim.congr
  intro r
  have real:(P.ernst ψ (w (x r))).re+Complex.normSq (P.complexPotential (w (x r)))= -P.metric (w (x r)) 0 0:=by
    simp [RestActualStationaryChart.ernst,RestActualStationaryChart.complexPotential,Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,←Complex.ofReal_pow,Complex.ofReal_re]
    <;> ring
  try dsimp only
  rw [real]
#print axioms actual_spin_the_true_stationary_Ernst_and_Maxwell_monopoles_determine_the_positive_square_root_of_the_real_Killing_norm_on_the_whole_outer_rim
#print axioms actual_spin_the_same_original_H_fixes_the_normalized_positive_Ernst_lapse_on_every_unbounded_physical_cartesian_filter
end
end EMClassification.Tod3.SpinEnd
