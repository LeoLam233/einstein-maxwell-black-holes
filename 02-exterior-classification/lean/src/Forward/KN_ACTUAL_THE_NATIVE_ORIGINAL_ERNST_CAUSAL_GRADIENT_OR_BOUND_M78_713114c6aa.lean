import TOD2_FORWARD_KN_ACTUAL_ALL_FOUR_DERIVATIVES_OF_THE_TRUE_REGISTERED_RADIAL_ERNST_POTENTIAL_HAVE_THE_OLD_INVERSE_NORM_D_TIMES_N_SQUARED_W_MINUS_K_SQUARED_IN_EVERY_ORIGINAL_GAUSS_ROOM_M75
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
local notation "E" => SpaceTimeModel

theorem kn_actual_smooth_inverse_of_a_complex_scalar_on_a_real_normed_space
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : V→ℂ) (x : V) (n : ℕ∞ω)
    (hχ : ContDiffAt ℝ n χ x) (h0 : χ x≠0) :
    ContDiffAt ℝ n (fun y=>(χ y)⁻¹) x := by
  have hre : ContDiffAt ℝ n (fun y=>(χ y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hχ
  have him : ContDiffAt ℝ n (fun y=>(χ y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hχ
  have hN : ContDiffAt ℝ n (fun y=>Complex.normSq (χ y)) x := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have hinvN : ContDiffAt ℝ n (fun y=>(Complex.normSq (χ y))⁻¹) x :=
    hN.inv (Complex.normSq_pos.mpr h0).ne'
  have hreal : ContDiffAt ℝ n (fun y=>((Complex.normSq (χ y))⁻¹ : ℝ)) x := hinvN
  have hco : ContDiffAt ℝ n (fun y=>(((Complex.normSq (χ y))⁻¹ : ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  have hbar : ContDiffAt ℝ n (fun y=>star (χ y)) x :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.contDiffAt.comp x hχ
  have eq : (fun y=>(χ y)⁻¹)=ᶠ[𝓝 x] (fun y=>star (χ y)*(((Complex.normSq (χ y))⁻¹ : ℝ):ℂ)) := by
    filter_upwards [hχ.continuousAt.eventually (isOpen_compl_singleton.mem_nhds h0)] with y hy
    rw [Complex.ofReal_inv]
    have hb : star (χ y)≠0 := star_ne_zero.mpr hy
    have hd : (Complex.normSq (χ y):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hy).ne'
    field_simp [hy,hd,hb]
    rw [actual_normSq_real_denominator,mul_div_assoc,div_self hy,mul_one]
  exact (hbar.mul hco).congr_of_eventuallyEq eq



theorem kn_actual_the_reduced_original_Ernst_radial_potential_is_smooth_in_each_genuine_original_rotation_chart_before_using_any_Gauss_cost_or_causal_estimate
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (y:E) (hy:y∈Ω) (safe:0<1+g y 0 0):
    ContDiffAt ℝ ∞ (fun z=> -(knActualOriginalReducedSecondPotential Er z).re) y:=by
  let U:=originalU Er
  have us:ContDiffAt ℝ ∞ U y:=(actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth).contDiffAt (P.ernst.isOpen.mem_nhds hy)
  have un:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F H P y hy safe
  have formula:(fun z=>knActualOriginalReducedSecondPotential Er z)=(fun z=> -(1-U z)/U z):=by
    funext z
    change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have z:ContDiffAt ℝ ∞ (fun z=>knActualOriginalReducedSecondPotential Er z) y:=by
    rw [formula]
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.sub us).neg.mul (kn_actual_smooth_inverse_of_a_complex_scalar_on_a_real_normed_space U y ∞ us un)
  exact (Complex.reCLM.contDiff.contDiffAt.comp y z).neg

theorem kn_actual_smoothness_of_a_registered_scalar_on_a_true_native_inverse_chart_pushes_to_the_original_manifold_at_the_same_event
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M]
    (K:OpenPartialHomeomorph E M) (y:E) (hy:y∈K.source) (idiff:ContMDiffAt STModel STModel ∞ K.symm (K y))
    (q:E→ℝ) (P:M→ℝ) (germ:q=ᶠ[𝓝 y](P∘K)) (qs:ContDiffAt ℝ ∞ q y):
    ContMDiffAt STModel RModel ∞ P (K y):=by
  have back:K.symm (K y)=y:=K.left_inv hy
  have ct:Tendsto K.symm (𝓝 (K y)) (𝓝 y):=by simpa only [back] using idiff.continuousAt.tendsto
  have reg:P=ᶠ[𝓝 (K y)](q∘K.symm):=by
    filter_upwards [K.open_target.eventually_mem (K.map_source hy),ct.eventually germ] with z hz read
    exact (read.trans (congrArg P (K.right_inv hz))).symm
  have qc:ContMDiffAt STModel RModel ∞ q (K.symm (K y)):=by rw [back];exact contMDiffAt_iff_contDiffAt.mpr qs
  exact (qc.comp (K y) idiff).congr_of_eventuallyEq reg

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_reduced_original_Ernst_radial_potential_is_smooth_in_each_genuine_original_rotation_chart_before_using_any_Gauss_cost_or_causal_estimate
#print axioms EMClassification.Tod3.Recovery.kn_actual_smoothness_of_a_registered_scalar_on_a_true_native_inverse_chart_pushes_to_the_original_manifold_at_the_same_event
