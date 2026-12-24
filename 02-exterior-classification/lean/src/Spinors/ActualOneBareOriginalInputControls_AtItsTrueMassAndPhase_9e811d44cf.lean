import integration_tod3.RestActualTheOneUnscaledOriginalADMReceiptProvesAllTrueComplexErnstAndMaxwellZerothAndFirstLogarithmicRemaindersWithoutAnIndependentFullChartTwist
import integration_tod3.PairedFluxActualOriginalUnitErnstFourPrices

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford PairedGeometry SwitchedFlux RestHarmonic RestNewton
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_spin_rotating_the_same_native_Maxwell_potential_preserves_its_entire_complex_critical_jet_price
    (E Φ:SpaceModel→ℂ) (m:ℝ) (β q:ℂ) (unit:Complex.normSq q=1) (K:ℝ) (x:SpaceModel)
    (smooth:DifferentiableAt ℝ Φ x) (src:restActualComplexCriticalFirstAt E Φ m β K x):
    DifferentiableAt ℝ (fun z=>q*Φ z) x ∧ restActualComplexCriticalFirstAt E (fun z=>q*Φ z) m (q*β) K x:=by
  have norm:‖q‖=1:=by rw [←Real.sqrt_sq (norm_nonneg q),←Complex.normSq_eq_norm_sq,unit,Real.sqrt_one]
  have deriv:HasFDerivAt (fun z=>q*Φ z) (q • fderiv ℝ Φ x) x:=smooth.hasFDerivAt.const_smul q
  refine ⟨deriv.differentiableAt,src.1,?_,?_⟩
  · rw [show (q*β)/(‖x‖:ℂ)=q*(β/(‖x‖:ℂ)) by ring,←mul_sub,norm_mul,norm,one_mul]
    exact src.2.1
  · intro i
    refine ⟨(src.2.2 i).1,?_⟩
    change ‖(fderiv ℝ (fun z=>q*Φ z) x) (endUnitAxis i)+(q*β)*(‖x‖^(-3:ℝ)*x i:ℝ)‖≤_
    rw [deriv.fderiv,smul_apply,smul_eq_mul,mul_assoc,←mul_add,norm_mul,norm,one_mul]
    exact (src.2.2 i).2

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_spin_the_original_positive_mass_and_any_unit_duality_phase_supply_the_four_true_reciprocal_and_ratio_Log_prices_on_every_native_cartesian_ray_jointly
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (q:ℂ) (q1:Complex.normSq q=1):
    let μ:=D.sameADMMass
    let C:=D.A.toPhysicalChart
    let φ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let Er:=fun y=>C.ernst φ (restTimeWrittenSlice τ y)
    let Φ:=fun y=>C.complexPotential (restTimeWrittenSlice τ y)
    let Er₁:=fun z=>Er (μ • z)
    let Φ₁:=fun z=>q*Φ (μ • z)
    let β:=q*((D.critical.coefficient (.inr false):ℂ)+Complex.I*(D.critical.coefficient (.inr true):ℂ))/(μ:ℂ)
    ∃T≥1,∃A≥1,∀z:SpaceModel,T<‖z‖→ActualOuterErnstFourRealPrices Er₁ Φ₁ β A z:=by
  intro μ C φ Er Φ Er₁ Φ₁ β
  let β₀:=(D.critical.coefficient (.inr false):ℂ)+Complex.I*(D.critical.coefficient (.inr true):ℂ)
  obtain ⟨R,ro,K₀,kp,rows⟩:=rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ D
  let K:=K₀*(1+|Real.log μ|)/μ^2
  have kn:0≤K:=by dsimp only [K];positivity
  have base (x:SpaceModel) (hx:max (R/μ) 1<‖x‖):DifferentiableAt ℝ Er₁ x ∧ DifferentiableAt ℝ Φ₁ x ∧ restActualComplexCriticalFirstAt Er₁ Φ₁ 2 β K x:=by
    have far:R<‖μ • x‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos mp,mul_comm μ];exact (div_lt_iff₀ mp).mp ((le_max_left _ _).trans_lt hx)
    obtain ⟨e,p,j⟩:=rows (μ • x) far
    obtain ⟨e₁,p₁,j₁⟩:=rest_actual_complex_critical_rate_survives_same_dilation Er Φ (2*μ) μ β₀ K₀ mp kp x ((le_max_right _ _).trans hx.le) (ro.trans far.le) e p j
    obtain ⟨pd,J⟩:=actual_spin_rotating_the_same_native_Maxwell_potential_preserves_its_entire_complex_critical_jet_price Er₁ (fun z=>Φ (μ • z)) ((2*μ)/μ) (β₀/(μ:ℂ)) q q1 K x p₁ j₁
    refine ⟨e₁,pd,?_⟩
    have b:q*(β₀/(μ:ℂ))=β:=by dsimp only [β,β₀];ring
    rwa [b,show (2*μ)/μ=2 by rw [mul_div_assoc,div_self (show μ≠0 from mp.ne'),mul_one]] at J
  have P:=rest_actual_log_over_radius_zero.const_mul K
  rw [mul_zero] at P
  obtain ⟨T,price⟩:=eventually_atTop.mp (P.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨max (max (R/μ) 1) T,(le_max_right _ _).trans (le_max_left _ _),2+2*‖β‖+16*K+12*(1+‖β‖)*K,?_,?_⟩
  · have g:0≤12*(1+‖β‖)*K:=by positivity
    linarith only [kn,norm_nonneg β,g]
  · intro x hx
    have high:=(le_max_left _ _).trans_lt hx
    obtain ⟨e,p,j⟩:=base x high
    have small:K*(1+Real.log ‖x‖)/‖x‖≤1/2:=by simpa only [←mul_div_assoc] using price _ ((le_max_right _ _).trans hx.le)
    exact actual_outer_same_unit_log_reciprocal_ratio_four_real_slots Er₁ Φ₁ β K x ((le_max_right _ _).trans high.le) kn small e p j
#print axioms actual_spin_rotating_the_same_native_Maxwell_potential_preserves_its_entire_complex_critical_jet_price
#print axioms actual_spin_the_original_positive_mass_and_any_unit_duality_phase_supply_the_four_true_reciprocal_and_ratio_Log_prices_on_every_native_cartesian_ray_jointly
end
end EMClassification.Tod3.SpinEnd