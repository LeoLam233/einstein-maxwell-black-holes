import integration_tod3.SpinActualTheUnitChartErnstAndMaxwellEstimatesAreEntirelyLocalArrayIdentitiesOfTheDilatedOriginalFieldsWithoutChangingTheWholeSpacetime

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic EMClassification.PairedFlux
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

def actualSpinTheOldPairInOriginalMassUnits (μ:ℝ) (S:ActualPairSlot):ActualPairSlot where
  a:=S.a
  j:=S.j
  p:=S.p
  n:=S.n
  m:=S.m
  W₀:=S.W₀
  K₂:=μ^2*S.K₂
  E₁:=μ • S.E₁
  B₁:=μ • S.B₁
  magnetic:=μ • S.magnetic
  c:=μ • S.c
  lapse_nonneg:=S.lapse_nonneg
  lapse_compare:=S.lapse_compare
  m_pos:=S.m_pos
  W_nonneg:=S.W_nonneg
  K_nonneg:=mul_nonneg (sq_nonneg _) S.K_nonneg
  m_exact:=S.m_exact
  W_exact:=S.W_exact
  B_exact:=by
    rw [S.B_exact]
    ext i
    simp only [qRaw,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields
    (S:ActualPairSlot) (E X:V3) (b μ:ℝ):
    let Q:=actualSpinTheOldPairInOriginalMassUnits μ S
    Q.t=S.t ∧ Q.n=S.n ∧ sq3 X-Q.n^2=sq3 X-S.n^2 ∧
      EStar Q (μ • E) b=μ • EStar S E b ∧
      cross3 X Q.c=μ • cross3 X S.c ∧ EPlus Q (μ • E) X b=μ • EPlus S E X b:=by
  intro Q
  have c:cross3 X Q.c=μ • cross3 X S.c:=by
    ext i;fin_cases i <;> simp [cross3,Q,actualSpinTheOldPairInOriginalMassUnits] <;> ring
  have e:EStar Q (μ • E) b=μ • EStar S E b:=by
    ext i;simp only [EStar,Q,actualSpinTheOldPairInOriginalMassUnits,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  refine ⟨rfl,rfl,rfl,e,c,?_⟩
  unfold EPlus;rw [c,e,smul_sub,smul_comm μ (1/2:ℝ)]

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_scaling_the_two_true_physical_vector_rows_in_the_one_original_chart_scales_its_transport_coefficient_and_no_metric_atlas_is_replaced
    (p:M) (E Z:RestActualSpatialDivergenceField A) (μ:ℝ) (x:SpaceModel):
    actualLocalPhysicalPairedNativeFlux (fun z=>A.metric p (μ • z))
      (fun z=>μ • (E.vector p (μ • z)).ofLp) (fun z=>μ • (Z.vector p (μ • z)).ofLp) x=
      μ • actualPhysicalTransportNativeEPlus E Z p (μ • x):=by
  change (actualSpinCoframe (A.metric p (μ • x))).mulVec (μ • (E.vector p (μ • x)).ofLp-(1/2:ℝ) • μ • (Z.vector p (μ • x)).ofLp)=μ • (actualSpinCoframe (A.metric p (μ • x))).mulVec ((E.vector p (μ • x)).ofLp-(1/2:ℝ) • (Z.vector p (μ • x)).ofLp)
  rw [smul_comm (1/2:ℝ) μ,←smul_sub,Matrix.mulVec_smul]

theorem actual_spin_the_original_raw_fields_in_one_ADM_chart_pay_the_full_old_Maxwell_vector_and_the_original_log_rim_without_assuming_any_global_mass_rescaling
    {Y:Type*} {f:Filter Y} (p:M) (T Z:RestActualSpatialDivergenceField A) (Er Φ:SpaceModel→ℂ) (β:ℂ)
    (Λ:SpaceModel→ℝ) (S:Y→ActualPairSlot) (e X:Y→V3) (y:Y→SpaceModel) (L μ:ℝ)
    (Lp:1≤L) (mp:0<μ) (far:Tendsto (fun j=>‖y j‖) f atTop)
    (dif:∀ᶠj in f,DifferentiableAt ℝ Λ (y j)):
    let x:=fun j=>μ⁻¹ • y j
    let h₁:=fun z=>A.metric p (μ • z)
    let L₁:=fun z=>Λ (μ • z)
    let TV:=fun z=>μ • (T.vector p (μ • z)).ofLp
    let ZV:=fun z=>μ • (Z.vector p (μ • z)).ofLp
    (∀ᶠj in f,ActualLocalRealCartesianMaxwellAndErnstRowsAt h₁ TV ZV
      (fun z=>Er (μ • z)) (fun z=>Φ (μ • z)) β L₁ (actualSpinTheOldPairInOriginalMassUnits μ (S j)) (μ • e j) (X j) (x j) L)→
    Tendsto (fun j=>Λ (y j) • actualPhysicalTransportNativeEPlus T Z p (y j)-actualNativeFrameD (A.metric p) Λ (y j)) f (𝓝 0) ∧
      ∃K≥0,∀ᶠj in f,|actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus T Z p) (y j) (y j)/2-1|≤K*((1+Real.log ‖y j‖)/‖y j‖):=by
  intro x h₁ L₁ TV ZV rows
  have xy (j:Y):μ • x j=y j:=by rw [show x j=μ⁻¹ • y j from rfl,smul_smul,mul_inv_cancel₀ mp.ne',one_smul]
  have xfar:Tendsto (fun j=>‖x j‖) f atTop:=by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [far.eventually_ge_atTop (μ*a)] with j h
    rw [show ‖x j‖=μ⁻¹*‖y j‖ by rw [show x j=μ⁻¹ • y j from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp)],inv_mul_eq_div,le_div_iff₀ mp]
    simpa only [mul_comm a μ] using h
  let E₀:=actualPhysicalTransportNativeEPlus T Z p
  have eq:actualLocalPhysicalPairedNativeFlux h₁ TV ZV=fun z=>μ • E₀ (μ • z):=funext (actual_spin_scaling_the_two_true_physical_vector_rows_in_the_one_original_chart_scales_its_transport_coefficient_and_no_metric_atlas_is_replaced p T Z μ)
  obtain ⟨v,K,kq,bnd⟩:=actual_spin_the_genuine_local_mass_dilated_cartesian_arrays_alone_produce_the_vector_flux_and_the_correct_logarithmic_radial_price_without_a_second_spacetime h₁ TV ZV _ _ β L₁ (fun j=>actualSpinTheOldPairInOriginalMassUnits μ (S j)) (fun j=>μ • e j) X x L Lp xfar rows
  rw [eq] at v bnd
  obtain ⟨V,B⟩:=actual_spin_the_whole_unscaled_two_field_error_and_the_summable_angular_price_survive_return_from_the_positive_true_original_ADM_mass_unit μ mp (A.metric p) Λ E₀ x (by simpa only [xy] using far) (by simpa only [xy] using dif) K kq v bnd
  refine ⟨by simpa only [xy] using V,K*μ*(1+|Real.log μ|),by positivity,by simpa only [xy] using B⟩
#print axioms actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields
#print axioms actual_spin_scaling_the_two_true_physical_vector_rows_in_the_one_original_chart_scales_its_transport_coefficient_and_no_metric_atlas_is_replaced
#print axioms actual_spin_the_original_raw_fields_in_one_ADM_chart_pay_the_full_old_Maxwell_vector_and_the_original_log_rim_without_assuming_any_global_mass_rescaling
end
end EMClassification.Tod3.SpinEnd