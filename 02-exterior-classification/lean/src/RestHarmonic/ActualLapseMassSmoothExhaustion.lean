import integration_tod3.RestActualLapseMassPhysicalRicci

/-! The complete physical energy is recovered from smooth compact
cutoff tests, without assuming integrability at either type of
inner end. This is the analytic limit after real Stokes, not a
replacement for its geometric boundary terms. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter MeasureTheory Function
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_nondecreasing_smooth_test_exhaustion
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℕ→X→ℝ) (cm : ∀ n,Measurable (c n))
    (c0 : ∀ n x,0≤c n x) (c1 : ∀ n x,c n x≤1)
    (mono : ∀ i j,i≤j→∀ x,c i x≤c j x)
    (cover : ∀ x,∃ n,c n x=1)
    (E : X→ℝ) (Em : Measurable E) (E0 : ∀ x,0≤E x)
    (I : ∀ n,Integrable (fun x=>c n x*E x) μ) (m : ℝ)
    (lim : Tendsto (fun n=>∫ x,c n x*E x ∂μ) atTop (𝓝 m)) :
    Integrable E μ ∧ (∫ x,E x ∂μ)=m := by
  let D := fun x=>ENNReal.ofReal (E x)
  let S := fun n x=>ENNReal.ofReal (c n x*E x)
  have Sm (n : ℕ) : Measurable (S n) := ((cm n).mul Em).ennreal_ofReal
  have SM : Monotone S := by
    intro i j h x
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mono i j h x) (E0 x))
  have Eq : (⨆ n,S n)=D := by
    funext x
    rw [iSup_apply]
    apply le_antisymm
    · apply iSup_le
      intro n
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (c1 n x) (E0 x)).trans_eq (one_mul _))
    · obtain ⟨n,hn⟩ := cover x
      have Z : D x=S n x := by unfold D S; rw [hn,one_mul]
      rw [Z]
      exact le_iSup (fun k=>S k x) n
  have LI : (∫⁻ x,D x ∂μ)=⨆ n,∫⁻ x,S n x ∂μ := by
    rw [←Eq]
    simp_rw [iSup_apply]
    exact lintegral_iSup Sm SM
  have SI (n : ℕ) :
      (∫⁻ x,S n x ∂μ)=ENNReal.ofReal (∫ x,c n x*E x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (I n)
      (Eventually.of_forall (fun x=>mul_nonneg (c0 n x) (E0 x)))).symm
  have P := (ENNReal.continuous_ofReal.continuousAt (x:=m)).tendsto.comp lim
  have Q : Tendsto (fun n=>∫⁻ x,S n x ∂μ) atTop (𝓝 (∫⁻ x,D x ∂μ)) := by
    rw [LI]
    exact tendsto_atTop_iSup (fun _ _ h=>lintegral_mono (SM h))
  have limId := tendsto_nhds_unique Q (P.congr (fun n=>(SI n).symm))
  have EI : Integrable E μ := by
    constructor
    · exact Em.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      change (∫⁻ x,ENNReal.ofReal ‖E x‖ ∂μ)<⊤
      simp_rw [Real.norm_of_nonneg (E0 _)]
      exact limId.trans_lt ENNReal.ofReal_lt_top
  have m0 : 0≤m := ge_of_tendsto lim (Eventually.of_forall
    (fun n=>integral_nonneg (fun x=>mul_nonneg (c0 n x) (E0 x))))
  refine ⟨EI,?_⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg E0) m0).1
    ((ofReal_integral_eq_lintegral_ofReal EI (Eventually.of_forall E0)).trans limId)

theorem rest_mass_actual_zero_continuous_energy_is_zero_everywhere
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (E : X→ℝ)
    (Ec : Continuous E) (E0 : ∀ x,0≤E x) (EI : Integrable E μ)
    (Z : (∫ x,E x ∂μ)=0) : ∀ x,E x=0 := by
  intro x
  by_contra h
  have e : 0<E x := lt_of_le_of_ne (E0 x) (Ne.symm h)
  have P := rest_actual_positive_energy_of_nonzero_continuous_point μ E Ec E0 EI ⟨x,e⟩
  rw [Z] at P
  exact (lt_irrefl _ P)

theorem rest_mass_actual_finite_inner_area_times_two_vanishing_lapse_traces
    (a N D : ℕ→ℝ) (A : ℝ) (B : ∀ᶠ n in atTop,|a n|≤A)
    (L : Tendsto N atTop (𝓝 0)) (J : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n=>a n*N n*D n) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have N₀ := L.norm.mul J.norm
  simp only [norm_zero,zero_mul] at N₀
  have T := N₀.const_mul A
  rw [mul_zero] at T
  refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ T
  filter_upwards [B] with n h
  rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

#print axioms rest_mass_actual_nondecreasing_smooth_test_exhaustion
#print axioms rest_mass_actual_zero_continuous_energy_is_zero_everywhere
#print axioms rest_mass_actual_finite_inner_area_times_two_vanishing_lapse_traces
end
end EMClassification.Tod3.RestHarmonic
