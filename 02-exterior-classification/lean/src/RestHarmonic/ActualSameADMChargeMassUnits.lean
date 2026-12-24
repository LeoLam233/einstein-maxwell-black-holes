import integration_tod3.RestActualOriginalPhysicalCharge
import TOD2_NORM_ACTUAL_ADM_SAME_FIELD_LIMIT_R6

/-! The mass and both charges are the actual asymptotic surface
integrals of one physical chart. Changing the radial mass units
then gives C30R's normalized Ernst/Maxwell coefficients; it does
not assume a new solution or independent normalized fields. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_same_mass_and_charge_Ernst_asymptotic
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r)
    (a : ℝ) (aS : S<a) (a0 : 0<a) :
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
    Tendsto (fun r : ℝ=>(r:ℂ)*(C.ernst Q.ψ (restTimeWrittenSlice τ (x r))-1)) atTop (𝓝 (-2*(M:ℂ))) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*C.complexPotential (restTimeWrittenSlice τ (x r))) atTop (𝓝 ((Qe:ℂ)-Complex.I*(Qm:ℂ))) := by
  have Z := tendsto_nhds_unique (norm_actual_ADM_same_physical_sphere_mass_limit L tail) adm
  have W : L.coefficient (Sum.inl (0,0))=2*M := by linarith only [Z]
  have E := (rest_actual_same_physical_Ernst_and_Phi_monopoles L Q tail x radius).1
  change Tendsto (fun r : ℝ=>(r:ℂ)*(C.ernst Q.ψ (restTimeWrittenSlice τ (x r))-1))
    atTop (𝓝 (-(L.coefficient (.inl (0,0)):ℂ))) at E
  rw [W,Complex.ofReal_mul,Complex.ofReal_ofNat,←neg_mul] at E
  exact ⟨E,rest_actual_same_physical_Phi_has_original_complex_charge L Q tail x radius a aS a0⟩

theorem rest_actual_same_mass_unit_complex_monopole
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M0 : 0<M)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r)
    (a : ℝ) (aS : S<a) (a0 : 0<a) :
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
    Tendsto (fun r : ℝ=>(r:ℂ)*(C.ernst Q.ψ (restTimeWrittenSlice τ (x (M*r)))-1))
      atTop (𝓝 (-2:ℂ)) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*C.complexPotential (restTimeWrittenSlice τ (x (M*r))))
      atTop (𝓝 (((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M:ℂ))) := by
  let z := fun r=>restTimeWrittenSlice τ (x r)
  let φ := fun r=>M*r
  have φ_top : Tendsto φ atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c/M)] with r hr
    exact ((div_le_iff₀ M0).1 hr).trans_eq (mul_comm r M)
  let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
  let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
  have E := rest_actual_same_mass_and_charge_Ernst_asymptotic L Q tail M adm x radius a aS a0
  have m0 : (M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr M0.ne'
  have read (u : SpaceTimeModel→ℂ) (p : ℂ)
      (h : Tendsto (fun r : ℝ=>(r:ℂ)*u (z r)) atTop (𝓝 p)) :
      Tendsto (fun r : ℝ=>(r:ℂ)*u (z (φ r))) atTop (𝓝 (p/(M:ℂ))) := by
    have H := ((tendsto_const_nhds : Tendsto (fun _ : ℝ=>(M:ℂ)⁻¹) atTop (𝓝 (M:ℂ)⁻¹)).mul (h.comp φ_top))
    have E : (M:ℂ)⁻¹*p=p/(M:ℂ) := by rw [div_eq_mul_inv,mul_comm]
    rw [E] at H
    apply H.congr
    intro r
    change (M:ℂ)⁻¹*((((M*r):ℝ):ℂ)*u (z (φ r)))=(r:ℂ)*u (z (φ r))
    rw [Complex.ofReal_mul]
    field_simp [m0]
  have e := read (fun y=>C.ernst Q.ψ y-1) (-2*(M:ℂ)) E.1
  have p := read C.complexPotential ((Qe:ℂ)-Complex.I*(Qm:ℂ)) E.2
  have H : (-2:ℂ)*(M:ℂ)/(M:ℂ)= -2 := by field_simp [m0]
  rw [H] at e
  exact ⟨e,p⟩

#print axioms rest_actual_same_mass_and_charge_Ernst_asymptotic
#print axioms rest_actual_same_mass_unit_complex_monopole
end
end EMClassification.Tod3.RestHarmonic
